import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391773) (lf 1099008059235991588) (lf 90117)) (node (lf 89462576903014139050622984) (lf 963865988708352046) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486237360156401674) (lf 725162012774154252) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 778329) (lf 9530359822) (lf 778329) (lf 778329))) (node (node (lf 5033385995) (lf 3162451) (lf 16375513138) (lf 5033385995)) (node (lf 168228903354419) (lf 1135019267223158860) (lf 168228903354419) (lf 168228903354419)) (node (lf 999913480378728590) (lf 76974940848136) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104396091621) (lf 91269531746326) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114908697043081) (lf 878285499884830736) (lf 111058056986674) (lf 114908697043081)) (node (lf 67624193450035) (lf 8855211858086892765208) (lf 67624193450035) (lf 67624193450035)) (node (lf 1761367) (lf 882780298319118344) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 9224470997635414523926) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738707979) (lf 756694358199435294) (lf 1098989367538335818) (lf 50031738707979)) (node (lf 1515697) (lf 6641611587432091074604) (lf 1515697) (lf 1515697)) (node (lf 67626072694859) (lf 1062926485121548300) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 1126035154961088538) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 135251071254566) (lf 2483101701)) (node (lf 11068532865974057410572) (lf 963869287243235380) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 42336231399437) (lf 88520216346638) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712289) (lf 8707745986390446866446) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 3408225) (lf 13288456262) (lf 95118293082253)) (node (lf 16376103093) (lf 1080981569252753494) (lf 16376103093) (lf 16376103093)) (node (lf 16174948559) (lf 639585920856735752) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 10067181590) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687621) (lf 1080953530431176720) (lf 135247849963570) (lf 5704687621)) (node (lf 4094074909) (lf 6641539521041959993372) (lf 4094074909) (lf 4094074909)) (node (lf 119311441748119) (lf 945830695921139720) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 909818389160312858) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 17044242358287) (lf 1144003926154002462) (lf 135247849963624) (lf 17044242358287)) (node (lf 125907840344261) (lf 8043618180232095678508) (lf 125907840344261) (lf 125907840344261)) (node (lf 1126021967399051466) (lf 675618011176157198) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056893) (lf 14093533220) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2617368583) (lf 3473719) (lf 891803992664358950) (lf 2617368583)) (node (lf 105015105872015) (lf 1080963977066709046) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 108860308766746) (lf 130306155323589) (lf 130306155323589)) (node (lf 134156258156740) (lf 9002956941965119864846) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 43433863553039) (lf 3277173) (lf 137453047332946) (lf 43433863553039)) (node (lf 135802102669463) (lf 7379382255796850196496) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211795902611) (lf 74773770223624) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663295664) (lf 7305793441184017317910) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 118207768879251) (lf 878304192119652376) (lf 9224317900536851087428) (lf 118207768879251)) (node (lf 1564735) (lf 9297969746852769595420) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061571222) (lf 909804095509053452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140411) (lf 16375513114) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 270353) (lf 963862690173468712) (lf 270353) (lf 270353)) (node (lf 963883583378350274) (lf 9298077846437966217268) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980353243) (lf 1062927584632979470) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 137447141163044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 91266847932454) (lf 110512261111941)) (node (lf 7583703081) (lf 918844288233209928) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 1319016) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528037642313) (lf 82470351618070) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3342715) (lf 891820483057057842) (lf 1187857)) (node (lf 8120639541) (lf 9150485859658302554128) (lf 8120639541) (lf 8120639541)) (node (lf 7852433491) (lf 7453232278088559411208) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028069) (lf 945838392099880982) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307280507017) (lf 774708756574732316) (lf 9224317901636362715206) (lf 119307280507017)) (node (lf 12819292319) (lf 7527082316872943042590) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 747674507313201164) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 108858631045146) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691307015) (lf 954857689941966892) (lf 3691307015) (lf 3691307015)) (node (lf 119310502125765) (lf 9371927874227233570870) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376054815) (lf 7231871352502177021966) (lf 6376054815) (lf 6376054815)) (node (lf 3293461) (lf 1062960569982205988) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 137447141654564) (lf 1204357)) (node (lf 97318121824393) (lf 1135002774548742190) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 747686058225090572) (lf 129207314784459) (lf 129207314784459)) (node (lf 761945) (lf 882783596854001678) (lf 761945) (lf 761945))) (node (node (lf 111060205011083) (lf 3293523) (lf 111063828348996) (lf 111060205011083)) (node (lf 3825639475) (lf 981897979403911246) (lf 3825639475) (lf 3825639475)) (node (lf 5436465229) (lf 630578721601978376) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590605) (lf 7453232285785140805654) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674566190327676371080) (lf 774708755769425936) (lf 115456103563314) (lf 7674566190327676371080)) (node (lf 11585104751533025091610) (lf 7379508360984463310872) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426781003847) (lf 74774173073416) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 3355738138) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404369013426501148682) (lf 819744752982736926) (lf 1098993765584797778) (lf 10404369013426501148682)) (node (lf 1614019) (lf 6862999537914772619308) (lf 1614019) (lf 1614019)) (node (lf 104576584825608357357961242) (lf 8707745985290935238668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634616894) (lf 909818389160312868) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 909818389160411174) (lf 4630618117)) (node (lf 103365905588364) (lf 1116991674574110772) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344237589254090412032012) (lf 88520752660502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876163) (lf 891790798524825614) (lf 1876163) (lf 1876163))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 115462277578826) (lf 6346382602072256233604)) (node (lf 31339772698647) (lf 1080983768276009050) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432081) (lf 82472499068936) (lf 14027432081) (lf 14027432081)) (node (lf 69826438094895) (lf 135249997512726) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 734172511369134104) (lf 8707755023276515573828) (lf 1237015)) (node (lf 8389107741) (lf 6862963500321660567580) (lf 8389107741) (lf 8389107741)) (node (lf 122609976631495) (lf 1107960283043528712) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 91266847391770) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614550798350) (lf 878300894658461736) (lf 1126035154961088616) (lf 86441664369572614550798350)) (node (lf 125907840311429) (lf 8855401020266358947884) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241869909) (lf 7231799294908138962958) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 16375513124) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1122313) (lf 3506491) (lf 909818391173873702) (lf 1122313)) (node (lf 104465417232526) (lf 900822190994817082) (lf 104465417232526) (lf 104465417232526)) (node (lf 121509793800333) (lf 8657453092) (lf 121509793800333) (lf 121509793800333)) (node (lf 860199) (lf 1098956382189453326) (lf 860199) (lf 860199))) (node (node (lf 81605370723245044522893318) (lf 3375481) (lf 16509747304) (lf 81605370723245044522893318)) (node (lf 855785096552431766) (lf 9371648630159615164432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 133605092909203) (lf 74770146426888) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 9002893895968383074326) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 927831143637172248) (lf 1126007667170279492) (lf 118208171532435)) (node (lf 8523341883) (lf 7822338307344378200092) (lf 8523341883) (lf 8523341883)) (node (lf 1777753) (lf 76973196132364) (lf 1777753) (lf 1777753)) (node (lf 140204578791611) (lf 6979731482) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1319057) (lf 1134999476013858856) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9298086853637220974644) (lf 1646665) (lf 1646665)) (node (lf 14832803997) (lf 9529753614) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 107759119400996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261243017) (lf 3457353) (lf 1062940778907402278) (lf 110512261243017)) (node (lf 11879702697) (lf 963880282359513160) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 2105454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 747680004066017302) (lf 16846266603) (lf 16846266603))) (node (node (lf 82208726765350394861289480) (lf 3441021) (lf 107759522054194) (lf 82208726765350394861289480)) (node (lf 12416639157) (lf 6198817661073102192664) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 747672312316477448) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 9224317875248083648534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878685320454294) (lf 837759151358033948) (lf 1098987168515080262) (lf 972878685320454294)) (node (lf 17114325151) (lf 8043618172535514284062) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 8707610877302113878028) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245789) (lf 111057654333466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100066833784994) (lf 1080958479508570156) (lf 100066833784994) (lf 100066833784994)) (node (lf 114912455598217) (lf 8855355999663247949896) (lf 114912455598217) (lf 114912455598217)) (node (lf 105785658223678075989245982) (lf 747675610448707598) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 115455700910116) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 107763280150566) (lf 1335435)) (node (lf 96768366002312) (lf 837768497676632116) (lf 96768366002312) (lf 96768366002312)) (node (lf 8043708269824413548682) (lf 88520082128908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1827033) (lf 78072305303566) (lf 1827033) (lf 1827033))) (node (node (lf 24740957921293) (lf 3490135) (lf 13154238532) (lf 24740957921293)) (node (lf 64324987412517) (lf 1144027565989544014) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 5534662808028219293704) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 747680008897871894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 837759150552727568) (lf 129749620686898) (lf 14161207443)) (node (lf 16778756283) (lf 7896017195049270280216) (lf 16778756283) (lf 16778756283)) (node (lf 65426780905495) (lf 7748515291257270468616) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280234678) (lf 129749620129818) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 6241361947) (lf 918823944785068062) (lf 1108000964973805650) (lf 6241361947)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 138003542139083) (lf 8707809035685718540300) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889919) (lf 91266847391780) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 1098969576328544294) (lf 9463472261)) (node (lf 1062952877965025420) (lf 900819991971561526) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 88520753217558) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925283) (lf 7748542316153569624078) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3375473) (lf 134153975529546) (lf 7527046286980775231620)) (node (lf 30239992635415) (lf 1117024659922944112) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855378520966094717072) (lf 7453160220494521352200) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946225) (lf 909809593067388950) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47832447000599) (lf 774708756306296856) (lf 909834883848290372) (lf 47832447000599)) (node (lf 16980091067) (lf 7379481341585722294300) (lf 16980091067) (lf 16980091067)) (node (lf 118211661586583) (lf 7305550241306580729868) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 409626) (lf 2056315) (lf 2056315))) (node (node (lf 855771900802154638) (lf 878304193193394216) (lf 1126034055449444462) (lf 855771900802154638)) (node (lf 8412670170696942895236) (lf 7896026217641687826484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820749) (lf 675618016410648590) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 108856349179940) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852209159) (lf 3408193) (lf 9224281855247157641254) (lf 40133852209159)) (node (lf 3288719405) (lf 954865386523361338) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 882796797234806822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974919) (lf 1098956382189502478) (lf 974919) (lf 974919))) (node (node (lf 113811198713999) (lf 3473785) (lf 135255768875116) (lf 113811198713999)) (node (lf 1107989974220062870) (lf 9371720687753653223440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8929188018558074372242) (lf 74773770305544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 891795196571336726) (lf 2007157) (lf 2007157))) (node (node (lf 963870386017198226) (lf 981874339165716504) (lf 9224480030123436720196) (lf 963870386017198226)) (node (lf 4228243487) (lf 7379454321087469649950) (lf 4228243487) (lf 4228243487)) (node (lf 5973401625) (lf 76969169682444) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501002938) (lf 137447141163034) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1315079681179164676) (lf 878300894926897196) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 40136939708425) (lf 9298113875234985246772) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298154428528259072156) (lf 78072305188878) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3375377) (lf 1107993268392067108) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294652502148) (lf 3260747) (lf 1125991174495911974) (lf 900812294652502148)) (node (lf 11879686289) (lf 1135017068199903304) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 945863679390810145) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 891795194289356822) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849055752) (lf 3359103) (lf 909835981346619442) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 7379409281792660979736) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 107761266884616) (lf 134704738771141) (lf 134704738771141)) (node (lf 9150688575524852891828) (lf 1107967979624923158) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 32437673631771) (lf 954852741669879836) (lf 945866979402203210) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 7379481348182792060968) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711884953) (lf 108861046964236) (lf 16711884953) (lf 16711884953)) (node (lf 139105067049149) (lf 7382827034) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31338833174565) (lf 810743601377476654) (lf 31338833174565) (lf 31338833174565)) (node (lf 936859236700815496) (lf 630578723279699976) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 14967070879) (lf 9224119712466432475150) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 1108000964973576228) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 873787397950750852) (lf 3227941) (lf 11140923430) (lf 873787397950750852)) (node (lf 26941055082509) (lf 918841538447507508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 747675612126429198) (lf 1679437) (lf 1679437)) (node (lf 1810641) (lf 1107963581577969678) (lf 1810641) (lf 1810641))) (node (node (lf 42333143932933) (lf 3539291) (lf 111063962566726) (lf 42333143932933)) (node (lf 93091568025198314593337380) (lf 1117009266760155220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 78074452492296) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 107762206408726) (lf 8523751535) (lf 8523751535))) (node (node (lf 5704491033) (lf 927831143100301328) (lf 137447141605426) (lf 5704491033)) (node (lf 4094124077) (lf 7379535382582227583000) (lf 4094124077) (lf 4094124077)) (node (lf 103367511405016791359471638) (lf 8707754990291166740488) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 113643749955258445950812216) (lf 137447141048346) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120958896832669) (lf 981874339568369694) (lf 129749754937448) (lf 120958896832669)) (node (lf 1459208065542299652) (lf 9150395803058917769260) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 138003407855819) (lf 1107962482066784268) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 409636) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543577607) (lf 3326259) (lf 9002893904764476096550) (lf 1543577607)) (node (lf 61026049777679) (lf 927848737836482614) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 91270269943834) (lf 112713566560397) (lf 112713566560397)) (node (lf 1089999767986520226) (lf 9002920913168100835342) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 17043571204103) (lf 3482023) (lf 129756465823826) (lf 17043571204103)) (node (lf 65424633159703) (lf 1144050655733727352) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823237144659) (lf 9076473698983914684424) (lf 185823237144659) (lf 185823237144659)) (node (lf 111225898279994892218925104) (lf 82470754467862) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832446984199) (lf 878300893584719896) (lf 9076707919149887209540) (lf 47832446984199)) (node (lf 12684992669) (lf 7527082315773431414812) (lf 12684992669) (lf 12684992669)) (node (lf 135804653068439) (lf 639588120282644492) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827243499579) (lf 14093533210) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843072142) (lf 918841537642201128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5839069255) (lf 7600977391653600460852) (lf 5839069255) (lf 5839069255)) (node (lf 6241755165) (lf 9529671694) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 129749620244516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 9002956955159259398182) (lf 40134926082057)) (node (lf 3288703017) (lf 1116994973108994106) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 13288128545) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161833) (lf 10066542614) (lf 7584161833) (lf 7584161833))) (node (node (lf 783713206245908618) (lf 3219847) (lf 16778215534) (lf 783713206245908618)) (node (lf 3825655833) (lf 8855247882485865283600) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 91268592222216) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675405039931916340) (lf 909809595483504662) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1677910025) (lf 1144003925751349272) (lf 9076707920249398837318) (lf 1677910025)) (node (lf 12819325103) (lf 7600833264370896437278) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 1062926485121433612) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 1107993268392067098) (lf 2072701) (lf 2072701))) (node (node (lf 30239321546759) (lf 900827139401121836) (lf 30239321546759) (lf 30239321546759)) (node (lf 99135164195684672269221896) (lf 9298239976024551850036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523604059) (lf 1107963581577854990) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 1098987168514752548) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1812045835) (lf 3490125) (lf 13556596786) (lf 1812045835)) (node (lf 16174686353) (lf 963882481382768716) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 111058056986657) (lf 122609439662223) (lf 122609439662223)) (node (lf 68726792233005) (lf 1062931982679572502) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015049) (lf 3473791) (lf 1107994367903711282) (lf 97316511015049)) (node (lf 16711622825) (lf 7379454317788934766616) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716114) (lf 9127657480) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 1098960780236013590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 1080953531236483100) (lf 1098989367538286666) (lf 50031738724379)) (node (lf 1564833) (lf 7896026211044618059816) (lf 1564833) (lf 1564833)) (node (lf 51133398278171) (lf 129751768203276) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 134148204118042) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786647049) (lf 900827139535339566) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 88519813136392) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 111060204470286) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 134148204068900) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 1108015258624950308) (lf 90119)) (node (lf 89464347826474012186542088) (lf 981880387217866798) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1486237360290619402) (lf 88520081489932) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 778321) (lf 134149948997646) (lf 778321) (lf 778321))) (node (node (lf 9597722763) (lf 3195219) (lf 16509747250) (lf 9597722763)) (node (lf 168229171789875) (lf 1144026466477916236) (lf 168229171789875) (lf 168229171789875)) (node (lf 999913480378695822) (lf 630578717978099720) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104396091597) (lf 747680004871340054) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114910844559501) (lf 734172510832263184) (lf 1107996566926999602) (lf 114910844559501)) (node (lf 67623924949019) (lf 7379481339386699038744) (lf 67623924949019) (lf 67623924949019)) (node (lf 48934106587207) (lf 891787497708077064) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672215) (lf 9224480004834669281302) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10404224882845128286218) (lf 774708756708950046) (lf 1107996566927294538) (lf 10404224882845128286218)) (node (lf 1515681) (lf 7379481350381815316524) (lf 1515681) (lf 1515681)) (node (lf 50033349713947) (lf 1098955282677383180) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 11140382756) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 137450094542886) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 963877534721294388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 78073983516686) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445732885817342951584) (lf 882783599672721422) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 3440993) (lf 134153707094086) (lf 112710479126669)) (node (lf 1499191) (lf 1117010366271782998) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 639585921259388936) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 129752439291926) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243022086335823876) (lf 1116982327450206224) (lf 137447141654578) (lf 1243022086335823876)) (node (lf 8389107765) (lf 7379409283991684235292) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415303) (lf 1062924286098735112) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 945847186716147738) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52228882915343) (lf 774711505823563816) (lf 137447141654632) (lf 52228882915343)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1126020867820241098) (lf 675618011847245838) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056889) (lf 852004) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 891803993067012134) (lf 4764852231)) (node (lf 855780697969049742) (lf 1116992774085738550) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 111059332055066) (lf 114912724033677) (lf 114912724033677)) (node (lf 909417) (lf 9076743918260092289038) (lf 909417) (lf 909417))) (node (node (lf 43432789794823) (lf 3309941) (lf 15838576744) (lf 43432789794823)) (node (lf 135802505322663) (lf 7600743184681767469072) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410819158163) (lf 1062924286098096136) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011597390000) (lf 7748515298953851863062) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 100615985504407) (lf 900809545872900120) (lf 1062957271447568452) (lf 100615985504407)) (node (lf 4228341815) (lf 7379517370382741323804) (lf 4228341815) (lf 4228341815)) (node (lf 9076770979996205891734) (lf 945832893064888332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067163867) (lf 16509747226) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319071) (lf 981877088682983464) (lf 1319071) (lf 1319071)) (node (lf 113263121064130) (lf 9371864822732938641460) (lf 113263121064130) (lf 113263121064130)) (node (lf 14832853149) (lf 78072707760142) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 891820483057057828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001391241) (lf 3293509) (lf 1098969576328986662) (lf 92919001391241)) (node (lf 7583703057) (lf 927851485340483656) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556239) (lf 2105448) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528037642281) (lf 82470754271254) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3375485) (lf 909834881834975282) (lf 9346855575561)) (node (lf 3825541145) (lf 9298059812248247402512) (lf 3825541145) (lf 3825541145)) (node (lf 6241820741) (lf 7748380183268449107976) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028053) (lf 945838392502534166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119309428007063) (lf 783715955829489692) (lf 108859033976902) (lf 119309428007063)) (node (lf 17114325175) (lf 7896017198347805163550) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 7231871351402665394188) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 108859033698330) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100617059377319) (lf 954870334929666092) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 9371864826031473524794) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523604047) (lf 7305658328797149446158) (lf 8523604047) (lf 8523604047)) (node (lf 3326229) (lf 111058056986660) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1126034055449444388) (lf 1335429)) (node (lf 101716168335497) (lf 1144009973803499566) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 10805673996) (lf 129207314800843) (lf 129207314800843)) (node (lf 1056861) (lf 891790796242960398) (lf 1056861) (lf 1056861))) (node (node (lf 1155085) (lf 3342675) (lf 115461874925636) (lf 1155085)) (node (lf 33538661834789) (lf 1080977171206242382) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 8707493781512778776584) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 7748380190965030502422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850316) (lf 783715955024183312) (lf 1098993765584617522) (lf 7674638256168252850316)) (node (lf 12752224443) (lf 7527082313574408159256) (lf 12752224443) (lf 12752224443)) (node (lf 47834326425623) (lf 1098953083654127624) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371822294) (lf 111055640756250) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1286173) (lf 837759151492251678) (lf 1108000964973756498) (lf 1286173)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (node (lf 104576584825608357357895706) (lf 891789699013197836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186097745982) (lf 945847186716147748) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 303109) (lf 3457327) (lf 91266444836902) (lf 303109)) (node (lf 129754989985965) (lf 1135006073083625524) (lf 129754989985965) (lf 129754989985965)) (node (lf 100344827939109294114947084) (lf 10067386390) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1876131) (lf 891790798927478798) (lf 1876131) (lf 1876131))) (node (node (lf 7526974222789667537028) (lf 3539297) (lf 13556842570) (lf 7526974222789667537028)) (node (lf 34638307680295) (lf 1117012565295038554) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 675614714251886600) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 137449020801046) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 734173610880778264) (lf 891820485741428804) (lf 30238650343447)) (node (lf 12685107381) (lf 7822194192156302082076) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068499) (lf 1098953083654619144) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812229816) (lf 1098969576328445978) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 819747502097350696) (lf 1108015258624966764) (lf 86441664369572614550765582)) (node (lf 8412670172896167502018) (lf 7379508373079091216430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241869901) (lf 7305586271203111387150) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 16509747236) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 8707773021182350671910) (lf 13745036271623)) (node (lf 855780697969049742) (lf 900827140340645946) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886822541) (lf 107762944606244) (lf 130305886822541) (lf 130305886822541)) (node (lf 974959) (lf 1107963581578412046) (lf 974959) (lf 974959))) (node (node (lf 113809185431691) (lf 3408249) (lf 16778215528) (lf 113809185431691)) (node (lf 1107989974287311014) (lf 7379409277394614468624) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 133605361344659) (lf 882780298319003656) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846348531) (lf 9076680872263355498518) (lf 16846348531) (lf 16846348531))) (node (node (lf 118209782210711) (lf 954852741401444376) (lf 1098986069003452484) (lf 118209782210711)) (node (lf 4228309039) (lf 9298077833243826683932) (lf 4228309039) (lf 4228309039)) (node (lf 5973401685) (lf 1125976880844062732) (lf 5973401685) (lf 5973401685)) (node (lf 140204578660539) (lf 7382384666) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1368227) (lf 1144006675268616232) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 9371873829932193398836) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980353229) (lf 78068681310222) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 1062957271447273508) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756688309946753156) (lf 3539273) (lf 9076861025044543668262) (lf 756688309946753156)) (node (lf 11879702673) (lf 981894680869027912) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 16778215457) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 10066624534) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907356971112272592904) (lf 3473789) (lf 1098986069003108402) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 6420178589958019465240) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 9002758780282980319240) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664330421) (lf 1062931982680129558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161576584) (lf 900809546141335580) (lf 1107994367904038982) (lf 7969822190145161576584)) (node (lf 516153) (lf 7896107270340352737310) (lf 516153) (lf 516153)) (node (lf 14564368537) (lf 9076545758776975998988) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 111058056986650) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100067236438178) (lf 1116987276527599660) (lf 100067236438178) (lf 100067236438178)) (node (lf 119310502109321) (lf 9298077857433082495048) (lf 119310502109321) (lf 119310502109321)) (node (lf 14967070935) (lf 8707610878401625505806) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 1062964968028782628) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 108862791794726) (lf 1597579)) (node (lf 101166412513416) (lf 900818892459933748) (lf 101166412513416) (lf 101166412513416)) (node (lf 8634004080183119200394) (lf 88520215707662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1827025) (lf 1062927584633176078) (lf 1827025) (lf 1827025))) (node (node (lf 42333143965709) (lf 3359067) (lf 134153572876356) (lf 42333143965709)) (node (lf 7852171315) (lf 963886879429279828) (lf 7852171315) (lf 7852171315)) (node (lf 7583965261) (lf 639585915622244360) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 9076545764274534137878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14094090387) (lf 900809545336029200) (lf 7382827058) (lf 14094090387)) (node (lf 16778772667) (lf 8855247886883911794712) (lf 16778772667) (lf 16778772667)) (node (lf 103367511432038939215151174) (lf 882780300735184904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 7382269978) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 927831144039825438) (lf 1126015363751723090) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 7896017206044386557996) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 1062926485121990668) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 1098969576328445988) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 7748515307749944885286) (lf 13221568645)) (node (lf 1433647) (lf 900827140072210486) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 141297311350806) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990851) (lf 909805197034340366) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 3408241) (lf 135253487173706) (lf 7527046286980976582788)) (node (lf 65424633258023) (lf 1135039058432458864) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 675614717875765256) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 945838390623223830) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 30238650327047) (lf 878296495538143256) (lf 8707773037675025088580) (lf 30238650327047)) (node (lf 12685058221) (lf 9371729701549977747484) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164759) (lf 7453124193896525578252) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 13153894426) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 999887088878010510) (lf 900812295390167080) (lf 1126035154961088622) (lf 999887088878010510)) (node (lf 8412670172895966150788) (lf 9371765743541136310324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369941) (lf 675618016813301774) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 111055640870948) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 945847188192903206) (lf 22541666230281)) (node (lf 3288719401) (lf 963872585778118714) (lf 3288719401) (lf 3288719401)) (node (lf 8707800064226900869260) (lf 1318962) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974887) (lf 1107963581578461198) (lf 974887) (lf 974887))) (node (node (lf 113810124955787) (lf 3506553) (lf 137454792163436) (lf 113810124955787)) (node (lf 1515577) (lf 7379481334988652527632) (lf 1515577) (lf 1515577)) (node (lf 8929206032956583854226) (lf 74774172958728) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 9076689879462610255894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870386419859607) (lf 1080953530968047640) (lf 7748542346939895201862) (lf 963870386419859607)) (node (lf 8523341871) (lf 7895963155152276619294) (lf 8523341871) (lf 8523341871)) (node (lf 5973385289) (lf 882782497342259212) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034554964132026) (lf 909834881834975258) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1315079681447600132) (lf 819749701120606252) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57730333745223) (lf 8855419039062914973748) (lf 57730333745223) (lf 57730333745223)) (node (lf 1826911) (lf 1062927584633061390) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 1126007667169984548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652559497) (lf 3293515) (lf 9224480013630762303526) (lf 900812294652559497)) (node (lf 16174686381) (lf 1144024267454660680) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 1062957271447273505) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930637) (lf 909809593067274262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79724190736521) (lf 3383707) (lf 108858631045170) (lf 79724190736521)) (node (lf 12416622745) (lf 7600770210677578252312) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206597) (lf 108860778528776) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 1125982378402840598) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50029859676187) (lf 954870333855924252) (lf 945866979804856394) (lf 50029859676187)) (node (lf 1564861) (lf 9371729708147047514152) (lf 1564861) (lf 1564861)) (node (lf 9150562459341049888920) (lf 111060070252556) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139104664527069) (lf 135247849914394) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 22542605918217) (lf 819750800632234030) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 725157614459142152) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 14967038159) (lf 9529868302) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 1126015363751493668) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1089541) (lf 3260709) (lf 129753513033766) (lf 1089541)) (node (lf 59926672416805) (lf 927840490224205876) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921925) (lf 88520215904270) (lf 44535388921925) (lf 44535388921925)) (node (lf 1810593) (lf 7453367389375915655182) (lf 1810593) (lf 1810593))) (node (node (lf 42334217805837) (lf 3293535) (lf 115462009143366) (lf 42334217805837)) (node (lf 12617973941) (lf 1135023665269669972) (lf 12617973941) (lf 12617973941)) (node (lf 7583965201) (lf 639585917232857096) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 108861718052886) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704687641) (lf 954852740864573456) (lf 129749754937394) (lf 5704687641)) (node (lf 4094124061) (lf 7822320290746845429784) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215052822) (lf 891787500392595464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 11140382746) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224588) (lf 1080953531370700830) (lf 1108015258624950376) (lf 990895282853224588)) (node (lf 1459212463588810756) (lf 9297969755648862617644) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9224371956933029675210) (lf 1062926485256241164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153061709118423230) (lf 13153894436) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 9076680881059448520742) (lf 2617319431)) (node (lf 11142328850567662002190) (lf 954863187500105782) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130306960629963) (lf 10804936730) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443613413) (lf 9076707889463073259534) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270727) (lf 3506545) (lf 14093762642) (lf 43431850270727)) (node (lf 93696104730989123407855638) (lf 1144052854756982908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 185823505580115) (lf 9224047651573859532808) (lf 185823505580115) (lf 185823505580115)) (node (lf 132507057660081) (lf 1098960780235522070) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777031044749778950) (lf 819744752580083736) (lf 9224281871739832057924) (lf 10256777031044749778950)) (node (lf 16980091053) (lf 7600869292068403839004) (lf 16980091053) (lf 16980091053)) (node (lf 135804116066455) (lf 9076473701182937939980) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702428837122097210) (lf 851994) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270367) (lf 927833893154439208) (lf 270367) (lf 270367)) (node (lf 4899528711) (lf 7822338320538517733428) (lf 4899528711) (lf 4899528711)) (node (lf 8389369885) (lf 891790796242763790) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 7382384676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 9076743931454231822374) (lf 79791760605869319544422404)) (node (lf 3288702993) (lf 1135009371618508858) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 13288611910) (lf 1695823) (lf 1695823)) (node (lf 8121032777) (lf 82466727739414) (lf 8121032777) (lf 8121032777))) (node (node (lf 927828394321764490) (lf 3244411) (lf 135256305746036) (lf 927828394321764490)) (node (lf 8120639543) (lf 7822320286348798918672) (lf 8120639543) (lf 8120639543)) (node (lf 51132995625029) (lf 747672308289945608) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955171892) (lf 9002920917566147346454) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 3825410071) (lf 734173611149213724) (lf 9224281872839343685702) (lf 3825410071)) (node (lf 12819325087) (lf 6715425577628246376478) (lf 12819325087) (lf 12819325087)) (node (lf 5973286937) (lf 1098955282677268492) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084845) (lf 1126007667169984538) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691323431) (lf 918828892922937388) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877768) (lf 7896107283534492270646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376087583) (lf 1125977980355772430) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 1107994367903711268) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033271307) (lf 3539277) (lf 852018) (lf 5033271307)) (node (lf 8855234388183685070992) (lf 981896879892283468) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999913480378728646) (lf 1098993765584617505) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1639378441600868428) (lf 82470754353174) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697059465) (lf 3506559) (lf 945866977925742642) (lf 114908697059465)) (node (lf 16711622809) (lf 7895963151853741735960) (lf 16711622809) (lf 16711622809)) (node (lf 1098997070630109380) (lf 9127706632) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440148023) (lf 1107967979624972310) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673615371) (lf 1116982328255512604) (lf 1107996566927245386) (lf 32437673615371)) (node (lf 1548473) (lf 9371765736944066543656) (lf 1548473) (lf 1548473)) (node (lf 51133398212635) (lf 9396142092) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131196) (lf 135247849963546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727649128485) (lf 918829992434565166) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 10805641224) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 115458251046926) (lf 14966972575) (lf 14966972575)) (node (lf 3293467) (lf 135247849914404) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 141837671120900) (lf 3473693) (lf 134148204118052) (lf 141837671120900)) (node (lf 89464347826477860678582280) (lf 1080959579020197934) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410416455883) (lf 88520081571852) (lf 120410416455883) (lf 120410416455883)) (node (lf 1056863) (lf 135249460641806) (lf 1056863) (lf 1056863))) (node (node (lf 13624254603) (lf 3227987) (lf 16778215474) (lf 13624254603)) (node (lf 168229171806259) (lf 954876381639639118) (lf 168229171806259) (lf 168229171806259)) (node (lf 999912930287337614) (lf 7231754255613330292744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091565) (lf 7231871356900223533078) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114910844559497) (lf 734173610343907344) (lf 1126010965704917042) (lf 114910844559497)) (node (lf 11585104751533025091634) (lf 7600842268271616311320) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65426915254355) (lf 909801896485994504) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672183) (lf 91262015537178) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10404368998033204142090) (lf 783715955963707422) (lf 1126010965705211978) (lf 10404368998033204142090)) (node (lf 1450145) (lf 7600842279266732589100) (lf 1450145) (lf 1450145)) (node (lf 67626072694811) (lf 1107962482066341900) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243729007) (lf 91262820859940) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 106501) (lf 3522857) (lf 882796790993535014) (lf 106501)) (node (lf 130304007577741) (lf 981883685752750132) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625468997) (lf 1098966829294845966) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925349) (lf 9076680867865308987406) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3473761) (lf 135253218738246) (lf 112711552868493)) (node (lf 31339772796967) (lf 1135024764781297750) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 675614713312362504) (lf 14027432137) (lf 14027432137)) (node (lf 8523735119) (lf 10067230742) (lf 8523735119) (lf 8523735119))) (node (node (lf 1243039680132481028) (lf 1134996725959720976) (lf 1108019656671526962) (lf 1243039680132481028)) (node (lf 4094009373) (lf 7379454319987958022172) (lf 4094009373) (lf 4094009373)) (node (lf 119311441649815) (lf 74774173515784) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 91266444738586) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86440483642843358226989070) (lf 783718705078321192) (lf 1108019656671527016) (lf 86440483642843358226989070)) (node (lf 125908377215173) (lf 9371864818334892130348) (lf 125908377215173) (lf 125908377215173)) (node (lf 1126021967331868874) (lf 6124994650483552600078) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056881) (lf 15838576676) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 9076689888258703278118) (lf 2617434119)) (node (lf 104465417232550) (lf 1135007172595253302) (lf 104465417232550) (lf 104465417232550)) (node (lf 130306155323533) (lf 91268122460196) (lf 130306155323533) (lf 130306155323533)) (node (lf 974953) (lf 1062927584633618446) (lf 974953) (lf 974953))) (node (node (lf 43433863667727) (lf 3342709) (lf 901224) (lf 43433863667727)) (node (lf 135802505322647) (lf 6641530507245635469328) (lf 135802505322647) (lf 135802505322647)) (node (lf 133605361377491) (lf 747672307484622856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 882787997316579350) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 900827138058944536) (lf 107759522349124) (lf 118208171548823)) (node (lf 4228341807) (lf 9297996768450533867548) (lf 4228341807) (lf 4228341807)) (node (lf 9076798002144061472918) (lf 76972793479180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067032763) (lf 16778215450) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319069) (lf 1080956280485314600) (lf 1319069) (lf 1319069)) (node (lf 117661167575234) (lf 7822347327737772490804) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832804045) (lf 1098956382188814350) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 909834881834975268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187435657) (lf 3342661) (lf 1107976775717945382) (lf 110511187435657)) (node (lf 91882494582086001678942224) (lf 954873083104755784) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 61028197523471) (lf 901153) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129453998121) (lf 1107967979624284182) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854093) (lf 3391869) (lf 945863679390810162) (lf 26939175854093)) (node (lf 8120639529) (lf 6346382606463792283672) (lf 8120639529) (lf 8120639529)) (node (lf 7852433477) (lf 747672311913824264) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028021) (lf 9002956946363166375958) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 828750302635278472) (lf 810737553593761820) (lf 1126008766681907270) (lf 828750302635278472)) (node (lf 12819226783) (lf 8043591150937750011934) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 7453232280287582666764) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 1107994367903711258) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 819750800968704162) (lf 963864889196724268) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 114912455614601) (lf 8855364999165921312826) (lf 114912455614601) (lf 114912455614601)) (node (lf 6375989279) (lf 7453232281387094294542) (lf 6375989279) (lf 6375989279)) (node (lf 3211543) (lf 1098989367538040868) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1126035154961088548) (lf 1597573)) (node (lf 828759099802173576) (lf 819754099167117364) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416439435) (lf 88520081686540) (lf 120410416439435) (lf 120410416439435)) (node (lf 106390194915959185433296928) (lf 909805195020877838) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 15944059559947) (lf 3359063) (lf 13154189380) (lf 15944059559947)) (node (lf 4094074931) (lf 1117005968225271886) (lf 4094074931) (lf 4094074931)) (node (lf 7583965263) (lf 630578722004631560) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 747680008495218710) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674638256168252850312) (lf 810737552788455440) (lf 1108000964973576242) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 7600869289869380583448) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426781003799) (lf 1107960283043086344) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371822262) (lf 115454224138266) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1946378253) (lf 878304192522305566) (lf 1126015363751673938) (lf 1946378253)) (node (lf 1663171) (lf 7527082324569524437036) (lf 1663171) (lf 1663171)) (node (lf 121510733439179) (lf 9076689873965052117004) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711701987074490430) (lf 91266444738596) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 565253) (lf 3211569) (lf 1062940778772709414) (lf 565253)) (node (lf 129754184654988) (lf 1144013272338382900) (lf 129754184654988) (lf 129754184654988)) (node (lf 100344827939109294114897932) (lf 88520752775190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990891) (lf 9002902898769591320590) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 129755928952906) (lf 7527046280383705464964)) (node (lf 34638307680279) (lf 1135026963804553306) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027399313) (lf 7231799291609604079624) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946281) (lf 882787994900512790) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836387863) (lf 756694357796782104) (lf 9076689904751377694788) (lf 47830836387863)) (node (lf 12685107373) (lf 9297933718055750565916) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631447) (lf 6124958620587021942796) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315055288) (lf 1107976775717404698) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 105014031999119) (lf 878301994170105896) (lf 1126029657402884204) (lf 105014031999119)) (node (lf 7822338331541218279556) (lf 9371756733043346669614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369947) (lf 7453160223793056235534) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 16778215460) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 909818391576526886) (lf 22541129293831)) (node (lf 104465350049934) (lf 918836589504331834) (lf 104465350049934) (lf 104465350049934)) (node (lf 130306960629901) (lf 135247849357345) (lf 130306960629901) (lf 130306960629901)) (node (lf 909383) (lf 1125977980356329486) (lf 909383) (lf 909383))) (node (node (lf 96217938927759) (lf 3424633) (lf 15838593132) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 6420223621556246741008) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206034056162730178) (lf 891787497707962376) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 9224254824853300346902) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003801809042) (lf 954870333587488792) (lf 1107993268392411204) (lf 819742003801809042)) (node (lf 4228309023) (lf 9298113862040845713436) (lf 4228309023) (lf 4228309023)) (node (lf 5973401673) (lf 747674506507878412) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134042) (lf 134148203626522) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29140078370853) (lf 783720904101576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 8043735278220454035508) (lf 48933166964805) (lf 48933166964805)) (node (lf 14832738461) (lf 882783596853886990) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 107759522054180) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900803498022609028) (lf 3162443) (lf 1098969576329035814) (lf 900803498022609028)) (node (lf 16174686383) (lf 1080973872671359048) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 107762944606258) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 82466727821334) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 3506557) (lf 1107993268392067122) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 6641539518842936737816) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 9076545756577952743432) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 82470754910230) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 972878685320454280) (lf 918823944650850332) (lf 1126008766681956422) (lf 972878685320454280)) (node (lf 1056825) (lf 6641602578033813061672) (lf 1056825) (lf 1056825)) (node (lf 16711885001) (lf 9395650572) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180253) (lf 115455700910106) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1384489) (lf 1135001675037114412) (lf 1384489) (lf 1384489)) (node (lf 972891882211819716) (lf 9298113888429124780108) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14967070927) (lf 747675610851360782) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 115456103563300) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335443) (lf 3522847) (lf 111061815083046) (lf 1335443)) (node (lf 101166882300040) (lf 900827139937992756) (lf 101166882300040) (lf 101166882300040)) (node (lf 8634058123378647646346) (lf 88520215789582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1826977) (lf 78072707956750) (lf 1826977) (lf 1826977))) (node (node (lf 42334217707533) (lf 3391835) (lf 135253084520516) (lf 42334217707533)) (node (lf 4094074917) (lf 981901277938794580) (lf 4094074917) (lf 4094074917)) (node (lf 5436448785) (lf 639585916293333000) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 9224119716864478986262) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946361861) (lf 918823943845543952) (lf 134148204068914) (lf 1946361861)) (node (lf 1548349) (lf 9297969744653746339864) (lf 1548349) (lf 1548349)) (node (lf 103366625961301253300994070) (lf 882780301137838088) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 134148203511834) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103364831715468) (lf 954852741804097566) (lf 9224471030620763357266) (lf 103364831715468)) (node (lf 42336097181701) (lf 8043591158634331406380) (lf 42336097181701) (lf 42336097181701)) (node (lf 138003676356819) (lf 76973196771340) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619870) (lf 1107976775717404708) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 882796793409601574) (lf 13221601413)) (node (lf 26941189316623) (lf 918834390481076278) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849541) (lf 1107967980363235350) (lf 121509793849541) (lf 121509793849541)) (node (lf 1990819) (lf 8707773007988211138574) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3441009) (lf 137452510462026) (lf 1171471)) (node (lf 65424633258007) (lf 1144046257687216240) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033618231379) (lf 675614718278418440) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 82470351814678) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47830836371463) (lf 783715955561054232) (lf 909834884250943556) (lf 47830836371463)) (node (lf 12685058205) (lf 6862999529118679597084) (lf 12685058205) (lf 12685058205)) (node (lf 135804653068487) (lf 639588119879991308) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 13288128538) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609750) (lf 900827139132686376) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630279) (lf 7822257255745224917044) (lf 1630279) (lf 1630279)) (node (lf 6241820701) (lf 9076473702282449567758) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 115454224252964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 8707809049979369701414) (lf 40133852274697)) (node (lf 3288719377) (lf 981886984287633466) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 1056818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 581671) (lf 9076897040647423164430) (lf 581671) (lf 581671))) (node (node (lf 113811198697611) (lf 3539321) (lf 16375513198) (lf 113811198697611)) (node (lf 3825655861) (lf 7379508356586416799760) (lf 3825655861) (lf 3825655861)) (node (lf 8929206034056095482002) (lf 1098953083654012936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 7748542320551616135190) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419851410) (lf 1116982327987077144) (lf 909835983359918150) (lf 963870386419851410)) (node (lf 8523341855) (lf 6420241643651337650206) (lf 8523341855) (lf 8523341855)) (node (lf 8120901717) (lf 909804095509135372) (lf 8120901717) (lf 8120901717)) (node (lf 9298289549712696230074) (lf 945863679390810138) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1368103) (lf 837764099630121004) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9298140896832749518900) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376087639) (lf 78072707842062) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 108858631045156) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3342667) (lf 13153894450) (lf 1138699)) (node (lf 11879653521) (lf 927853684363739212) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 1098986069003108385) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 945838390623109142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015053) (lf 3408255) (lf 108859033698354) (lf 97316511015053)) (node (lf 16711622837) (lf 6420223625954293252120) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 111059801817096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1062931982814380054) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397643) (lf 963859940924637212) (lf 1062960569982451786) (lf 32437539397643)) (node (lf 1564857) (lf 7379508369780556333096) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 115458116829196) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 137447141605402) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112241189) (lf 837765199141748782) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819656) (lf 725162012505718792) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114587351) (lf 107761669537806) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 129749620686884) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 872488965) (lf 3309861) (lf 11140972582) (lf 872488965)) (node (lf 59927477723173) (lf 954862087988478004) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132458688581) (lf 882794047180668942) (lf 51132458688581) (lf 51132458688581)) (node (lf 1777873) (lf 7748515294555805351950) (lf 1777873) (lf 1777873))) (node (node (lf 112709673787531) (lf 3318163) (lf 13288407110) (lf 112709673787531)) (node (lf 134153036562613) (lf 1144030864524427348) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027448525) (lf 7305550239107557474312) (lf 14027448525) (lf 14027448525)) (node (lf 7584210991) (lf 111060741341206) (lf 7584210991) (lf 7584210991))) (node (node (lf 3557007365) (lf 963859940119330832) (lf 1099008059235991602) (lf 3557007365)) (node (lf 8389107771) (lf 7896107267041817853976) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748167) (lf 909801898499457032) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 91262820859930) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990895282853224588) (lf 1116982328389730334) (lf 1126029657402867816) (lf 990895282853224588)) (node (lf 1459212463857246212) (lf 9371756731943835041836) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 999920078253867210) (lf 9003074034455920082956) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1153061708849987774) (lf 13288128548) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 9224254833649393369126) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 963870386754863158) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849485) (lf 107762944606234) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676933) (lf 945833994053369870) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3539313) (lf 134154512400466) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 5829855753602429288464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505596499) (lf 9127018504) (lf 185823505596499) (lf 185823505596499)) (node (lf 140753663525072) (lf 1107967979624480790) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10256777044239291965446) (lf 878301993096364056) (lf 945863681269973060) (lf 10256777044239291965446)) (node (lf 16980091037) (lf 8043591149838238384156) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061571270) (lf 9224047653772882788364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936633724986) (lf 15838576666) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270365) (lf 954855490918711336) (lf 270365) (lf 270365)) (node (lf 5839052807) (lf 8043699249423435006004) (lf 5839052807) (lf 5839052807)) (node (lf 14832853205) (lf 909805195020681230) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 134148203626532) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110510650499205) (lf 3178821) (lf 9224317884044176670758) (lf 110510650499205)) (node (lf 7583703085) (lf 1144016570873266234) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534087) (lf 14094180434) (lf 52232104534087) (lf 52232104534087)) (node (lf 8121032745) (lf 891795194289274902) (lf 8121032745) (lf 8121032745))) (node (node (lf 927837190414786698) (lf 3277179) (lf 137455329034356) (lf 927837190414786698)) (node (lf 3825639465) (lf 7896107262643771342864) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 7231871349203642138632) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 9076707893861119770646) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5973155865) (lf 756694358065217564) (lf 945864780781600838) (lf 5973155865)) (node (lf 17114325179) (lf 6862999530218191224862) (lf 17114325179) (lf 17114325179)) (node (lf 8120901657) (lf 1107962482066227212) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 909835981346619418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2751782919) (lf 918841537910636588) (lf 2751782919) (lf 2751782919)) (node (lf 99135754527527676485861384) (lf 9371864823832450269238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6376054863) (lf 91268994875406) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 945866977925742628) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1812062219) (lf 3359055) (lf 15838576690) (lf 1812062219)) (node (lf 32439284441139) (lf 1080976071694614604) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 630578717038575624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329504812) (lf 1098960780235407382) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114910844559503) (lf 3539327) (lf 111057654333490) (lf 114910844559503)) (node (lf 1531963) (lf 6641602569237720039448) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364932) (lf 135249057988616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 1125982378402889750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50029859659787) (lf 1134996726765027356) (lf 1126010965705162826) (lf 50029859659787)) (node (lf 1548465) (lf 9371783751342576058408) (lf 1548465) (lf 1548465)) (node (lf 67626341195859) (lf 134149814779916) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 137447141654554) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999397) (lf 927837191689322542) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486237360290627659) (lf 882794046778015752) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114587295) (lf 9530310670) (lf 17114587295) (lf 17114587295)) (node (lf 3326235) (lf 137447141605412) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 135247849963556) (lf 1138821)) (node (lf 89464347826477860678565896) (lf 1116988376039227438) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813212455051) (lf 141296639705100) (lf 113813212455051) (lf 113813212455051)) (node (lf 778273) (lf 137448483930126) (lf 778273) (lf 778273))) (node (node (lf 13624270987) (lf 3277139) (lf 108864805060676) (lf 13624270987)) (node (lf 1482805) (lf 963883580894396494) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7305541231908302716936) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 7305658333195195957270) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6493974569610265067656) (lf 756694357259911184) (lf 115455700910130) (lf 6493974569610265067656)) (node (lf 94905178124558541550665754) (lf 6715425574329711493144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65426915254295) (lf 74773770420232) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775308983) (lf 294938) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404369013426366930954) (lf 810737553727979550) (lf 115456103743570) (lf 10404369013426366930954)) (node (lf 9445588753034933305504) (lf 6715425585324827770924) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 67626072629275) (lf 7453367388276404027404) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634747998) (lf 882796790993436708) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 891803990382493734) (lf 2483134469)) (node (lf 130304812884109) (lf 1080962877555081268) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 88520752578582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990885) (lf 9224254820455253835790) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3490145) (lf 137452242026566) (lf 112711552966797)) (node (lf 31339772796951) (lf 1144031964036055126) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948557) (lf 6124994647185017716744) (lf 16174948557) (lf 16174948557)) (node (lf 8523735087) (lf 134150485868566) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243039680132513796) (lf 1144003925214478352) (lf 7453376426261984362564) (lf 1243039680132513796)) (node (lf 8389107757) (lf 6641602571436743295004) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415255) (lf 1098953083654569992) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315284696) (lf 1062940778772611098) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86441664369572614550798358) (lf 810740302842593320) (lf 1126034055449444456) (lf 86441664369572614550798358)) (node (lf 117111478853765) (lf 9371873825534146887724) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810525) (lf 82472901722126) (lf 1810525) (lf 1810525)) (node (lf 2105599) (lf 901156) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 7748542329347709157414) (lf 4765048839)) (node (lf 96768768655502) (lf 1144014371850010678) (lf 96768768655502) (lf 96768768655502)) (node (lf 130306960629957) (lf 3355738145) (lf 130306960629957) (lf 130306960629957)) (node (lf 860231) (lf 78072708399118) (lf 860231) (lf 860231))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 16375513192) (lf 81605370723237347941498886)) (node (lf 135801968320663) (lf 7379400270195359711248) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410953375891) (lf 9127100424) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 882787997719232534) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782161559) (lf 918823944382414872) (lf 1107993268392362052) (lf 118209782161559)) (node (lf 4228341791) (lf 7822320292945868685340) (lf 4228341791) (lf 4228341791)) (node (lf 9076798001593970114710) (lf 1062926485121351692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578791643) (lf 108856349179930) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319065) (lf 1116985077504344104) (lf 1319065) (lf 1319065)) (node (lf 117661570228418) (lf 8855364995867386429492) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353237) (lf 747675606019506190) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 945863679390810148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261177481) (lf 3424585) (lf 1125991174495862822) (lf 110512261177481)) (node (lf 11879702701) (lf 954873085252239432) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 1319022) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500509225) (lf 1125982378402201622) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898509) (lf 3416479) (lf 107759119401010) (lf 44531361898509)) (node (lf 8120639513) (lf 7379400274593406222360) (lf 8120639513) (lf 8120639513)) (node (lf 119311307530437) (lf 8707610875103090622472) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 9076743922658138800150) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972865490711134344) (lf 819744752848519196) (lf 1062958371093446726) (lf 972865490711134344)) (node (lf 17114325167) (lf 7379517371482252951582) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 747674510937079820) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 1126008766681628698) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 95668787273890) (lf 981879287706239020) (lf 95668787273890) (lf 95668787273890)) (node (lf 119310502125705) (lf 9371927876426256826426) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523603999) (lf 7748380186566983991310) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 1126010965704917028) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 11140481062) (lf 1204363)) (node (lf 101166882300070) (lf 878301994975412276) (lf 101166882300070) (lf 101166882300070)) (node (lf 8634058124478226456770) (lf 882782501436162060) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1827037) (lf 945833992576712718) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932939) (lf 3424599) (lf 129755526299716) (lf 42333143932939)) (node (lf 3557187621) (lf 1135020366734786638) (lf 3557187621) (lf 3557187621)) (node (lf 5436465169) (lf 9076428662987640897544) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 8707610882799672016918) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674638256168252833928) (lf 819744752043212816) (lf 1126015363751493682) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 7822230218754297856024) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232641372183) (lf 7305793433487435923464) (lf 52232641372183) (lf 52232641372183)) (node (lf 1117028513516011702) (lf 6979616794) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 4093878299) (lf 900809546275553310) (lf 1062964968163213394) (lf 4093878299)) (node (lf 1728707) (lf 7600869300864496861228) (lf 1728707) (lf 1728707)) (node (lf 138003542139091) (lf 945832894541742092) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889951) (lf 1062940778772611108) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 91266847490086) (lf 4630814725)) (node (lf 129754989961356) (lf 837769597188259894) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912724082885) (lf 882794047717539862) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925315) (lf 9076689875064563744782) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 13556891722) (lf 7527046286980976582794)) (node (lf 65425170161715) (lf 1144034163059310682) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948497) (lf 7305586267904576503816) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946257) (lf 891795194289471510) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 30238247673863) (lf 878294296514854936) (lf 7748542345840383574084) (lf 30238247673863)) (node (lf 12685107357) (lf 9371720694350722990108) (lf 12685107357) (lf 12685107357)) (node (lf 135804116164807) (lf 78074720927756) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180837560) (lf 1125991174495322138) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 122606218043535) (lf 837761900606865448) (lf 1108019656671527022) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 9371900848231422787630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241869853) (lf 7748308128972945932302) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 107756703334436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164743) (lf 3375425) (lf 9076707902657212792870) (lf 22541666164743)) (node (lf 1450033) (lf 927843788759089210) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 11141128230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909351) (lf 1062927584767868942) (lf 909351) (lf 909351))) (node (node (lf 113810124972175) (lf 3449251) (lf 134156257230956) (lf 113810124972175)) (node (lf 1107986675685179542) (lf 6641602564839673528336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8043744303020015894674) (lf 909801896485879816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 7453376400973216923670) (lf 16846315731) (lf 16846315731))) (node (node (lf 963857191877664914) (lf 963859940656201752) (lf 1126007667170328644) (lf 963857191877664914)) (node (lf 8523341879) (lf 6715371534432717832222) (lf 8523341879) (lf 8523341879)) (node (lf 8120901719) (lf 9395535884) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134010) (lf 135247849472026) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1315075283132653572) (lf 810742501865848876) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259987013) (lf 8855392017465150701620) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353181) (lf 891790796242845710) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1098986069003108388) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900812294115631236) (lf 3244363) (lf 1107976775717994534) (lf 900812294115631236)) (node (lf 11879686313) (lf 1117002669690388552) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 135247849472033) (lf 114912858300559) (lf 114912858300559)) (node (lf 137454793089226) (lf 882787994900398102) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 1126007667169984562) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 6862900447727854010392) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 9127215112) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513076) (lf 1098960780235964438) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 17044376608779) (lf 927831143905607708) (lf 9224480031222948347974) (lf 17044376608779)) (node (lf 1056817) (lf 6715398561528040243240) (lf 1056817) (lf 1056817)) (node (lf 14564270233) (lf 107761535320076) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180221) (lf 115456103563290) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 26940786663461) (lf 1144008874291871788) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 725156514947497992) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114587355) (lf 9076545759876487626766) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 1098993765584617508) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 115459861659686) (lf 1597587)) (node (lf 1417261) (lf 918833290969448500) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 78073982910478) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1810649) (lf 1098956382189010958) (lf 1810649) (lf 1810649))) (node (node (lf 24740957888517) (lf 3490139) (lf 137452107808836) (lf 24740957888517)) (node (lf 7852171301) (lf 1080980469741125716) (lf 7852171301) (lf 7852171301)) (node (lf 7583965257) (lf 6124958618387998687240) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 10066739222) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3557007385) (lf 918841536031588368) (lf 135247849914418) (lf 3557007385)) (node (lf 4094124085) (lf 7896026202248525037592) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215151126) (lf 891787499989942280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 135247849357338) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 120957017759884) (lf 963859941058854942) (lf 9224480037820018114642) (lf 120957017759884)) (node (lf 1459212463857270853) (lf 8855247897879028072492) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356811) (lf 1098955282677825548) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153061709118619838) (lf 1125991174495322148) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 882796793812254758) (lf 1006706695)) (node (lf 61026184060967) (lf 927841589735833654) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 10804822042) (lf 130305886871749) (lf 130305886871749)) (node (lf 1597603) (lf 909805197436993550) (lf 1597603) (lf 1597603))) (node (node (lf 17043571204107) (lf 3457393) (lf 14093713490) (lf 17043571204107)) (node (lf 65425170161703) (lf 1135043456478969976) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522266157846528083) (lf 9002686722688942260232) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279995991730552880) (lf 1062931982679687190) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47832447049751) (lf 810737553325326360) (lf 9002920942854914785348) (lf 47832447049751)) (node (lf 16980091061) (lf 7379508363183486566428) (lf 16980091061) (lf 16980091061)) (node (lf 122609976533143) (lf 8707502790911056789516) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 13556596762) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999903581619609742) (lf 918826693899681832) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 8043618184630142189620) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369933) (lf 747675606019424270) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 6979731492) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 945847188595556390) (lf 40134926016521)) (node (lf 7583703087) (lf 1080966176089964602) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 2105394) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161865) (lf 747680004065935382) (lf 7584161865) (lf 7584161865))) (node (node (lf 113811198828687) (lf 3187075) (lf 16509747310) (lf 113811198828687)) (node (lf 3825655849) (lf 7527082309176361648144) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 1107960283042971656) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 909809595080851478) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 1134996726496591896) (lf 8707773038774536716358) (lf 1253401)) (node (lf 12819325111) (lf 6641602572536254922782) (lf 12819325111) (lf 12819325111)) (node (lf 5973385241) (lf 76972793561100) (lf 5973385241) (lf 5973385241)) (node (lf 9372076526007534436538) (lf 107759522054170) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 30239724216359) (lf 900814494413422636) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 9371927873127721943092) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087631) (lf 1098956382188896270) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 108859033698340) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006739467) (lf 3457357) (lf 13288128562) (lf 1006739467)) (node (lf 16174686377) (lf 954875282128011340) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 108859033698337) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722466349) (lf 82470351699990) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697059469) (lf 3441023) (lf 1098987168514752562) (lf 114908697059469)) (node (lf 12416524441) (lf 6715371531134182948888) (lf 12416524441) (lf 12416524441)) (node (lf 990910679573217476) (lf 115457848393736) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827109511255) (lf 9224434968838395494422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029725442059) (lf 981874339434151964) (lf 111058057232458) (lf 50029725442059)) (node (lf 1564849) (lf 9371756729744811786280) (lf 1564849) (lf 1564849)) (node (lf 67626206978131) (lf 9396092940) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664395965) (lf 129749754937370) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241161) (lf 900815593925050414) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211803272) (lf 88519813054472) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 14967038111) (lf 108861181181966) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 7382827044) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 73733) (lf 3326245) (lf 134151559610406) (lf 73733)) (node (lf 59926403915789) (lf 954870335466537012) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1157532865903755278) (lf 59928551710789) (lf 59928551710789)) (node (lf 1777825) (lf 882783599270068238) (lf 1777825) (lf 1777825))) (node (node (lf 112709673787525) (lf 3375457) (lf 129755660517446) (lf 112709673787525)) (node (lf 16376070325) (lf 981902377450422358) (lf 16376070325) (lf 16376070325)) (node (lf 14027448521) (lf 7748272096877392019464) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 115458787917846) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704687645) (lf 981874338628845584) (lf 134148204118066) (lf 5704687645)) (node (lf 4094074925) (lf 8043681219631762702360) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415315) (lf 945830695518486536) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 882796790993436698) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 134148204118120) (lf 1302559)) (node (lf 117111747322053) (lf 8855256905078282829868) (lf 117111747322053) (lf 117111747322053)) (node (lf 1126021967399051474) (lf 9076861010750892507148) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056895) (lf 13556596772) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 7748524314949199642662) (lf 1543626759)) (node (lf 97318524477583) (lf 981884785264377910) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 107760797122586) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443547845) (lf 945833994456023054) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3178869) (lf 135254024044626) (lf 43432789811215)) (node (lf 135802102669479) (lf 6420151563962208682000) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953392339) (lf 891787497707880456) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663525040) (lf 1125982378402398230) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 87421443301523) (lf 837759151089598488) (lf 9076743947946906239044) (lf 87421443301523)) (node (lf 9298010295745849426076) (lf 8855247889082935050268) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8191327264458147414166) (lf 9395453964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140443) (lf 901146) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270361) (lf 954870334661230632) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 8855355988668131672116) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853197) (lf 78072305106958) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 135247849472036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370117) (lf 3227973) (lf 1062940778773151782) (lf 110511187370117)) (node (lf 3288670225) (lf 918844286085726280) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556295) (lf 852001) (lf 61028197556295) (lf 61028197556295)) (node (lf 7047028777) (lf 909809593067192342) (lf 7047028777) (lf 7047028777))) (node (node (lf 927837191354310794) (lf 3309947) (lf 137455463252086) (lf 927837191354310794)) (node (lf 3825639449) (lf 8043681215233716191248) (lf 3825639449) (lf 3825639449)) (node (lf 5704933445) (lf 7305658325498614562824) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576213) (lf 9224281846451064619030) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 878294296783290396) (lf 9076743949046417866822) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 7379508364282998194206) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 91268860657676) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 945864778902454298) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691372583) (lf 927836092177694764) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614661) (lf 9371873831031705026614) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523604055) (lf 747675606824828942) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 111057654333476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033287691) (lf 3457359) (lf 901170) (lf 5033287691)) (node (lf 1378133375436881971) (lf 1117004868713644108) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 936862535504150670) (lf 6124949611188743929864) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104396091627) (lf 1107967979624366102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97316510998665) (lf 734170311808974864) (lf 1062960569982206002) (lf 97316510998665)) (node (lf 34638576115739) (lf 7822194189957278826520) (lf 34638576115739) (lf 34638576115739)) (node (lf 1098999269854716100) (lf 137448081276936) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 7986667575) (lf 9076897045045469675542) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 1144003926019784732) (lf 1062960570116702282) (lf 50031738740763)) (node (lf 1548449) (lf 9371864816135868874792) (lf 1548449) (lf 1548449)) (node (lf 67626341195851) (lf 137448349712396) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445872513899808129212) (lf 1126034055449444378) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112224777) (lf 954858789453594670) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486230763086635018) (lf 725157614727577612) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 778333) (lf 129751902421006) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 129749754937380) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p40152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e948da43ab87120eaa1e2c38b07890f0e1c583c289a70e3c26944d5871e1352207c38d081d105e1c6841682db071c0b64167838e059a0b4c1c702d1079e0e581e688230e342084415871a10523c0c7a90f011cbe3d5872e83d3072c0f441e5839607923cec7a70f391cb63d5872c8e571eac39547298f561ca2393c7ab0e4d06de0e181b68f371e9c3cd47998f4e1e623cbc7a70f2d1e563d387948eff1ea43bf477d8f521df23bdc7a90ef51de63d4877887e707241f9529d838e4a72453c339114d2dee102885386e2214c410c8cf104121661b8860d16f62162427c84f06e14ace1b8885b10b1121604180f3015911fe11c9012849b1214309847e848f091c1bb824c8dd301f4374482991e620a246fc111059921ce01983f48f6b1cf446f887281c71ed400240c781c6031a46ec8af11b947460408beb8b0e100a5f4c4f70dd92e8e39e91f109791f3e5f58ba30cea2fa2374c1a1007e032400291d10f9d1b7e36f86e90c714ac63d282610cca1ae2957c27102154ab62f7879ca55717d429e43f3895e09e408643f187e218741f952a9894a16fc31146b78f4a1ada953c1c7028a06e2952c4ad02154a8e37585c70ef906760e2819ca5430ca43b1529f90161faa40ac5ad0f42176c0dd831d0e6e05fc1a388150ec54a760a382ed25194a6e31e83aea53318f41d952978c1e184c22a52958ac217cc24f8622a5270e4c248842c8faf18343eb81aa9ea305fc39b827d1ea14a462a9839307b147761bf837d0952028c0874183800a47740c1528f810a1042946c56502d122de45b839aa51722ec3ecc8a90fb14a26131849b01d947e62d591f8a50f0e2c01983e3075d4a1647688079152201a941c6c50c714a061f18070a4ff18fc31c527d871618e28ddc38b02221b248dd481591de06a43e3c7c710292cbe33182e515a347cc35c4ac9965e2b2404d8ad0965f024c04a8b2ea4f70f8c0365279865216ec3b092510e3149de25f84f6904722e4411527586e2057c42987ef919e1fba939c85306e148969128370a4e31fbc46787d4907b23cc41e48019002064a937c8d30fe722a43f9526d84ae1ae2935c087003149a60a3816aa4a71b549295267817e499630680ed0f8622923ebc80b113d1f0e3e187d6a4c722c4405c8f31015498631686eca4bf22cc1cc524f873a22ce92781d08fb71f1c3ed482785460a02111c25d0cea0c9c11186b91166209a92ec399116f493c0e746978f8622da349c6970c4a1a4a92dc8d110d322e443448b590ce233c45a48258f8e209292cc39f09fd495e0428018a4ab098c24d86b8a4a70c8c3b252519196239647388e4a49f2074431c89d10c51fd63e387f480c3018400c524d80fe0ffa925c4bd110f001444388af0f691f2646b87c8a49314c41e351bd852e46f2923c65f07352d163d385f90c45066e2e1819a965b0d6c0db4b2996520c7418c8b2c96532ca41938b44a48b0dc438d87c110a548de2529236a48318349208788a48718348fb924191e2227a91fc3350331092e0f1824aa47b0cbc0ccc1c5033123361af88cca47748c42ce51b787020dd48db4aeb818202fc57552398d8e18e291bc39f07dd48d62b384f8a4570e2424f85ed160a48ac31184050ace0eca909c7ad242548ce1cf85c508a11b0e3d686c2960b16f42df83b295e72bcc05e8b0490a321441b84d458c863512915c49f2456188a918c4cf09a21b3c2d0522f880a11521d8c3890761487690e8370a45b072c10641b3838606ca915c3e108f948a6365870aa44f153c4004b7b8f8e22aa466c1e305911f063e088cc9003183440088e711412dbe5bd835316dd4896428922391ce209a453c1c50b9a029c0cd47c58f8a229c3064879915221e2910c2d50dfa487e1b891f7243b213c478c8f311e1486e202859c8fcb23643f25219841a07ae0e581ea9fcf3fcc2c18fe6a42f15b439647f7918e1fda90ac4b30225484e25586c2980f19a434a4c05980e30141c3521184de0ccc114483b919e20ea907c6cb0c714836199829c82cb071c0b241b1838606c2905c4a5073e0fda904c6690c71481e40383710f8a215a902c5f10b39315e62b8c53070d480e1ab830aa4030e2c00c486f897a21bc3f251ff8c7a18e20b5c1c702d547f640f888491bf227446f51fb918e1f3a422c8f3108947e61fd842887830e2c1e0478d8f3e178c3c651f78f3e1e328fac8e7100147ce1b888b7117221523dbc00103121fe43db8871080522ce47388b2a3e3221446dc8c711b547be306889311e6227a446c8f3111947b6458887d91e621f21e3c38b078d1f9e45787e6a3a7474c20147b38f6600128eed1d10fed1eee04191dc8f7300143dd87b88f9b23643e651eb8a620552437c8d91105207e463886e8f7f1efc40f51e9871a00d421c83b2a3cf217444051c1800a47040e947dd91ae1f728f2c079031a061a8efc28323be12ea444c89d1111478e4578886a3c312f414291df9112227441b51dd806a00628edc18d004a049a8ecc2b30509475e417881791ae205a8eac291050520d64578834a3a7001443791d1918e1eca8e7c08301b9473601781cea38f471c1cc51cb913a21ca8e4c41f0801471e436885d91ae21728e2c08301e603728e1c1d1000a470640b88d70f5d46fe0418018a37b00ac0e951bb8a6213528dcc501096d46de0e58242a36b125c13086650d6d) (ReplayFast.packedGroup 6 0x188a188cc63070d0a86188837306250a7e150837b053d4af695e839a96832f4458a811916814eee01788b391660e6a9dcc9c9138a19d44d152418bce0d5492053b786aa1e2a9dac5e706aa21629d9c8f10f154ec625f859ca75f18c431a830b0e9d4eb6079806ca75719cc33a8b8ca7532eec3398bcea74f064c92a87c310094e96173855d0e364e8e35b869711a14e861588280a73f218c1cd539d8a621352242c03109094e6e015937ca733160c25d5397903e4e560408402a72700bc1cc53918f82215a9c7c83505014e36450867ca7171e145d1538980fa4b929c3c0850872104a929c08124a54e160e58638900306f4192809b10014e0e0d387c70c194e06017839ca6ff083c037537d852e074292ec02f24b94dee0f18244a6f300bc8e353778c7618e29bac85d07354dce25f84f4a64f01f43dc44b7a64e12da9b8c9c513961a844d2536f94161a7c502536d91ca2152634d23725164952631cc630c8631a2059c391005e02ca9b5c69711f14da63358085087e104a9b3c66b08254d96177872ca6c7001c085810904ea01c29b0c6170c2215ac2b2923aa6bf16f42d0535d84da1b0a9adc247049209a40f4535986ca06da60fc06905ee05b260ecc1d183e188a9abc2ed05954d5606f80db26a709ac0874c3387920f12618cc3318620e1a9a8c761269f2394428534d803e32ca9a5c41f073a100426b857509a54d2615181e8a68f044475c534586b60c2a948c03925214d0e26b84cca6830c2c3ab533f86560c2a99ec6c306fa1e0299dc1b501bd47b623591ed0d6d4ce626e86daa66f0acc1404d638846107c6b153358ad605a2999c2730d8547be8f78588a6630f4466052d98a1a4b62997c4a107854cb62fb81490a81487690e878aa657207c200532989724c9e1e4850107894c9624e8480a647107c1ce53218f664b9440f9220a63f0a1498ec83501c502ce00f802d199502be0598007015d4c6e36784d309a2147497d53198bea1e7298bc7550e9e0d8c3d353158eae1d341988780a62700c4038531185de1caa987c2b505094c363229186a6130f8c1e242d18d9e002c00a83b10766134c268856126110b3e1688375059d4c2e133833904554c262ca92a8a60f13bc1d85305a57a0e72981c02d0f794c061cc9221a4420ffa97fc2b31955410e3299042a5fb4bb426952fb8b1e165431152f9806a0eba97bc7550f020dcc3ce52f58c8a40d2979c63f075d4bc627792ef89a24bb600483b2a5d71b3c26a40f581ea02a2974c85d07314b9e1e483c2a5cb4af41cc52e3894e1b0a970c4a10d854b7e20191fd09754b7627084b8a5b70ad495f52d98572011409e52d7862e216296ac3c7078a116c1e491c707fd4b4e1358244a5a300cc1f183b0a59f0b9c42c475387be0f0a3a8c7530c5a1d42966c64b1d214b2e24e83aea593192c7c850438ca2410a918c0212461410e3259042a58f204c1b852c58f8223da961c5630e554b064238850a57f0a4414052bd90ba001295dc2cb05da053a95cc2a303da07a265fc3d7197d4ade38a86d8a56b00dc3dc52b18f7220dc14052af85260a02956c5cf254f0cf40ce52a1919623943b0529388920eca948c01f0f714a06284850d1ce149fe20192798a0249b622d83c6a4a7160c1e183c508b6140420191fd11ad48c601c87b8a4430f2422d83c2a3af1b1c3b48754965f0a44579c28115d7475c0e948f387121b1c93f48e78f8a23ea46cc83910e9235e2c184bc919f1a5c44d48cd8b7e167a463c34f244123061308b2e917f1e8493c48b985d62332457c38f2461088e3d08222915b2bac57948ab89224a42454c033250122962d89292913b1e8495048978f46494a42dc7a524d91c763d1871c8e371e8c38d47178f461c5a0c9c1bd03251e263cf87888f171e7c3c547878f3e1e1a074c1c101d103ae0e080ea8e331e8c38c475f8f421d7a078c1c101e103b60e080ec8d671e9435946b98f4a1ae20afc1bf02bd1d863d087608ecb1e843b2475d8f421d723b1c7a10ec51ad63d286b49097216c425480990b62022448c8a9112d21364548890902722a440947bd909a1ef241cc84d10711ff642687fc8fc721343f147cb909a1f2a2f4c89d0bd11fee44e87fa8fd322743f447e1913a1f8243fc8b910fd21de45c8876905722e4415488f919e223a433c8cf10cd20fe467883e912b239c44a484791ce211a449c8f31125228e45788c08ff322bc3fc47df915e1f7a450c8c71159099646c8264913f235c45f460d9156183244dc8a50c19215e451860c90ab2284306482d913e18322f4c89b0bd10dc642b83708f5f21541b84265905a0992002c7af00091ef63de80048f631ec400247bb87121eea0d3c1bb034d06a60dd81a8834b06ec0d240ef838203ba0d5c1bb03554a8e24b92b0a42f17dc95347a78f4e4ab23d4c7a925451eae3d59216a54b0724957529b83924a92946c1c725194a661c4929aa51f0e34947528987124a6292ac1c1251148de3d29254960b0e2458252338ace48da0cdc1c503352cb60e18b2c8f5b1294919410f8392043a084c1c90211041e0e48106821b072408643af87120eba085c1c90215065e0e28196832b07140ca4413871a104a0dcc1c3037106d60e181b48d831eb436046bf8f5a1afa35ec7ad0d790eb61c483ac87670e241d944d1871e1342267c38f099d13361c784cca36b)) (q (ReplayFast.packedGroup 6 0xa3c141404d8c3e07240e181c50c36071c00d800917de302c018804d158e2b045658119022e2b6c56a84ff0dce1bac3688ae115c60b9c2ae83290b760de45ff8adf02e6064c61e8bf7186e200c45987c103fe1c721bcc1c903862b2c0e38ac1038a2b1c1c1837f070a0de40a78add025a30a45fa8c2f116607fc61847c98fde49ca0b7c5e706aa06a205cc78b0c961e2205bc3290ec101366058bef038607140e380b715ce2bc4026816f187a071c0e180b715e207145738bef181601340b78c37038e070c05b8af1038a2b9c5f78c0b009a05bc0e381c515ce006c1c1837f16620e6c43287e3024a0a3c61d404d838e070c57881c515ce00c40048007003607243e48b09163205c45fb8c37163a013401d803901722be461c8c27182630140a64b098036002401887c9038e070c57881c515ce2c2458f817317ee30dc58e80070392070c1bf803b017230e460992a501b12c765918005023e4dd2584c7c9038e070c57881c515ce2cdc584811f16362ffc58e8b2515f24af409a804d17e92c961c1838504292c261c1837f038e2c22591c005102e07240e292e503a6106410b80ae8f932ff46258b23164a0bf459b8c2f252200e441b80050f92016c0f681f318a207a41518c6d051e09fa59bc1c7038a2b9c1c181c306fe053c5ff8b1b1663047c584c29b16112c960e381c315e207145738b1902e230f2591c1c703862bc40e28ae7163e05cc61e40b7981600c45f78009000e006c5d58b2317fa012c0ac8c2f016e2c941478c6c964b071c0e1814d05464ac463640b78012071c0e18b2317de302c0188bfd02b230bc0a68053000e2eac30f8615070607241bf86210c362d44636829b051e2d7c5ba80b703c6036460e4b239816001c004803100362c8c0298bfa96472eac1c181c3038a0dfc1c281c711662c8c592820d1662078c0a68b4302560a6c0e28b37051e30b2598c1c503862c8c5d5838303920dfc06c8b31017a306c14d828f166d2eae1c181c9038607141c281c717f205640298c29029a2eac5918b25041a078c06c8c0d16612eae0e381c317f20564614814d00a60e0c0e48385022e30245ba8b5f041a078c06c8bab181b02f460a4c0987060dfc14d4c0583c60362601d39f106d300608b827e9167046408b88b297ff187c30d927697df002400383830392070c0e28385038e00cc01a8bef18062b1c5918ae702b2014c6008b25029a08340f180d917fe2cc2601c033006a2fbc60281ed18053016019803517de002400383830392070c1bf8385038e30140ac81171802053414d8ad516be2dd410681e301b22eac5ffc0bd17fd301601a8c08980700d41bc838507060dfc6028c0303fe3042604c379070a0e0c1bf8c05038e0a6c606828f1611300e1c1837f038e2be408b829b16e92d461c181c3038a0dfc1c2837928a600d4602820d17de30240f98b2516a205bc60154538706070c0e2838518a22ff4625820d03e62c945a8816f18795056251941480a301441cd53b18b7a17ac9d852a584820c2a117c06b00e212b4952422d845a0df4117524d8086118492687b2a8a301c40358561095a0c4aa27c26309361adaa26c38b071a128423d544b86ca49c62fe879c8a8f0b9c2ae815f24e203ba2a1c5470c22150aa24c0bd06a206aaa23c4950b62215aa22c41b083a215aa21c2e70e3151062fe81b8a87f161425d543d8ace157c1e2543b8b4616842f694398a520f1aa1bc60f0c321202a1ac4b923cf479c1cd543386c617d4384879ca8630f841e247a9866e1ea2a17c083048203641b081eaa85b021c23a8412a65f502499786c0a8570f0c1e3856107ed50a613693e928120f0aa13d4090d8212bc03754258cda483aa11c50b097150863f18864a83f128435e541d85da07a287ac77b0f02183c2e0879d0ead43c61fb83c49c1b383487a846308ca43c287ad10108c243d2a0dc3690bfa06daa0cc5c10efd505e36a8eba9c1b3854705845f1c19505613580d10215504e2f7874b0f3150461b393fea81f0f0c1e393f98bd64fe2a06c5f726b14b7e2c092dea81717340ce540989561b02879d0f307a2439aa03c5c50625115e29d815088a7115c30c8452a80b1c3438894038ac61cbaa00c5f90f351f2e3e58864a7ff17e43ce53f78b024fda9fec5ed0be613529fdc59925d5214e4298200a7f3158491553f7880647f425e53f590be493640f924ca7e710d41f0831282970d840a585f703714fc61b085fb049a12040dc849f02960f129f7c4e507354fb68f384baa7d74fa425086c108f6093413c85fb01b14fa6250826d0d814f9e25586bca7cb17dc0d953e38abe4f862f98312a7bf166420a48b7805e22da9eec08301e600c424293db81564f6619c8198a7af0bbc39753118e0e4c429eac5630e594f4e08885330d9a13429e8c2f90e5d21461a182d510a1488e9118220a50b16ec04d867903264a143b153cf828605a29e6c2e10daa1c629e5c25d0d694f1e2fa93c6a79317dc0a5836103694f1e1b187090f314d9e21b9366a78b15c417d816ca78709e408753c18ac215bc0a853bf8ae205a29dec53b078d4c6e2b8872ea5f716643678415001e134a97cc44b25f1318e2df85c509a51f3605880ab04e20432064c03f0f9a1f94064927902790b4663182d0a553318c98d529598c64bea915cc632551188e6319294870f318c915431398c6) (q (ReplayFast.packedGroup 6 0x196c1e194c31c91534e70886451c31196e322865b0db23952a68c6451c095216725864b1c8d51f6a3e8645052e3922a3ec2971ca930ce29783c5079230cc01794c907364eec432886103da20e445181e905460a0470b94851c2130ce3138dd71b9600b4619829310ca218441c88a3050251f436c54cf84d60432a64c297051e385a989c1d128c20a5c70b52478b7a13fa716cdd90c963752705c2170159373e71694931b9e382c14b802f248e0a0415181e903da07449dd881b11461b6432d8dfca48f0a5c0178837105e1f844318817248e04941cd81d11c52055c1e481ed26265322a66c1d1271f4e3c40d4e0b9c16193470a54cb86ce1e6a113c5c10ef1089611382250621532632383d11941531e60191d4a98b17cc2414827a92652a44138e3d9c7e190c71e54c18f7e20e4a5654b9887e50a434951e78b06494c25d83c923cd209e41394c0a8c700bc991841f10ca52e4927482787221904a31802f052e531443288610f7e20e445181d10db207b432e81e9104e3842a62c297005e4e041cd841907920f141e185012986220425c54c3902e227c0e881d30db607b410b875903ce4fa434954c19ca2190c72454bf852252b2a5ece112977190c70a54b990724d22a5bc81710ba227c0e8839b0cce1b62a5ac56500e152a6a5594a8a967160c20054b1903a52be41b94ada6920742a55c64d0c8e391aa54ce290c8638aa923c02f102e2174923939aa69307b49a482809c5b38b43268e50a8c737543218dd09b9f518c6e743b9805a222c43284b907720e6aa53c6531ca55266a4c8deca94b0e4432054a3a942193c3268de2a94337b4a4fc6551c55527629283c4a927524ca4dc64f293319247235497a926193c6ea5489a91237baa4ac5bd0b8a1052a49cded0c8637a2a48d48b1116235aa47c5690e4d52363248e4aa91702043de54898c8a37a2612c4e518492b062cc93df1582105aa43c5bd0625521632e86d8a90737943248e32a903205c41791d4a8ff0f249bb4c3398660e6a9d0c1db050113f614893a089f713f430b84faa8fb0a8c389870ea8f70a1439e82a30f061c42a3cc43d062551de14891df860616148ef4e4189ca3902a3ac26d048551c62ba9470a8e7104ca07d40f082d51c620c8414a8bf049c8de818b042e02c2443c887097543c60df90f0a76b1e7c9da4c29837e30a2463c79f118d233e3d288cea4eb06fc93a4ad183822b42636c1bf18d9493603f924ca4470c6c911524183764902400c5b9100123063d188c0a76f0b5c9db4c2f837e30ba5f5c08517d52fde2458bf6a88f0704a23404d806a0132428c31710a14fce1ef93f2a8a71274a2f45a584c616929d6c25728a549161a692448c2b10dc30a5285864e4a129c8c03127590b4631582d0a5e318fc97851f9891247e28f8c55d27212eae24d91f0816f16ec05b42138cd62eaa108c21307020842a37c55d28850de60438378a73b04449ce4ad5810a2b529e7c2ed279d4f7e33693dea5f719b497d489d8b7622720e1c087038551362fc944c95bf0da456f544186d25102a36c56d27a151ae17d931aa623158c98853c3895e4f0a97cc63d25f14efe17d93bea8270d74a094c1f8ade307aa34c02328cf0f5c1cd546585ee05a29c2c38b2709518e3238dd0a8c30a3c0e8545f8c32187424f83af075a18fc27c545d86ee0e0416445a5893603b494591f08b47169430785a2a8b70b1c0f554598ab2198438d54578efa185c397545584ce090aa29c6a30d6d092e134835f04954f8e1c0837d05354ede1a9855102621bf40eb939782be0af441e87eaa7230b9c38d53778a760f1293ac55d05ce49d29bac6810c714b3e367863895a3098c24d8ad0a46f16b43ae48cf8936233c91b52c78dea1cb295ed1db0fba001259ec17116794a960428414a527212c4775291807e474a93bc6cd0a5e1352922c12b05b20af28f8c2630d6943c62ae92ce9f9f19ac042843f082931b6173855d24893186368872e98a3234c38e4c4b8bce4eda61ed2a10e3930ee381879c98731c143ce4c37811603c215dc84f107a0aea618c857111e145a617c7a305ce15749c8871a985b1f0c3d74c2982560b6496381aa97d710e401a9387082a50b41c383ae8f6b0204181858717d61e143da4c27801e19b42cc93df099a171460ed43d0625306e323864d1fed30562df91d69827170c0cc4c1187860f1c1e485012869303627084df1f9d302e2e193d898134e5c4424c0596ea43c25ffc5eb0a7d2ff61798bfb8ad605b25fcc5550da61c625fbc54d0bba18325fac10b262604325f9c271021d2fbe03e87bc89e313c42798312975710dc20a4b75878a127c1e34b5f82ce15942b584cc96a30ccc14d4b438d8a4dda59bc33b04ce08a2598c6cb0cd21d5a592c415093a105a591c6690d8e1d9c3aa4b1f80660eb258ed2170aca05141ba8168963312843604b0981c61f7c41a8af9824e2bc60bc828295c708b44ed4ae1873621848f188b295bf17f43cc4add806a4a4a56ac43908212b2e3369314958f0f841d84ac1893a1b3c63186cf25d64f8c26948b389be12ea39dc52f078d18863ef881a8c3f00c48df461b897647c439d4615a6ce0e162f684148707091406c404d8c36188430a861f183a022c01883f717e60f5c026437f98ce190c63041c98a160ac48f041c38392070c1bcc47501b5071e0f6806a838b) (ReplayFast.packedGroup 6 0xa5c8ed558b8c76384aac4cfa30c863e9a7ffc6431ffd561e8888643223534ce03c8d32ab0b192483d55839e2654ee3218f0e9f133f8c3278f889c6738dc3218e329ed354ec7b45581a202190c87e557faae652f2026c04d1a5d319eab98c672afb190c6fe51b991162194982839b08320f2420a83c50aea46e2abdd541213955e683d95638c8641faaaed5630c925572abbd5772ad71924ab55577a226193c8155575aad23d2225bc643223d0e5e20f8583296621b4438885d23c612dc1cb55738c4a55c600781c2a5d3107c974556f8c863eeaab6c643220155ae321902eaad3190c7a5548d81e602aa72ace550b2e1644a465029a052193c8805389807e4e22ab3c189026e0a12ab2c7f90311558e79295618c9e3dc2aafc233019155763218f28a5d352cc929886d07924ba2aadd55b0c861924826555ba092193c8bb4e55882e395420a5559a18a193c80c55578c8635eaaaac35f0485553643188892a9a0e72a9cd4a9281f54e47b041c38386503a994c88b10ca4ca2a52c4df005a5292a9fd5472a7e3fdaaa9c645200d554680c86432039553e662864f19a53c5e3258f16aa9b51c425d554b8c8642baaa4c03f17dd551e32186491f21319e312800f18cd551632186492039319e633940f1c01550e3249012aa83190c85050a78606429a0bec17d097954fe3278f8caa7b52a48b1553b8c863daaa97c625001e54baa9cc6431ec554de387953586c65002a99c523078954c625994fcaa5f525460e552d8a46491aa07d42d08ea503aa95ced70c863b629eec6170c3a113c9ee51c98102160c8e454b3810252caa94cfb5022239b2a93cead02224392a92c59d0ead548e27084baaa430d6c0da551fa20e044475a551d9f8e0444737551b90ee226aa8ccf3b2573190c79f4ea79d4e044485e526f8c8e4c9a13fd2b904fd47c6775863b1ddd3db67b681111cc137062ee8c30824706f40df8122998747c4937815e890b351c66184851b81545e7d295158c763ea29cfd0bd202e13949cf94ec9fd742e40888ea29cf33fac0888e78aa271f8c41c9511824e543e0ba8282aa1b18ec8635179911252c28bad1750c7645e2a85c1111d414e6626e9398a843476ca10839c805300bc0148d54aa131b4432055078c8e364aa82c4e518414446888863b2229540e2fd81b4811f00bc14b84e5024e023c1ce55018c8e444a88ec29722394af603c829725790ef610f91bc87770ef41dd9434a9ff353c0148f9aa9fb04a408954fb852252c2a7cc205104a22f2a7bc8930b1553d6459947127010ee626f83b88ff706243fd8836a9e7191c83d4c0389ca300aa78d31d09f953be0158fae98070a4c601546180565182993c6550c9a4182021d4ed00864c9aa76c02b29d70a3ca5854e983d60bac0f354e780862fbaa72c0f30151538e32686471ee153861e78cd0a9b7079c0f582eb04293e167db81f71f0952a6326864721894d1e9a39108a4bb3f2431e8ff490bf0e4433886408cfb137457046598cfa49749c9865910bd478609991e08cfb197c32b91cd0cb7196c33e52a5858e07a2310c6210249238641c88e08f971f2ca544b098f7a2c2444584ba8f971894a6d80f30012003c95287cb27b94e6e0158159052e13840ff81250c424e6aa6fc7bf2735537626e88878b0602044435465a8ca01baa34c64719a14e36307861908f545b6015829709ca0494a10938090bf4e3442f47cb8b8602aa02dc4df005e07fc01c815907ae51a43e5805aa2cb4594321916ca9b710e421f8640a8bf0024007829728bd53661b281b4a9af3f543218fd6a6574cac42f54d58abe13daa69c0a9015a17340cc444d889a0c4a9afc5ed26bd52de0408db8a443218c8e5922127255296431888926534ca41cd5489a76a5222a49c531078952360428dbd062611b420953b58ca652329a4c41f26414c4e13982790159233620b84130bd6233272ac4731b7938e6199822a9b8b0f5c0ff93ba9867157c27f4c2586560a72610c02f296d2ede0dd93b496cb12a4227465b91422062026d4930cb63094a5294a9176e37145b284d70c4e0134268852f1caa1394619404d96ca013401784d70c4e308498991cb09ca38e472493490aea131c936d26d27294d26266852f0c8a3952989d4c9103a20dc9a49312809b021421f93691f9e16342368473009a0c4c00484c7078a0f9c3e68199067a0ce41be932f0d2551f698e8282a5cb0f449724e5589ca3952a3cc331240537162728dc49c830d5c1884dbd886651e2610c4e51c2d2ede2728dd696cb137c7204b5d87ca01b259ec3571b792cd63138c2096432cd459e8b2102f22d9259ec17f16792cd659a8bb702e62d729f0c3750371491e1f383c4809b18ac3148627003201341898c218a3a50f4268404d809a3082725c8c5256d38b620b8b2527c1300e60182829b7b0d640f54dbb8c1e184427f4bb18c32187427f4b0797622d6c0968b0696c717c40d94b119b7a370c22f8dba95db2bb45b1812b1621373e176816895db04dc0988aec9b63134492384d498671914724489f913e192c3228e46913f392c3218e52904f38541488e508cb7524c6e788270722189ca528c331c5a51f4a69889f0cb60444298939d09a250f4923465ba8fa00bc14082a303d207b40e893bb1036228c32d8e491b624b6c725489f805e20dc4178863113e4e041cd84190792)))) (q (q (ReplayFast.packedGroup 6 0xe44a84802d0282517c0fd811107fa137cacb8c1083f7517c02681fb23e10e5e85f8645216d07f626f839683f7190c77a4141805a517c0a084df220e1f8c3df883900a2545c66c828f2b3a518409191db024e074c14181f503fa07ec0c7822184420bfc627922480a35294461910710721f8c26f802d009a0a4c99c86d922da477c5848125024e0a0c173855d02f2227445988e911021fbc42e805102bd0506a2f804d25b63a9c27282931fd64b9c0a08c21285d0506026862525ce0a4c3689573005a003c4178283255e0bf418182a30d12044c62e8dfb218201f40028041006e50849cf8cf703d651cc1e4814107891a263138625001e0444755859927be1a243aa4ea787fa3a9c088863b1d45517ea2f9589220e20e43df87e309be00b4147959d28c2074c8b68b090506048c092828104b2013c171821d05fe0764a33cc4f2a8a2deaa2fc04d263e190ca17d50b216d508680b81111d01496e92d945aa727193c98fcea5022242ea973ce6b02223e8296dc04d1d3a044485452bd8c963bc2927c2c70a76493c9bb41418012003c1df81410a4a01b472a9414a4b70b1c29d937708e64d64927c1e9183e054a922cef10c963bb2910c6451df545c60208beea2db00b4a529107106e1f8ca885107805a137c9944c538c9e3be2597c6431cf517a632285e890bf0ac495847dd8c8a420a3e5c2b1263d17a63258ff689fb192c8894485aa9642aa226d25b07b501362268643009a3e8a226c04d1f4d0a9ea5490a083c756a4883412f805e04ba0e3c445089904be14b84e50f95023e3249170809b0a9c026808f025e12140e380450afe13f20e3c485025e023c02682a7005e04a42f48081052e139427e80390f961b441c88009001e37cc629900f19de35b40f180f303d250bc0e3820b0832190411280ac8f971084a1041c789ca0a5c017800922da493c0ab81c68bd31214097804d2afe41e227ec4e5005e4af427e457faafe4f7227ec4e5052e00bc00487b90f7a0014982881d10ca1f7420c937d07360494a2f81ed0792055c0ac84fc890b023c02682a7005e00fcaa4807d10ca121401780050fba1ee440e8009052e139495e937d260a0e6c09281ed03e610641e4815728be13f60388c82890b00fc017808f00fa00143ee87b9103a1ec4aa48865034204bc02682a700120a5c272937d073604940f683c902ae05649c9807119b504be0269220811f55d4026c2a70da200bc3e5808f025e011427e88370f72192403e8079010242acab9804c825f023c15387cb05221b44017812f00fa01e4040804d2ae6405485594b10fc213946108127105e543a097c2a72aa204bc01782912962218c3f087cb0da20e4432084e527020e6ca7692e6825f0a4401787b9000a52c4a829018811f197c78d802f054e471446282912962218c3f0885f0f9604bc79e84e50246023c093812527020e6c36d85b90ab610641e484910f420ca41e283c30326140422d94c30ffe201440391f5105e20f443b88ed10aa0a0c14092db248a10ac3b1857f0e6a17a2156d0bb0c8642da097c2a710be1f2c156955d007200fc148802f29621f8443184e5024e04949c0839b025e10641e48b2f0786085c04d94ed090947163df8839297d0ab6148802f0f7200148e0881d106e230c3ee81d105060a0496d825906320ab42728c21024a1b6c36c87a118d91f2ea5487cb0c9242723e5d539238a0a44368802f295252ec03c8081202635c484c94b10f9642744318cf309ca519aa5dd4a9202600bca9c8291295252c43f088630f721394aca91db270220bc20c94baa9e30114a7851c5852200bca54803f238a1ee441b94b109fa404aa76c419005e0a442728125024e5654097882f165e205c61094c30136568aa5dc8171842517c6c5485f854e1b4442f5463a9623c6a8e2c07d1e69078e00480f3285e47140f1806f00d60f9c6e751c581e6003c8e280d908f206d270bd58b1c2d4f760409078854f4f741539562a7bb0a9c83d5221a95241da6afd57329750a9e63382a699b354348614c678c92193c8624657a952193c8b142a78cae0a9c31d959e8caf5434153d5912a324d44a31802f072204a4004800f0ce20a9c1478ddd203255cc80a8081083e195c9108cd9103a51840e981ed042e087c6af93dd01e6534c035837b02d10a9e63394ed054e552aad8c313252a13b426654ed98ce42ac040841f244253b2aafc1ff28c1518e03e802f007e001440b87b1034251840f69551272707a40f382a32abd4d46a54957aa69301f401f92318f7253b2613c0812691228623c84710625206629a867b88f20f1a32fc6492ac119663278649230d138e1e38b750c4e138a32bd23103fe2074a3043fd87fa42e2271c473184d0ff631d90bc854f53b43f0802f051e048c8e58863083e518c9c9865909c60f2432f8657043a086c1e1946108b6206440d83fd114220d433d828105061e8439b82ad054e4d42829d0532b5f190c82b55ad8c863dbaad5c645232156a63219108ab4f3e343218f90ab4b17dc06d55a3a8be359aad0c64320d9567e32190d48ff71fec142556faade3edaaced4a529d9566e1bb822aa6574cac1ce526d8b0649b2accc58301021ef4936c88b10ea235c280926cab2f116c79e8c098b0630244594f778c9e3ddaacac125025e0a02ac9c7bd2651564686186432199563e2ce8754ab1b) (q (ReplayFast.packedGroup 6 0x116c1e490690c721b14a61905d18064162a61c4df0736190c430907123c650faa5cc58320a1519e14991dea0d356bc8348c092ab54df67b792159c2e044a834c1dd0cd641a282fd55d1c2e1a22775c1dd009a005c00a86cb0c7219a490a8eeb1c2e417a90ac015009a005c36586390cd20774834c6431dea385c834516d84e238e232dc1ed28c1073e32d81ce8c4318840e8510d8c9e403a881d10d221107760ee9578a20344043259102a03f17d43cd4b7b96f6193c329918296f7407c826457f8606086e987803f00fa4c720eec1dd022215fca8c828f009a005c00a821b0c822dec9be883710c652e4810cc27189f193c90a4c27a03a192c8104b7b843607742bf802f051e530443294b9043b413c86b86452189086e2bf802f2a3245b410d90bf2ab5086e0ee916d022215fc0179519051e1f8c3df8839024651840e982830502087410d834305ae55140ed8e81189e40546138b7aa6fb0a0c14083031d560ac4811516d8afe00bca8c828f298242fc2425057a0ae194c3279190a0af45b482b41dda6fa044c09481dd0cb250820eec57f005e546414784df220e1f8c3df88390246049c092946103a60a0c140831b02ea0b6410d83430f7a07740279466a17f219443a90bea97f193c8c2537d82264df4a5dce17072d4c369869190a97315fc017804d002e005429786cd078e0f1431c83c908164d0c1cd4bb5856a2ed2a52cf4328ff192c79f5463a8b6517e3218190a8b744843229112a21b192c886538fa71e51829cfc3fd0c9e3c8a9bed59d0afd4cae3219118a60311d41e34ee18c863b820bec17d25b1304603e803f0342304407152e78c9643628d8c64f23614b6e3218eeea5ab193c86b52cfa1ae4ae632190c8a4b71924aac51bd80fa00fc0d0956501c546e6a9b870a9f1b192c7ca457fa37215fcad34e638c863e32608c7e702792f963258dd88aff560c2bf91bd1f4e304423a8dc9220e00b4aa4864b1cd6398c7d54ba38c963eaa3e6c5c90f991a96321902a8d3316145d186990d4a2f92827c643209d489630c8613094a167c2084f2d9e4a1914796517d8c8645f28ded1bd0afe00b426f922500a23c4a927cf950d8a3e4a912cfe3237b46f4a9d52238c863ff28dec57f005a137c0288fdf8c863f7a8dcc57f237a46e43278f3f0c9e488c336802d09be194c86b92251d49488e327804d002e005431c922309be00b4259865321ae044c912d37707920e6c43091e3287e4362911c6cb242b194c86b51f1a3ee06ac8f3c7c711f9304601684df182146f632f857f005a193c26f8051215d46e6a98857ea2e7194c803516d8c96416a888c6f10dde1da427b44c9899218e285fc41f01024c0285bc64b1f7d15fe2bf8fa2a09f192c8644133831204cc142501f8c96413a7f5c70b06c60b227ecc70f0e1654d41e34c27804600e46134f6d8e9a30861ae879c8aff15fc61095ac9e1f1bcc3768ea785ea4f522bfc57f1842190c324864520ae46440898e63a16e398a72ac66d1ca9398e92d93bc8aff3084321857e9c2f493ca2d90b7277a17ec9ac457fa2e615fcad54c218c863cfc6108643005a385c70cc64521ad385e00a8017009a1b342978639078a0f1c1e484750816133426b839b10ca3754aa4931e98434ae43218c212aa5357e20f808125a9300e1818c029843190c857857f883e15fa5dace6505623cb236cc3031f59190633692ce8aff00b404092d509fb14ec2978112896f0a4c7ec404d809a4d420fed4a92a8507eea54909a80a3160c040841f26550136028804d1e9201340289568809b0144026807d0afd013661080511cc612dc02681fd0c8243f4ab981fb032313f488b404d896e398c26f8c2102223a9c0178051009a0e4488886d1052e3db414f84fb220e5294ac987e30f7e230c093812523b646f499c86d90322063c171804f04b215740af87ed11ca488c3b18bb50e620a82320c4b71cc6137c02881fd0c8255cc7878e11008240aa320c05121f912de73184df18423a9c028901f1abe385c05a81fb220e52943f187bf11863fac320863b096e0a5c7b691bd26724adc0f682170eb23864a5c81e68c830e4432086d12b0d3866892958d1b09385e6af901f1cc6137c6108ea700a23facab98e1703f60a5ca528e1911864ada7f5cfeb1cc6137c753802f23cd42de9de924f01ae516a6afd01f1842357c05a81fb00a21f726afce6303fa01446af8feaa03f0144ab54feb80a255b20fdc6270a76493c16381fa9edf190c7484f6d9d4e00bc9be87bf220d3a2676c864f1d113c3e753802f0c4a003c3de91b89d4f0144ab74e6398420444028804d2a3e0144ad44c2180a2013461092152a3d308690a8051009a190c9a346898c86398a028c051005a30841478689220e52943df94611e7607d4a314c5d86ce5002610c0511e1e01443218f128d1301440268f6d0c860ff673181111edd07eea0d87108283116c6044051805a01340a086710c7607ec14783fd09ca0144a178c21105e4abc344811118ba50849cf91c5079223149bb92b7217d31760fa82b3277651fc85f4689809a050433883fd00a250bc27281fb051e00b408986892842471443288c507364adc1e48ea90a5e0f12344c04d07fa0504338805127250ff60fd81410c7619c40268ea719b2441cace87bf203e07d4a3041fb828219c402681fb00a24b9a0fdd5150283) (ReplayFast.packedGroup 6 0xb41468f9e82eb005400b804d040619b49078051009e19447d54051809e46447ce404f82ea0144016828f009e464484c858322f222ca028c05102eb0a3c26f802d07721f8c41c8127050605d411e4051809e080c8c8804d002e00548098653105619a4028404f851e137c01682030cda208c15e8265103a20dc3f194610506049c0928179009e22cc440885d073a0e6c1e483ca907f00bca1a483d842e1a52415d20f2149208e007954c8fb319ac83e473d8abe1c3a30dcfa50cd63e7a120c2c3048207aa1ddc58107750f2e20c8009001e0a3ca3081d3024a049c0f682170136055c0c580b100e23202101c3cb0406538a215c2770d850f2e8c88203281d0eee9f69322847b0eec5844203840608f486c42bd89be00b414782652a262c2211ec64d04790a361dd8886851345f48c2426590ca222c00794f4847b080c8c891648407080ca7992da84073bac99592db2a620c0c2c2802d09be22cc8ef8883110a22044458289051a1fdc46d885d1072539c8f2873d050a0d3c18185850c361e84328839b073a0af4326864707760f441e585b71086210441e883f110e1f6443c8823105623dc075842b040608f48fb86790ce6181c132884ea657195496dd1912a824b6a028c4df005a4264028909ea653193c329916aa5b7464484e52c98cd61b0a93fc583216949e6321909ca447429432590a0a4433b4c3268efaa2b716148ad5191896646428f1c7670d1905f6022817d0f71472e73f864b1cf547163258fbaa3635524936519d8c8638028cac2750219464e2fa8794a2474cac8915191811e044cabb8e1728c53fc61bb87a691c3238439e4397807e048e03f87b8811f048c04783969fd33fa47f8518fa316190c8c84fe98c8a3fa2091c123011e42ac14791070f7e20e49d09460a157194c7d5417d8a1a05f2834c2eb05951fa61b4879c82fb1fa4444817ca0bf01f418187caa0ab4b247ca50498c9641c27efc07100da1f9e13a820e827b143415a80e324961f9c41a813d02fe4c3a7bbd22320113dd632590cc9e5b19147fe45e98c963d0a0c7d31d261d048e26f802d011e07740c785e902463e0a2f4d59d044317a47d5418f9e5a567478b8f1282470a3c88387e30f7e20e48ed8123024e0494a3081d305060a040c782d904b208827b6c02f09ba47149944f2b86ba0c2a793c7671eda2c8a78dc7670de53bf623983c6819306840644ef98f6a49e49c54ee1a336192c8cc4edf9a52192c6924e818c8648826ebc28f050220e48834d2d8c9e34b2629c1a103113026139932e9147228c32491a2980720e493647cb808a1f2a57ccfdf1fc52b86865864321b1236667d864319f1228e838864320cd19f63fb88352acd197e3de924b10ea49fa047d4fd005a2be445193770792385c32f867d009a005c00a808f0c721b2c36288d906062b841478283106e20bc43188170736518427281f523112b8682c84e5298d23661e4905d232a0a3c27293bb03ea4632047caf911464ef422d8e170cbe19f40ee8c0915c223646018303051e0a0c41b91cb23a2023a46cc30320aa19ac1479047050623648e84ae195c24172604c669231e193c82a4af99146385c32f939e9147197c7708ee28cbf19f40268017002a197c31c86cb0d8a228c60493771c2e3bac6298af92ae2441c8b88e0695f30a7c1c884fb0b460a3c26f9107179a1f8c41c8af898a70f24a6190669813228c00a804d002e197c31c86c50cfa30247408dd718a53a066048015009a005c32f86390d963bf2604c8a3002a013400b865f0c721b14365867d1812375c96d8ef89cc3223428d4dd789ba51da604c00f1d2a3c0426e82912982222c432939909764e04a388ede9147005402680170cbe18e436286cb0cfa30249bb8e170792228c85583c91efe137414893bb03ea3dd2451cf2b11463cba604cc09220e1efca3081f51d413026147910729823a0232fc67d03ba375c32f8113277a3984604866b0c920a3c26f91df2339302622d865f1bae3024775c28f09be477a604cc09297d398608993bd08b6385c32f81dd26fa41a482446898c863a8232fc65f0d12385c78d46898d1239826ebc1dd009a005c00a94250cd2375c7938eeb277a116ca104f2783ba3a8c9de8e1708b630248254dd783ba0a3c88387bf10725304a30828103b63c9a601c66b217119f6601867d27252b8632791928cfb417c9bb83c9277a116c601804d002e00547bb86390d961b145709571267246c42c2867d1166222c8b88dd6a363137c8d88293220e0e6c3f1883910c2049c14191e302f222ca99ccf4521573d04451c4df0526441c1cd883910c20a0c8f188a311661cdc99c4ae195c242ac2c284df1166477c4428293103e47447f250ab981242d2570cf4515c23cda7bbd05f277a300c0ee8f77215619ac23a86491e7a137ca76943f111645c472254ed8c9e46b2855cc0320be4ef422d86490cbe30248554ae189be16045704f77a77a116c0ee804d002e0054a1286691eee0774a10cc090c9e45fa927c64f1dc5482600b80150d96482282fcc031e4b193c7524efd8c9e3bf2775c64f1de9300e7758c03242a417c7929421277a1bd40ee804d002e0054824937d0c72137c83391df0526493a33ec5850cf94df6335901aa093116c60490489e4b48546018f24a0bf48547468c039dd6013400b801520be48549be93bd26ee))) (q (ReplayFast.packedGroup 6 0x3362450c37f114150fe1bf952e9cab0dfc72a44e386fe138a560c37f158136f61bf8dbc844b0dfc11244f186fe13c25f5c37f17d550d61bf9450a7f30dfc9fc53f386fe4fca168c37f05a14aa61bf92a8a52b0dfc94a522b86fe48aa311c37f0c450e1e1bf8386968b0dfc5a2431386fe0c4a188c37f062150961bf83c70bda2dd42688b35290d2fce0528bf28c2b021c30a5423829e5086176816ca81f0f8ca494c07871218fc6035407806608f29c7c6cf099905d631d8174a63b161c8de40c7818e1eca8ffc6c10d212dc6334838923fd2c6e08b8b1a907f137c41f4af58f3a2b2a566cb71159a015457a4b2b805e0742572cb2715ca046c59552af851e4e3a94cd31d255d2f6e21b929896d719548834b6796d62f6c0968b6696d704c40958b6aa5cb016402b8abe807b00f497253f1a51205a29f6c72d27aa15a426853bb83d209a40f553ad841208fc0f3477f8ef65064823877ea51315942b584d09bcb0fb41fa80332511378e6f28ded08be378a979c55f0b8e0c4a90fc37522c30dcc14d515b86c205440d951538bc61e7c131869f243d3d9e0a881b49ebf13dc97984f89ebb3d7c7ae915b22a53d7e7b391610b0e3d7a7b3c5830b023d9a9d0c3fb0b564e7e42a88950b154e66066913aa7270edc1ed446b876e11aa9b5c69f0d6e4dac3c54205840a209446a538b83960b229bec93f1282006299cc33904514cbe1388228a65712d42c4498d9316263400c48df899e133436688dea5ab0cbc18552838146502a928d2510e3949a625480a30b9a11520c2c583030944ee0f382c898f71e6c3854c75895e4b52638cc7518e2139463d4c7589be138463a512f839a3c2a828c335053541362e484f898b33164632c64d18c9317e632864318bd411e27692829fcf0bb49344f5b86a206a2720c2e91c813d562709466960f52fc8284aed95da2c1a629c07d18a52bc657884ba9e1b3c347a9cf530b06161489d4f53a282161c8974f0d9eb63d542c08f529e173f7478c8f0d0b023c2a7eecfe70b0e16147ee4f2fa7e217ec9ac81ea983b30742414f23a0e23ca42c3904c9e433c8482e8f230b0e411a790cf2f0b0a16047904f2fa9723cba920d49524814ca62df84050b41416682c903309c240e282cc4e509be4162993c5430a8215841e1423184e20284118532381b2540c06e52db862e4b6a978c4af0d814ba62e7819ca5b70b7442752d98bf6033c0d952d584f2042a941c6c909a549ee1af826d062149ae2b68726a4b71a44346833b0b8e1df2920c55f1c5948e62de855f0bd60c4a912c6ed066e0a6a8dfd1bf0761488e33a8a7ca41f01ec2108400a3fb1c942b88151029e47ee1b082caa3cb2c945a28416a3c31bbc387833505d20a6a8efc57105f61cb246bc8d723fa52ca8e4c5f50ead46fe1d993f909a546c62f784d4a33b07b4a6651918be612028c2ca1314360edc510517d866e0a728bcc3b1075e157ca03516583964082883c1cb2aa1432e21c83aea133424411c9010a04728144e686751411404e0e580189dd7087c0e94e19847241fa063d1fb018d20ce324883299b31b3cad84c29869a30a2463c5df118d323624f922489c7138c9fd48cf8382233a568c7a515a132063cf9240980f072c9414641871a19025a1c38d28492b063368ac0961319549944ae180fe52da46dc48d275918563358614910b00cc93d48838d924bc2419d561026b04d4323802d026a20cc7d187bf1116137ca1147bf8f7e20e4421c28f295920ce09a8647264e04d21e5c02f2b1109961c591be8303190c646417d98fe19246444135805a04d209eccdf0c92345a09ac2652af604d4242808125d2210c1e58833027a05ec86881811bfd04f644194d1007e04f40be4883a19206046fe4833908620cc43cc6431c310f2e1e58484908704d424292e9079621e442191b11bfd210e0e5838b0cd22d0c44186431085220e8638f6d1f4521e609a848507964ba44198643108643321e5c3cb15c1210e0e5838b0cd22d0c86a8f6d1f4d20ce09a848503960e2c027959924a600e41e48cf90c3e35dc21091c7296505ee36386690c764e1209ad55b026a309caad813502f64b5209ad551026a0c0c04080450772522c443828710ea135c26e91c90c92432c8638cd921861b2c78d48238c861914837467d908641921bcc32d061504e63b3874c826b160c040813529221ecc33e80e2826b160c040813503121fdc4198885050a04e446b4135826a4782132c82b04ca0de441183910966013c094889f03960e340e1808708ea4c04336866b07861584912854107ee183c2f5861f08b21042437c63b24710de69118265905655ec41183910966013c094884104ca070c043847526022064120866d0786148c0da922507ee01741bc485f8dd208cc32dc65b03cd210e3259060908346746fe482ba4b65542411d549220d060601f813c82fb436ca6e90b282f71434022817d027a20dc987817b030221ba3f1c64f236505ee02292d902f604f21e5c58301020c0c93687fd107204cca4543b9808a217a15ec5f30e210a36327902284cb072c11ec38d24d5080e3278f968387021c0e1404f809e538c96d41758ece301a027c175009e137c016919120ee0a3483c4175809e464483b804f09be00b4101866d009a005c00a920f210641ec28483cf286901463b3868e809f01440ba804f09be) (q (ReplayFast.packedGroup 6 0x1d946bc90d311de025c0de83270f42441c7d2907d04320c04152d2b303e20a94a664829847604943c18d4b12da07bc005801102ee02c4318862b0d2a186433a8a7d209629346bf8d4f1ada0c0c1dd423b824a1e0c5268d4b12da07bc14f86d1001600440bb80b10c6218ac34a8fdd0c321cc405b88e3105208ec33a94b714f9412e0ec89151a8709e4361423b9a8605c44c8941b016a35e40ec8915019a27ec1288345220e193c11d47838c6218ac0bb81ef0d2a002c0088d4b016202642e883b30cf21e0c2c8917d1af11e0e33c8287013207bc6a5800b002205dc05886310c561a542e88575024a3f743c190d3209625a404d8d8111c20a0a825cd43060641f27eec6350c621d3c7ee8a4d15061cd48698d7f043e3eb27eec6791e2225fc4b4873521a53c4604d8d78824b0cac0f780990c6a18ac092829e9a9718d40f780990c560a7c37682f520a130f60fa8c3c9a8f35b41818d3e9a870eec7884d41817a258a474c1791e8107be14f85c10b9602642e7833702ee1b943b9876903de0a6a1ddcd3f043e3cf20f7c0110c62105431a801509a60dd417882f305d20c340f78951152a04644bb41ef8016004405881cb1e163c840f7896112f62574494896712d21e8c12c81f303ea0d0c18c8c6d057249d20f7c62b00160ecc78683bb11d207bc04d8119126123a64f0809b14ed0eee785802f11d229440bc8d471a82350c1dd8d4a91d3005400580110232137c9be81791a850abe53b81ef8232251a0ecc0910126276a0bbc29f02ee172c2e7877322d905de19980990c6a18ac092c6ed05ea0a6a08ac62b0c6205dc11640998c5618c42e285c7024a04540458099045a0ccc0bbc68d04e608a208ad3370b7a0abc09285c90b8e17143188011292a0a1c30c86170c1e18ac825829f0d2a1b44373821716a20ccc1ba82d305e20bcc174811512ee25f4494895d12f6259c87f855d246e23a43e087ef28de1c7437a86fb0cce25d44b5854107ee04a4024815e822b1b442d394bf03b22adc3d18115061629144e48aad037a169c0e5863123ae296c0bb8f0b1e420c6c1a1819303de481a0ecc6d10c1e169c31883290eca045447488ed0f82201c0c9830b23ae05dc51f8aab28de1bd437c8799155d05de0e5817902ee3f747908a2f135e07648e054bf802a002c008895112ae0ca43b288ed100e064c0bc944386164df299bc5c90b8a19c4a5f916d9fc208b2899c5d709124e8287fc7310e6e0c344b4504b8b9217146bc8fe180160044055916d01610abe00a9047053d049630c860f09e20a7a04cc2af0b8a276ca5f86310c56171c34a8fe10c620044a4a862b0b8e171434a94bf055e276c7e585c912c2026426b82872266074c40e881b0fc2218c41a839b053e18c431585c70b8a1a540089495297e43fc0e5904b0b920abc4b089ed0652135c14385a70da21b9c3b289eb11d204942ac93370f82510aa5fc2af0b8e27b42e289db0c6218ac34a8619297319cc4f494b7a7c61b0a157c2af053d45f68568fe18842423a7e5cfcb08423f8215bc73106190abe318862b0b8e171434a800b0022172405885bd29720abc19591d722fa0adc5408aad14b6026c0bc8d46856f35e404d8a7b056e29328bec97712fa25a415bc73721a50abea5c86e70da218c431585c70b8a1a542e485a703960a6c16982f105e60ba48be897d12f6257449489670f420c9c3b28259037e23a447792b30f8251bc15b82af205945f614d82e905e252e49f186e70da218c431585c70b8a1a5400580110b9202c42de86190b4e0c94a5f8d79013629ec53f917d136e198ca5b54bf83962a044e48a450136076c6b454b9a7c618c431585c70b8a1a5430c94b9150219dc3618ab2a97317142e393e30c6218ac34a86190cf219d4a5bc6c314f945f614d837505a60bcc4a3855d187a1cc439b830d14993fae4be867912d92fe61ad933e8cbb002c0e586170c2250f44f0865d0ac615842b285250a4627ac4eb8931059e274ca5b943500da09d410782f1297d1976a1e81cb078a15b41f3856f13d608444d194c317f21974a5c4bf9878a15bc498856d13d60b9c1e3943d13c21524308801503960ba47f58129029e0d8416586f5298e2424029815f0fe6234c5fc946f13da1b448be54c7819e06da7f5c63503963fac16754c392622784a5fc11b139d52e62b789310ada27ac4f28635002a4f0438789d30df604c477854b7839608444d1866700b22e166728d290566341a5acc2e50cc61c6a5aacb59019e03445aa4b5996b203345c254ad8a9218740df811702322e545c48b9117162e5c2ea81790ad21e943068857173220243fa87c110ce0b9c330819328b2022ca56815f0a220f6aa59c26301dd52b6024810f022e2e2c02a8acea9230f1c5ba85ed06254b2e2f685bd09ce22841898387259550860a781550ad65082105c20904160c42685c5cf067a066266acd0b19920a4c66a4d0b851e0a5c6854d279a4e33441488d06a90f0e9497983c4a8ef17cc1d7849d22f14d7e268935f09a951ce3b986f2a8e31b24277837e947328dc51c8018a8cf19b40e1437f86fe1342530ca5f14c218e28dfc627273a14c4a12437f86fe46fa8bcc37f22f14bce1bf92f2a4f70dfc93d524186fe49028f2c37f23c938b61bf8e2ca4730dfc91c4e4186fe390260ec37f1839071e1bf81c6a8a30dfca394cd986fe) (ReplayFast.packedGroup 6 0x17342e185c9142e0ecc20a8f9b083e3e7a092ceeb0432025c51584490c6a18ac09286f3143a3ea43ad84e11e323eb47d082d11f35049677580970b7a2b7c0924f199dd6112404b86350c56135c27286f31f513bae22480970c6a0054005862b002218c42e585c10b8e0ecc20a8a2509a6287460687691e1530366068fc709ca3fba6becfc10db23c6256fc0970b8a16f4515862b0c6235f456f86949afb025c2e489650b8a285c224800b0022318c4e780b10cf2026c6ac4c6380160044116832d1fb920be31a86310eaa3c2a224c82f089123a61bb830a905f1dfc4748671012e002c31580110c62172c2e085c71e82285c20a83b3045a273c10f83008893441c3bf877711d219c404b8635002a002c3158a2b211e285c2df8c630b9a171409286f3143a0bf441786d31b3a28a422483b128da08b44d389cf03ea087c6bb482fa17a00ac26f8283212620bc22488171dd635f2847c0970efe28ac47486710c3219cc33c8a272666273a842c671043e108c5714f41801600442e780b101560cec7a0505d93c2047c4b04fdd81563d06138822a9aff409432790e891d308643bfc28f0eef5614883437f812e18d431594728433025c6bf8a1d0c6a0054005862b043223a437987730ed2172c3bb877f076642e426f908e8433025c6bf8a1d0c32185c31a8015001618ac10c84d306fe4a541508a1109ca3cae83a909706063cca10cc0971afe28746ce821909c242e26cec4e509c2422a6bfc097001618ac00886310b8a171c2e485bd142e25940928adf139e1a540588f10824b28944b28a2b0c6a18c45088755024923a631a8015219e35fc85e8c631b3a134c2e488e89b3b420404b86190c2e4a5415090dd1e820c0c50848e9812e259431586310b8e16f434a8a2515be23a45084d7fa19e025c31a862b002218c46bf94950b8a171c2de90b10d2a28942c08adf0eaa43726bfc097143a08646a5c4df212531ae005862b00220ecc0588d8909ca367256fc6350c620a92471c119126d225e1378829865a08a23c1c2f70016004405880ab04de018c91645d1851e0a5c88a45418ab215022bec11b1251150617088970daa4942223c33b0d0a09cc115443d851e44721ddc37d06150a9619682a11e561d3210cc00b0c56111c1d941ef8396099c122417784e61b0204cd5551405025e31a863103de0a7c04b85bf0f06026205cc1f303ea33e204cc0970b7e352c30782a1087a02e42be8219054a1cdc4bb809902e220a44cc4099812e16fc04c843d04320a9439b8a9502ee00542e8863518c63ce41dd844709be3cca1ddc08b05fd0a9610c8d4b012e16fc2e882a102ee10f405c857d0116005431a8c630c1e29544b482a51e7a10ec17fc3bb1e0d0a9652a8015001600440b98829131908666a582a102ee3d142a085a70ba210f4193829f0da21d8447781771e8a1e84143910718d642147d682ff004e0864152457d92fe2abc0928a5c817310f404b85bf054202e439a873314a902e62e8843d064e1e840bb8d4b012e16fc150863503de0264315829f0dda0bd436885a70ec2238c47788f11e8a02e42a0c18d12d102e60e58349220e31ac7d6821901724acc4bb81f10122270c3f3891e81730d242ec80b8887b352c04b85bf054207bc4be8a5b155a05e421e8abb0e723d1221ec1ef01322a6c04b85bf155a00546a582a10c6a318c52d897d02f23ce425a8aa50c560a7c37682f50c1e1c0c8b0879882ef00546a580970b7e0a842e8863518c607bc04c862b053e1bb430b860f0b4e05dc4be8a9b14b62ab4192817903263ce47a287ff0afa12d439c880b154a2aec38185410f322b7c0948341034e267a0bbc0970b7e0a8404c843d02ee29440928a94887b00546a580970b7e0a8431a8c6312d225dc39b8f451afe10f46aad27f218105de2e88327012e16fc31a81ef013218ac14f86ed05ea183c2d381771aaa0a6c1b98fdd0e6e1cd44cc8aaf068e05c43cc81930e061c143ff8a9f147e202c2f08137034d3f7631a81ef013218ac14f86ed05ea05dc6aa829b06e6174419380970b7e0a8430785a714aa262c39985db02e629740c987990ffe1bd43818705111a294c51784b5026e152c28b4f3d9e6e160479c4d5582ee025c2df860f1aaa1cdc39a8829155d355604b85bf0542183c52a873314ba20a61b4879a82ef174419380151a96025c2df82a10c6a318c0f780990c560a7c37682f50da205dc30b860f0b4e02dc47188ed111a201c0c9811905360dcc4148a5512a205c40b68999036e35fc005801129c920a600a800b039600440bc817326fa26349df81450252294c2ea84b50a96145432a905c8ba3025c2df8d4b03de05dc4f685d103de025c2df8635053e18c43c1cc150e9a0cac79545d18ba20a844ea45d193ce2584092c1790e6e3d1204bcd4b03de05dc04c8619001618ac31883b30ba21a54092809713b627b44b089d50f06024c48488290ce6350c4f448299052354e83e90d306063cf2414c59122fa109c21190888f0705dc0f7809713da352c4ed86310c561a54005801101621864a5c8d78812f0494318862b02ee07bc34a800b0022352c05880990ba20ecc04b897d1502296c04d8d79060216446a38d7e860335bc20f8d728477354c20f8d54812f0494318862b02ee07bc34a800b0022352c058829f0da20a1c2d383270f0625b4526823b1052))))) (q (q (q (ReplayFast.packedGroup 6 0x456e08d915aa1ff15f44b84f8b926e15f44a54ba983361c9404b81cb00220e041ba84ad062604341fa83c7173f17dc580c24501bd214e5128987102a28423f6ca2b12ae045c4be419b8e421c943688097002a002c0e582f905ea0bbc17d82d306f60e04024806b00e212b418985d310a61b8c7c5927f07da0e441cf84ef21fe05449288b9f03362a944ab89c902621544743815f03ae1fac504880b236e033405a899f069a06aa0cdc00b00e201ac1bd838106461fb40cd8947129216dc2448ba916021d94216887711d52c0633886730cf2484c1158b009753025c0458229033a24c404d89288fdb025c1bd8381150e29e42db84890fda1d944758877085a022c114819d13ca026c4ba47ed86f60e0433886730cf2484c1158ba8833706fc02481cb05a60dec1c081310aa23a1c0af87ed0fde239499985b70b5a16ec4db8a7b12da075c0cd89fb01e646da999c7a110ae1d943389213266629d42468a7ca66712242498a8a973f24ec51a8a45147a28dc0df85b709121e84191855110aa23943b286710ce619e4909822b173d494604b8635002218c41bd83750bda17ec2fc874d082a0c340cc933324a224ec97ac11712cd494692892f4a66703448db52f5926a045c4b1527f812e002c038806b095a0c4c7f288a909ed44be4d58c45225e28fa928c6310c6a1d348388f519392270c4c08f51135d41c60e581d71e422abc4a893b7153d3e2e04b800b00e201ac256831300920b4c5068937134e28ac7c583ed238227c40eb9071078e28842fc93b7145941c64f88a2b0c6a072c31885f30bd617d450d874d144a28b4354873320e147060e58381222b0dd41224f8b8f4224dc0df8a0d0ba6012400a81cb073e0f8c2778a1721fe16dc0a88a21026215440af87ef1d0e215c0eb8489092627c450d93e9144d3a1e7438e930a123a2a471c09706260fb47f284f690a71c9404b82fb00160be4038806b095a0c4c390862b03960bd417782d306f63fbc8e083b3222a03cc8db885311c63e2c9288a0d13e2269c0eb92f520754946928811b12754946912811b246f24b40eb8934a44b072c7c3828f2049238e08f88e29f17025c7c5819912c93e2e005806b1f16481e08d892c9f17072c08d893b125224d40eb80a11262073426f8f8a988b274c050896690a7002c0358049039628ec50e89bd129627fc0df825303ae0d2c08b8971014227840e6831f188a214a88ac2fb00160be4038806b095a1c9431582f523820ecc1f6809706263fbc31a863106f60e041ba929b04520674a168479078e17ac2fa830b0eae479c88a8a1d13c226f48978a94a3cf25844b2895d225e25da8e0c37b2382475ea05911ca383002c03580a3223945b618d832506422e2288ed11d143a45864a5915b822e25c288ed1150afa259288ac1190afa24da87fc5f7029a150a834c1cb20d143760d391e70f11433e3d28261109d42e62f085e7154d42c636b82e10e31424e0e58246a00318d400a9000a11f025c1e28525114141769f181cb243e0912825c2ed06c60b2a823c5210369402e51e83b7146140062b3856109a13b4e32a8ed29fdf18d400a84d10bd6134a7f2c635002a14a41e385ed09a93f760e58e931f9719247784fa5839601240298eea9e8312542db80ed0ec623943e94f198396084404b800b0022018c17b8161041e0c4c137849d01593c560e5804903e63bae10889a68afb047c2be4d7d8016004431884330826128c0554d4fa0ba273a6a3c6350c560a7c179922495bf0054005801114aa05cc4c6475b83960842224c3f106fe1d6c6658ccd079e11223adc1cb06fe07dc7c383d7089329bc3318a6c86ff27144e3866113650b46005806d12aa250c496866719a2015c47f42a584de48b211dc00b00da18d431581cb1c7208ac1bd833b041a249453886ef1456272402b8cd484332a341db8a6e824b456c0db4097801618ac00886310892025c2e285c70b92525410c82a501621a54092837f150227b404d8d5905a208ea092c631012e171c31585c504320a9434a800b002217240589495024a11244b689611fd63ee46ac8fcb09e61d6a1bfc631012e171c31585c504320a9434a800b002217240589495089218641bf8f9f1f4a108c5718675209629f2417cfb90eb70a4c800437f812e171410c82a5001600442e480b10892353a168c00b0022025c2e285c904320a94058844909e60b4210cc0970b8e16f422486350c621d541bf875b105e08642c38f990db2295210cc015012e16f482386310022525410c482f802a025c2de837f208e18d431885c70eaa04942248fc10526402a3b6ca5d0d5227d23adc015012e16f41bf9047024a112478485cf85263c52152c631012e171c2de863505490dfe3188011012e52542e385bd089218d43aa882f14aa35f47cc83031e0d025e2248635002a002c31580110c62025c2e585c107661054269837f181a2a542e789e11e161db47a0822c8b9f025c2e584490c56002c1d980150b9e18d42e084d306fe303453b89710022085c04d80b105a10dfe31a8015012e170426986310022172c20a862b00160ecc2e784490ed20dfc7a082a1045a3c2c4bb8a7b13ce295404d83011a8e434a168cd5b024a11241498d50843304942248fb305263f9204bc635012e18ac379812508923e641498fa8824b112404b800b0c5600443188219024a) (ReplayFast.packedGroup 6 0x19c4045876511d623bc3e192b301da0d2c05a91b7126916a620c800b0c5600443188217039a025433c80ad0d2a3562216c7ed03361c8439286d103960be417a82ef05a60dec1c0865110ee26ac4d389bb120e123c614822913460c7c12d85a9136e025466686e3139210b433c8d691b020acc6cf45a9812e129418983f707ea0e7c1e389bd27f217dc2fa8557138626044e585a9176d30a617c887713761fb4483848f05ea269c17789ab0ca2066c392809706f60e041ba8ce7136e129418983f707ea112c1e3921304563b042fb89c5134646dc4c087a504ba0c7c61489a499cf022c17c890705ea269c17789ab037e066c39286d100160044169837b07020dd420c80ad045610b43718767088e26f418689c50aae16c44d787a504c64b5a216c671083218ac318868d085a272243bcce70ca21fb40cd87250da2002c31580110c620bd417782d306f60e041ba8053121e243448c8d63011645b448a80ad091208ac33892f50dc62494346842d864616dc255876507ee23ac1c8887708594bd648681bf0c6a18ac379891b0ece111c2ab85b1061a248448887a504c24b5e1a192d6a2db2464487809706f60e041ba84a506260fdc1fa844b078e484c1158ec10bee248448491b7120a1e94130831f121630a60628c289ac724340e58229121207347c2827d06162442673c6510fda1fc2667ca3f144a09f452a48e383ea333a3f8c19b0e421c9417c82f505de0b4c1bd838106ea238c37187f1199b269c61bc11b13791fc693f87f119c6046c51d47f1a4fe025c0e58a0d121a286ca5f8a1d091e097c6768557056a04640af89650fe206743e18c3691c7025c31a800b0c56072c00886310de6333427788e3094a12ac209868d045602b40ce8d0324fe45b4a5f8a1719c2358c673516d99c64bd2681c9a7022e2572666c1cb199a26ac4d38b8519c6192466d4ce399c60acc1478cd699c7072c1478cc4999b025c27b81cb24fe340c1fa8ccd0c2633b466f8cc519c614f414785091441340e93f80970c6a18c41e3875324720c4c2fb85f50a6e1d34186916d195228bc095898a8ca31fb40cd872105f20bd417783c30ca228c44d98ba928e62e146668cc983ea3322328c65100b201544834651878651cc6668d0d0ca2340a666d4bf051e195466654bf941a269c5c282b303ea335aa39c3c3039633b43288cde970b072c5c2544383ea33741e78cdea60f3334a708ccaa4ff4c1c664516da20e33fc66381f5198133fe1818cfe9fb70c2c4d74ba980a6016448947ed83361c9400a800b00220be417a82ef05f60dec1ba8ba924fe0f0c7ed87ed128624ec49b892d102a09f4a2148538bea1d3240ad4b921c24c1a3f6c72503362ea404b8635002a0be417a82ef05f60dec1c0837522da08ac11480a126d20294a39830d0fda1b8c7f785a109a51fb6338927f1fb60f0c04b8635002a18ac31886f30d1a12bc1f98313016a1fb491c8151102a045c5099185027920561e1896b24a204f23f6c635002a13542fb87ed10a6045c4b48977102a256aa39c62b0c621d9c978868ca2db0dec1ba830b22d943ce18690f3141a269c5098059198e4c1c88381f5056634a2983c1cb260d43cea3989ab136626bc13e8d01a1c2340468183cf1a0d438687983d507ae4382a5cccc91f620f547db5473839651cc4ea8a2f1492073402c8cc9296f335c1598cc4a8e7072ca39907100b209f44eb81cd1f0951ce0e58cc7039a274c13e930799b607d4683516d8e4a066c5d4927f012e0be417a82ef06f606648b6896b12ca25744b3896912c2016413e81cd199145b60df872503362ea493f82f905ea0bbc169916d022e046450689a71436284450989cf143a09641a1855b09161b8c51587a10b76216293fc097095a0fd47f283129fb7002c31593069f1705c472d4e71934a07344e64ba983361c8439280970c6a004431882f905ea0bbc17d837b07020dd45d484a917e60c4c087810d014639c476083c707ea3e2c2f885fd019a105c185875723ce045c7ed5225876e3d72838c9ab00b228c27edca0d134e284c4f8805920e13e2e0cd8ba909520dd41c0810d039600445804ec1812e0c4c0e58011173d39c604b83130c6a00443188937125a24c40e68e710bea17ac20b895106161d5c7854e71929224ec00a83c702a2253c1fa8943076e3f6c73882b51f612ea60cd87210e4a025c00a800b0c560be417a82ef05f60dec5d483af07863d7c7c5942d02a249fc49d89371286251c4a5894f12920e4c1db92251d820ac4870542d8bee14f293fc3c30c56002c1d7801502a249fc09e9333a66e284a09ec1cb1da251a402c813ca4ff025c8c29337266649440ce80a124fe4edca169469935604c44e0542d80b20734a3453b793be0edc4f24f8b878618ac00583af012e00540a685431f16067405090ff22b62d9c8c2927f266f046c532527fa66e0edc4dd927f13bd4cde4e089e524ff01640e68ca496cf150c8ad8ed116cd456e99b8a3d0256265a87fc015029a0f0c315800b075e24ec4a189471296253c4a4892b07260edc09b8ec09f173e2c1e18015029a150c315800b075e456c5b38ed115da4cdc93f90fea66f04b409889889da33b0476883d7195d2d9e2a181cb16ce26cc5348e871ce207cc657515b8786150c8ad9184a66749fc1db8119150949fe08c8a92a4a325ac4ba83b712dd)) (q (ReplayFast.packedGroup 6 0xe041ba84ad1db709144868a1b039600444f880dd03ae030464b4ec1801601ac2568070986f0bec17782f9027a32940e5838106ea091461b91069ce701645d489f7095e1a8c5364d9f929201645314d09926a014c4854cb7a0c207fc7c84ca5927641c402984ad121d30de91b81d700b2014c4fb84ad1215209e5208c69121d0aee66d8ceb052233120fcccd3196e342209ec1f903361c9c09e82f505f2269c0cd800b05de0bec2b1856d00e20aea0fcc13d05ea0be44d382fb0336002c1778723186e07e42518826986f1c8c17a82f9134e0bbc4d5819b012e002c17d837b06ea32946cf8071095a0c4c61b878f0bde17f43be830d1ea130de3918097194a0bec00582f91b3e01c4256831313760bd44d3892d05de26ac0cd8635002218c438885350a7217dc2f583ed1302105c4e1812b1ce60fec4db839f186d39ce76d8e7305223ac26cfc13d05ea0be44d38d2b8336335265bc2911a55329617c813d05ea269c0cd800b05f6209e0358cd487ef241c005806b137624b44d58015002205344c080db025602fc64842bb925a00540a89469194a32ac1488cb6827b0be417d892d037e0bd44d382ef1356066c169837b07020dd41fb8d63027a1bd46cf84ad0956241c4e282630f4a209c3819469061626bc13e8343062e0aea413c9c5120e26ec0e5801113961a7c12289a501ba03044138dd49b3f24b46b189ab001618ac1e189b300aa241c25483af21c209f47ed413d827a066c39346059d5e142475943f7827a066c39382fb05de0be40cd82f5134e04f40fc80970626012449681cb00220e041ba82bd0a6a17dc1fa89b300aa241c580810c857b26ec04b83130c6a00540088631078e1c444e083f50f1e17bc4d984171386135491241f9812e0c4c31a8b45057a07e209ec04905f20bec4968015001618ac17785630ada15a40a8946913660f141d8813d07a20f5476241f9925a26ac04b801506262d142fd85f3139605348ad89c10dfa3af473f82911dfd066e04b801505f20bbc17d87250e4207e41fb8605135624b40cd8d63062617ec2f9814d22b627046c0c6fd1d51358e251849f170b241c43bc0551365066e17c82fb0c0a0fdc0fc819b0e421c9404b82ef170a0c4c2518876970b24b44d580150bf617cc0a6915b13821bf465c48778c0a0be417a89a705f624b40fc819b0c5618c41bd838109421274303822b0d1a1b8c61b4607936e2714483800b0c56004431880ad13461a4404a8677191518161fb81f903361c8439282f905ea0bbc17d83810c0e2e14251849f094218145d48877175249fc5188a410cca339e1478cd098530ad41588cec970b025c00a83130bf617cc0a68b85127624ac4a7813715d92e1604b83130be617ec8ad8aed11de014c838890f07ea11e408648ef839623bc6594aed83961fc45c288ef994a07d465347f1839610b43288e690ecb07fc746465183e61d92303c097002a072c50689370c0e0c4c2fd85f3029a2bb451086fd1d2639fc78a8cb88c0f128c24f84a11752284c3038a2687ef07e40cd87210e4a0be417782fb06ea0fdc32880970c6a00540e58313168a17b42fd85f312b2291c0a684d522b62a9c3f883f51d0e29cc02c927f056632e23f8c5fb1342072c1c0837508f209140868a0b124e075c05e8053192d19461ba82ef05f21c840cd81f907ee184c251849f094218145d4879d14e62ad452386078cca2e12302c1f9093a128c24382fb0ca2251a1fbd3ff139507e63908725012e18d431582f905ea0dd41fb85d3062607e44dd85e30bba175c4e589c113861e6439f86f3097e14f43a984f683f31c9404b83f70ba60c4c30386050bfe1c8436886350c560bd417782d306ea07e45068a1b0bc617742eb8a2d144228943cc94130e7e1cc450886f314560d0c18e84bf0ec214f447783c3256612b412f890c83f30dd416982fb05de0bd417c86d10e42066c1fb81f90e4a025c2e9831306f630a467385e30fe1339e93f8a3704fa0c2c52747f183360bbc17c872107ee1c9404b85d306260dd416982fb05ea1b440fc8c2919ce12b43f84ce787ee175c2ee82ef05f21c8439280970ba60c4c1ba82d305f60bd4368819b03f230a41e188770c6a18ac51f8a47147a1e6429e873f19c712fc3794c2983960164029842d0fda178c2eb8c29095a41c45398a6b04fa504c5244c29921e249c48f827d282624423f6ca63095a24623b2c1f705663fea216cf8503e607fc81541f98c0e18142ff85d3002a002c0e58011127624dc49689490bc6175c4ac89510f32504c39f873126fa255c13e8343062e49fc3b08f8511de07e495943f783361c8439282f905ea0bbc17d837b07021fb4216893b126e24b447f8949091e19444a38765126208ac114844b088a0fdc43b8bb780ae250a3b2c2fb085a1fb44a488ff091e19444a382f9125a0bd449b82ef1276066c39087250c6a18ac0e581cd0eca1bcc90583c31286015ca5b94b88ecb0bec21682f5126e085c3f6800b00220dec371894b29a61d9243bcce324fd1d9604b88768ca30bec47f82f9125a0bd449b82ef1276066c368809700160044169837b07020dd420c86510dc6252c3b280ad10ef06742be4765802a002c0e580110456111c338876712a60c349be827d06860c5c93f8ad103fe3e12328c8ff04be0704169837b0702255c3d083230b6e16a4498822b0452) (q (ReplayFast.packedGroup 6 0x4d9e19d833706fa1a7c3608b96a66f069c40691f510161e8c0de819309ee4cdc41685590aba2e2c57e839f02da2e340328093159d4cde245848917160e7c5c6472b8dc61caa57dc12906760cc419b8b89068e069c40691f50f8e202c30e84870c320cf459381bd062a16e40c98093159e12bc25684a3172e2e2c5c787a517ee20b45c985590ab62e6457e86e315f614cc27c4cdf82e205e45ab8b95187f17c40db4807862a20348fa81930116203c43387c710160cec19b811f09ae2bfc1bd837d100e05b40328b8b0aa64cdc30687a5172e12bc61f85cb0d06337c22c533786760cdc1be8491092e4bfe5c688b9972e1a0c97148078c3a15c42b78565021e2e645c58b9300c61e8c5b68bf705ca2e3c427941504a62e020b2cb89068e05c40dd837b062a0df40d381a9025202d40b48165277e4a3430e85490ade2e645c98b8b0f4604dc5c388b9159e018c0858b6d01160b9433381931006201c40487c106e22fdc38d8253171e1bd437b8b8128222e7245cc7a317120d1c0b881bb062a02f424c8b8110aa47d40c980e510b20b9445c8b6ca5eb124442a91f50326022c04992d782162b3a61fcaff023e2e34406880b23ea064c045810f00ca2c7c5c584910726154c61f882c95ff2bfc57e811917212bfe08f811715fd49ae05e825501dd498e09582d902bd42c62aa90b0a44b06ec24780bf2449498625a85d5186148be0b6831305da17cc0aa52258bca1f5a905c62524c147060b885e110010bee17d857102d522aea2388671155427e0a18bf38bfa06d25bcc4a506252d4e2e29233073e1294189852929a92d3e2548bf295f715c417d872a95ef1bf43c44ae995d22d3c57d813715ed2d3e095812d16f12ba65a98ae902622d3a838c4930d6911ae2ee846aa0db06fc2ae87c49f3b1c0c9614f158e064c62731c49b296536267ce909f043e35c266fc55300920e44a5483d8986f15941894bb7893a48ba56ac12d02bd1c9e20c867907261a4c1d68d888ca31b3429584d4870f08e470341cf804e087c21186ad039d084e9b3863d04260e1c5ed4207a3d248e456a419b964a14c423a8473099e525460e413d85de18d40cd8207027a18442fc85f30e221c9a09ec207012e0be417782fb027a24ec5cf90710ca12e7e2b68b01893e0c4a328c2f505de04f450682fb0336002c17c807119a904f6103813d0336025c17c82f505f6194418984a3093e1284760872319aa289c580866514252c060e58ce52382075c4f8472397522edc47f4651827a066c31a8015001618ac17c82ef05f61c8c2b1856d0ad2054403883b109a22bb43be81590ca11df60e58c2924fd081e09e8097002a072c17782fb186e2c04103877d24fe2e7c18987230ac630a40a888ee973f2c0409e877d24fe081c61b819b03960bd417782fb0c2240ac78a88ef07860ac415d8cdf126e461409585f7130d1df61038c37027a066c04b800b05f20bd417782fb070201ac038856d24d60c4c360902b03960dec1c08375173e0914085877d126e286c51389f10d46075c748812b0262261c2fb8a208efb072c122906d1cc61df48b6c1d7220d1df604b862b0c62281473889fd0d3e08ac0528a0b0d1a1e3c3be4e638396398c31a8015002218c40eb8f85140a1a7c505878f0bea17bc20b8a0309aa3c2a836cc451f223eec1588e7a988b31140fa919f0522444a622cc4520d9081e61b819b03960bd4177838106ea283451b82071f4a290412289f30d4641b47c88c45852240ba103c2fb05de24ec51b82f5160230dc09e800b03960be4169837b07020dd4622806b1f4a290412289f3040e07d43518fa6973f0e041ba81cb048a18d40088b9f01be17f43884fa587021b02622c2ef05ea2834580819b0c92349a45ecfa525fe32e2412c26104b227a2103ca0d148227cc13088db117a209410381cd13a608a408b8c44a25f27f454586a1152141863188011082e2a246678e0ca05700540a685f702a13e960e58c29057234327c2ca3703ae27f2695d23712752c0661b813d0336025c17d80491a560c4c5808f8511fe015c78a89429f0b30dc04b8d2b06262c04024813d03362ea478ac72707ea3bfe29a83c69a573bfc09e819b0c6a0054005862b05de0bec39185630ada15a41d884d10ca2016499b4651839610b449d894b0ca24162580c381186e012408681cb00220be417782fb06f60dd4695893b160217f478a4d2b870230dc024810d1a562e7c09e8261021e3bfc0cd80970c6a00540e580110c620be4177837b06ea06fc7c285fd0be20334185841709aa1d5c3be8f511f4a3f6c5448a9f14062abc35188c69fb73c840f98f0a9f4b045c8974f85839600441c0837516013d4618b832314b534ae1c08c370092043409e819b05f634ac7a880590d8229b27a8c3810d82254a78ac635002a072c00886310bee17c4066830b082e13544a892370eae3c8277fc049186e04f40cd809705ea0bec1c089371f4a01644868a13021a15b469583129db7498c0d54b9f839600441c08375173d34ae2b6872710320fd261bcc3705f60be4760861d027a066c04b800b0c56004431882f51a56286c77f83c314263b6c25784a9144e104c1d78a170cca344c68b8d1d072646141fd8a1d26e6289276dc2fb05ea0be47608d2b05de283409e81cb07020dd476d4eff85f60bd417c8ec11a560bbc506813d0396) (ReplayFast.packedGroup 6 0x239c57b40e7893218442e9860f037a02fc0b28b8f10162d142f98b9d17261e7c2a6882c8177184404fc04900aa05b457e408d867a0cec19b8b2706622e241bd831515f6027c56784c306260fbc28281930116024c5c6808d009205b457f839f1b761dd422c408d862a0cdc19d833117120cf459381bd15f6027c56784c306260fbc2828193011a024c5c680bb0ba60df40738b9d0bfa2d5c1a381a902df185440840e7862a0cdc19d833117120cf459381bd15f6027c56784c306260fbc2828193011a024c5c680bb0ba61e7c07385f10bda4fe45ab8b8f172605bc3c6848f10162e64416854b0aa22e44283cafd0dc651aa073c315066e0cec1988b89067a2c9c0de8afb013e2b3c261831307de14140c9808d01262e3405d808b0ba62e5439c80e70b12162c1fc92970f5a1dd43b78b9109c23dfa073c33b066e0df444c87db0c1102ee012808b0626174c073850716ae17c42fe85fb0bee2e545ce8b8f17260d2439c80bb0cf62264448884b11f60c1c57b92b08a0f0c4c2e98347017e2e3c3118b450bda2e4c5ce8b950f3e1ce433d8899112622443e3882d11f6069c28387888cf716242c584b507f21eb45c8450597122c9c18983ef0ba61ffc478880b1126141433d8b57068e02fc0d38b8f0c462d142f68b93173a2e5439c87890a1a162233dc5d30be217f42fd8b95173a2e3c1a492d68a0b1ffc449880b11e220245c48b2707de174c0de9337172648cc5ab85f10bfa17ec5ca8b9d171e1e7c1a487390f12123c2c485050c19130e19b833b067a130c59346158f8618267319372813f0cf419d8337164e130c19b833b0c120cf4593809f15fd0fbe0b8817916ae17c45ca409f86760cdc1be809f021e019c5b6804925362bec189860915fa0cc419e837b06e60fbc33d84ff073e0f8c5c6872f17321e8c2ae88030c2a1fd42448493171e2e5c06593ea8feb2db417180b50ba62c9c0de882d0c1a202c3fa933702be2e4c0948131025a2e1c9cc8b56900712cc2e9833d06760cdc59381bd06622e241be87790d861cc42ca8b97172a124c0bc91ee8cf72bec18984ef07da11e4a1c43ef85c62bec18985d306760cdc1be84f7246a0e7c36887750dc62e343618b99172e1e8c331855d092641b4628409f95f60c4c19b833b0c122bf4045809f0092019c0798b6d05c60cec19b8315067a2c9c08c8b9106622e241b98cdf03261ffc40188f11016224c3f783ef16ae17dc0d88b93025215440af43ef8ba60cec198833717120d1c0d381a9025a2e4c2f992ff171d027e57d83370676182419e833106f60c541be810d16a6020c05a8313139e2c9c4e880190f76027c1f7867b171a17dc2f58529266e2c8427b880d23ea230a5a9cafb0626020c19b833b067a2c9c00480b116a62bfa33dc67b07dd4cde2e98b890bee17ac5ab8b2124670d1c0d44b5396a619ec919460986f615bc3044afb867a0cec19b8b2706622e241bd83150c2e172c2e385c1171a2e540bc88c3100a1f0c57d50f18f362e7257dcaff02da307c024806516da2b3c049849504be03c2461c19301262bfc567860980ca05b2261c5670ade2bfa04ec33b066e03943c68b8f06622e241a3833d164e05c43d181bd139e274418a837d0b4e18242da85b90b5e2e445c68b950bda101491c8313172615ac2b38afd171604b417381a7101e202c3f7884f15aa012402a8acf021e043404f809d01a200645c084c304ae166c5cb876f25c5039619d8331066e2e241a3833d164e05c41b986130c3a03942dc85af171a2e5491584a9094e12745c58acf172e2e3c33080bf0352204434b944f0d3e2e740adc73f0f350396243833b06620cdc5c4833d164e05c43d181bd06f61d6440380e5101620b42ac854f0aba2e2c5c98afd094a4a3457d8b8c81cb121c30c8b89068e05c43d181bd035203948fa88550ab2153c5c58b930c4612b45c780bf159d03965c4834702e206a40d3803f090e201c26b87a3062a064c03b802502ca1ee457e88c321e215740ad906d01ca234c56784af095a2e5c5c586610db61c72403c7a3037a2e442aa860d0f8e059457f478d8f1a201a97fc33b06620cdc5c48347067a2c9c0b8923925e62e542fa8b9d25af1ce43c584630b151e3619b833b25fe2e4c19e8b270b6a1e342af8b90900f0cdc19d92ff17260cc45c48347067a2c9c0b887a3037a0dec96b8b9115fe155494681650252201c9128acea5af0cdc19d92ff17260cc45c48347067a2c9c0b887a306f60c542e392390abe4bcc5ca85f5173a4b5c2ae8afd251a04a42969336a5af0cec198833717121ce41a3833d164e05c40de831506fa4b5c899878b171a1a7c9b9cb9726cf1a0c36152ff86760cc419b8b89068e0cf459381710f4606f41bd837d0a9e4d9c4059373105a123424492fea6e70df41bd833706760cf45938331171205c41a39367101e223c2a783730b6a16bc5c88b950f1a18442b5856715fa2e2c09683b70a361bd437b8b9d0e7e1e623c6c33b066e0cf459385af172a169c3c68312a6cf153c3d181bd0352069c05a80bf025204b45678afd021a018c024806516da2e2c333848b076e0f6c434889b0b6a4cd45c852d7837a23d447d91f510261f140c981a9091e022c05a92d68f1b0cec198833717120d1c19e8b2702e217ac2f78b93173a1bdc9b3878d11f6204c0d38129026e04b45c38dcf15f9)))) (q (q (ReplayFast.packedGroup 6 0x39619d8331066e2e2419e8b2701ce2e54046809d093a2e3c2eb84a9159e16bc3d2861d090e18640de837b062a0dcc371872b1e2a13e437a8701173a130429983490d3e4fc48a9924302ba2bf204ec33b06620cdc5c4833d164e039c5ca81790b5e0234243831506e62e3404e85d50bae176c5c98b8f16ae128c24f8acf1716024c1318193274e201405a87c3242e03c402a8afc813b0cec19b8b8d06622e2419e8b2701ce2e540bc85af0f4a023424381bd062a02745cc80e516ae052c56780930782064c9138b9282970dcc19b833b06622e2419e8b27011a184c3d280e7172a052c5ce8179037a12b42518b8b171e156489987310f350f063d281bd0126064c9d391f5016a215458e855d15f9052e19d8331066e2e2419e8b2701ce2e540bc85af011a187430c837b06921ce42ec814b17321b8c39586f50f1223d444a815b8b1212cc27c414b8bb20cec198833717121ce41a4833d164e16bc3d2808d090e06f41bd80e516ae052c47d87c520da153c57e84c31725052e3c4878b0dee1be434f86a117262e1c5c78b8101ae052a073c08d0c3a186419e833b066e2c9c1988b89013a2e6407387310ede1dac39f8b9d06920f045c685b902b62e4c25f84f88783121c25484a5093a2b3c5c58b8f04c619842f1936a81cf0cec19b809d1732023430984870c320dcc07384a9094a12745678b8b171e098c2ac866107821de433884310d72166c45884b3097e22345c983b70bba144c37a86f70f322e721e0c08d0c2618642d0833b066e039c4e789d108121b7a073c33b066e027404686130c320cf45938b8d0b72039c1e084bf0b3d0f063ba833b066e2e64046861306e62e4c878815b8a9e1e9404684870c320cf419d8337164e06f41988b8906921bdc2ef86092486198434f8b8b093e2e3a073c33d06760cdc5938b8d0b7202745cc87a50d56023430984870c3206f41988b8906fa0dcc3bc80e70f322e741a4815b0d2219ac2cd84bf1726153c37b85df01ca490c5ab869f0d422e3c5c080d70491056e31e8bb081cf1aac30e86130c32039c92d86270c7a13d425f8c7a81cf184c30c862d0cd61e6c2cd84bf0e150276046861d06f605ba046c33706760cf4593837b011a16d45c8809d173202ee2b4816e813b0cec198833701762e7419e8b27011a16bc5ca85b5172248e42dc8b8d0c1617fc2d3831506fa0dcc04e8b570be20c4c2b3856b15fa22e45c58b930dee2e241a4866118da098c12b8acf1702033412440bb86760cdc19e8b27011a16bc5ca83730bde056a046c33b066e0dcc05d83ef173a039c19d83370a0a2e442a483ef173a02345c5836f172e125c05d83c1067a2c9c0de83730b1620b4449861517261e6c19e833b066e2c9c1988b890e621cfc5ca81792655185619e833b066e1854593458b86760cdc1f78b9d01760dcc3cd879d0e7e2e542ea85db17262d5c29381b48a0b0cec19b83ef173a02ec1b9815b0a090fbe19d833706de2e5c05d808d17160fbc189867b0ad22e64330858a8cf702ec1f783130a920cec19b808d17160dbc5cb849707820cf459383310e2e2e6433086810d66177c33d46b38ce206f41be83730f8a201c46788bb159e1acc42d869f17022d5412447178ae22bfa1f7c3c106760cdc0468b8b067a2c9c1988b89062a0df42e585c70b822e345c88b950aa60fba340c33b066e02345c5855901760f0419e8b2706622e2418a837d0d020c4c2e585c1171a0fbc5ca468186760cdc2c5833117120d240468b8b0ab20dbc5cb849707820cf459381bd0c2e182433dcb930c2b159457f46098bbe1bdc3e288fb11a61e2438b87310da21de22c5c33b066e02345c5836f172e125c05d85c725e60c4c5c9856b0bbe1bdc6178afc8a0b0cec19b808d17160dbc5cb849701760cf45938331062a0df49798b930ad652b457e44c3828a4a321f7c491037a05e439c91330bb24bd45c7860d016a20243e3923303262d5c04980cf159d0f0619b833b0f4a2e5c1b7c37d0d8106a634086c281cf0c4c3b8879a81770cec19b808d17160cf4593833117120c541be860f0c220fbc05d8b8d0352039c3d2879f172e2e745a285ef171e2e541fd8c432592103a0d4c61106760cdc1bd85530ab22e445cc816f8dc61cba073c49107de174c0de92f50c1a02d43e3923316ae17c42fe85fb172a2e745c78739274102ee19b833b06622e2419e8b2707de174c0468b8b037a0c541be80bb159e039c5ab834702de23f40d4836f0c1a125c9b9436f866e0cec1988b89067a2c9c1f786110c1e2e2c3cf8b9d168a17d45c78b93076e0f0462041a98c22174c19d8331066e2e241bd85530ab215345c88b9917261cac2f585f50dea2e545ce87390f1105be18a837d10121f1c0c99233011602d408540e787de06f42f885fd0bf617dc5ca8b9d171e2e4c39c879f06922fdc425830881770cdc19d833117120cf459383ef0ba602345c581bd06f6126405d80e715fa156c0b78b570be217f42fd85f7172a2e745c78b930e721e7c1a483b710ae1f1443388fb07b619143c4416f8c22174c307834702de02fc5c78b450be62e745c9879f025a4e0a0b7c1a91022202c3e1882d06de03ba073c33d06760cdc5938331171202345c5837b017612642e981bd06fa130c5ab816501ce05ba261c6110ba617c42fe85f7279e2e545ce8b93170e1ce43cf83490a9a) (q (ReplayFast.packedGroup 6 0x73466a8d5703ee3532370cd5b051e360a36ec37d0702515a187c30f0dba19fe33f93748dbb1b0c1be877a861f1b8464d40af83ca0c3c36e80af16662f745f08bdf15920fec6b94b33815e2ccc5bf8b7d159209f46b64b33815e2ccc5f18ba504fa07347cc4b3395922ccc0eb8d611a9a2ddc13e81cd17412cce599811f175d2dde6b28d4d07f607345d346dd815e2ddc5e18bd717662eb45e58ac903ae0fec6b241a983523e9439486dd193718e433f86bc98e31e7c1a493b325b522962488c71114a16c4a8d41a98dc206a41c087288dcb0bd4372829c99270d543c44c7b8826165c5cf4c51a7f217ac01a844322f1310e309861d0a7d1d0e3a1920a985f129c1894c0f852e4adc0fa94df1189302e336840e97ef1954883863897e710bc18947f58cda4e1c86591e9093e1fd25ceccf30722331c88381cb19f208441f881f5079e26ca5ccc6c70c763c6a5cac5ed0be2037a09cc6c70cd204e25abd3bd0a761b3444893d3022246fc9ce92cb16ad2e4e654803f19312e462368752883f14a427583128803107c9bc8400823b0c0c0408587080621c443a87f9106a04cc0c38283023a522a5c7c085071a00645c686310946104a5c6c0ab181602b25c5c6c90e8a338a5c4d3e310952d96007800901522d940584b8787be0c4a5c0c49f095a036a5b6c46f08252d5ea1e8c04830b06f40dd818496ab10e420a4b538b8a0c4a58fc097078a2dd49e083128f1b128c3c641818302322257ec5eb0b412bee1e78af78d72341c09a8cb2959f327c6488c9b026a324a4e8c0af1a161a52473c3f3021a03d625486908107020c07a48cf871a495a012c02d004a007c64248c3a5ce437a45cc5850b0e42a2458ce230c86387a44cd091112b190c8464207878e1d4c1034893800e0eb420383c29123002443dc52f10e713542dec4d1078e2dd42f685bd287a0c4a435c28f2216137c8754851862e09f44288847060d21a682c81f31819219e12c831f06e1216e80f87a709060fbc29180851ca909261b3824890970cac72048438e7e48a2404c5ed093a0c4a403c5f322f120160428ac090073dd4868473d8ad21cf23ffc02b10851fd633684f1073e165c20a47d386e60df412147ad805a4fba3c6c0d1299d1de617482cb06e60a7238bc275020d1c0609e82c10e1d1ae635c83cf26611ae665f8f608d6701c403584ad07d91a061be8381053919ee29d82c702a21866a35870e8c2b0f5c0ff925e8c17182c76e853122b1182e29785331d9d182692084d28c03189ca1284d48bb30f1c5ba8b448b9f166426945c386d22fca2d3cd0b0332170c3a8458b8bbe2bda2c4c1430371155613b82eb0621144e24c926a88d7122c23542058cc608145ac4507a546015c33294f88a0b179c06286a923e1130e46d80c506a23b6a249c48d23d911761a685e50355113630e8563078a120a214c37306fa0922204c3e307850fbe2f6848087bb118c03f929087b718fc36492fc87830d9c3cc436d851e173a0b4c4eb032605a41df83c107664bf4003862d06d90f663468b370d210f06275816903260efc312862709a6003c1b6c4152719064e1d683ab0012189c2694169899a133c31392ec82cb103c2088625000e0eca0aec3b310e60eaa0adc5610625052ea27928b1cc504fe3ea87c30fde226c1b6815e81d71e7c35084932485039e0de85bb26da2272072c2772811027e19e9282813b19842269458811b0cec19b8331067a0dec18a837317122c9c0de808d090e187404e8b910b6a027c0728acf095e12b425184a9172e2e2c5c78b8d0f4a0e4c57f816902da03ac024806311362db4434866507b9039604e808d066e0cec19e833101c20dcc18a837b17122c9c04f8b910b6a187424381bd15fe05a40b6804901ce2e5c25584a1094e2e2c58f8b8f171a02bc1c980eb0126303c072860c81cf2bfc1bd861d02da01240b4812906e60c545c4809f172216d424381bd0f4a039c0498b8d094a12745c58b8f01d620b444d880b111a21a40b28b57028a2e4c1db83d909be1452075c5dd0bca2e4c0a28b5681cf098c3d28b910b6a184c2438619037a274407280f10c1a1f4c8fa819302e205e466f8b57172a051409f8b93247617742378b8e813f2e442da861d0c02154c2aa85570a962e2c5cc8afd1726129424f84ab1e2a2e345c78b97173a0d2434f809f118605c42618b56813f1ffc47892c723ed0276046833b066e02745cb84ab1716027c2ac855b0a0e2e6204fc33d06760cdc593808d013a2e5c2538b8d0b7212bc567809309422e3c05784ab171618742438619037a0cc45c4837b062a0dcc04f80e510f6039c435839107b247e421483b7172a11745c9860d097e2fc40198f5e81cf0dcc18a833706760cc45c4833d164e0234243809d172e12bc56784a7171a024c2dc837b0c3a12ac5c5809f01ca12845c78619037a2ec427b86e317321e8c3068bf70bae2e4c25f8b9481cb20243ed819301d602d466f409d811a1874243833d06760cdc59381bd06f61e940738b950b5e027425484a5093a2b3c5c58b8f0bae03945c9854d076e215c433809f07b20f6c1c8866117621b8c5cc40e586760cdc0738b95011a027424e8b8f0bae12945c584a9159e0cc45c4833d164e05e42d787a50c3a184c2438619037a0dcc0728b990ab219843e2882d1176224ca27869f173a1e6c398876b02b5) (ReplayFast.packedGroup 6 0x15a428280710e4a07a442c89330d861a1447e493390b207a413988fd91fa24e40e6811b126524e608d892e90b307a41c4838b17064c1c42c892e91fb0e241c589e301d226fa392c72511fa01ca433c729109a1414039857107ee24e42b68a150e4a158c1c4838b001a01c44d48059260e219c47ec8fd03ce09b41af88c691fb158c00b91fd059d219e49c89a900b2288c00b83890716054450781e90262510c6594729909a0fdc0398017001a15b42b885690ac6185c1c783890e524cf417c82ef0d0601c40f4815110ce28545118a1f1272286450789a9072604c44348cac90cf003403883890716335443390e110b224f413e894090cf0e3c1c48a67166626d242cc3890716438402c89b104fa26b2426c3f700e600342b885690c2e18a4009862f0e3e4cf442686850d064ab44e8931325e121361c78389061e20864b9894d022e287a408c28f052e3aea2cdc86919a9141613b86c0896b1e7c921407380e60fde19b86e487eb1a0c227430d91ea20343c389a11416512449342bd945a286c4c380af13e106a673881cd130627bc4ef80af86a21412039c1a9039604f40ae8447001618ac03980af057a158c2b485710ada24dc498892d078a0ec44a1807101d10af609e8097002a1cb40b78313168a1c0c38285fd078e1af40aa8683277e379487f40af839604f40ae80970c6a005400580110c62055c057872d02de0c4c5a287030e0a13443c785ef0bfa1e4c81583c70d8247948ad837d04da09e418680df00d6418415e8fdb195102be0e5813d02ba111c2b48ccd02ae002c2b680710c5615a41d88563078a072c0578a6513c22874074c1cd170502be0ab800b0ada01c42b48563002a04f40e580af0e5247f40748059266503a60e582cf24fe23bc08d8c29141902be0ab800b0ada01c431585690762005431a856309a2072c382871f02a22ccc1fb905911de2834158927e80e706a40e5813d02ba18d400a800b0c5601cc0748157015e0fd42b4856d0e3e13441e283b100e233341fb8cd5143a284c60694431a26137c68f43f7801618ac1d881cb00b221a453243f58c6a01cc057871102ae072c09e815d088e025c00a80110c621cbc0b7831309a21b04a2e814f0bf617c435e8d0b082e04e415b91e6815f055c03981cb027a057404b800b0c56004431885630e0e1cbc0b783130402174c2f985350bee17ac7f786bd1c5a04e434187750766379435980af0d810ade08b811914390a560ab8b8507ed02be315800b0d060ecc0df8447039600441bb824f04da09e4989830d01be4ab483080af1e1a3d747858f210f3e0adc4d38859137a26dc4d982df05290ade0e58ba90dba3e142328ace81d306a40398097056e15c4a3593bf062614e407442b7835201cc0e5813d02ba111c0058937126224b40e686c104da09e403582b70e0e03a43978cd50ada1c8a15bc00b00d624b409e80970c6a072ca0287111a561c7c66283130e4614d41fa4201827a025c31a902b280a1c7c189415d84ee083a074c63500e61c4437a813d012e1c7c37183130ba6166c09482c5118e09e413680e9121a288450e8a2d126e27c42a593cf06a6261ca248505101e286c44785ed0a2e12d451240e9918e09b413b8279049e04a404b83130ba6111c00880e913de272c505892712b20c7c0e682dd03824f3c06c89a106a2512405e880b182e213a074c79f118e09dc13c824f0252025c18985d3088e03a473889cd140226944ff890b126a0c7c2a582dd03824f3c0b6898500920d541b89273109a208428d8655040103a63cf88c704f20df41278129012e0c4c2e9844700220d4c0ae93cf02da012462f80d901d20b7415b86a7063e07345d292b3104223f410091f704723722353c9832892242215bc2dd0f3e202c40992db11f6219c3c482b713a903a613b827906fa093c4d186a7120e260440880bd0f8603bc0748495011602444db940b12b9231e361877506211a9e13c8277120e51244c0415d802a18d426880970626002c31581cb002218c40a785fb0be21b0435e83c71292105c09c895104ee1a0c0ae86b30d523c2c791867f1259166e0e5945d0d8101ce223813d0c6a00540e591df16e64f5439687290f564fb430891fd059e01cc9f4859b129e24dc49d8959126224d437e831f04a21a9c4638c4d051e31ba2cdc1cb059e166c51d8a93153a04c46c0459b878a166c08d8a208b37072c167859b02622eb22cdc1cb059e166c5d6c11b1419166e08d8a2d0dfa4882039c1cb059e025c31a862b002218c435e86830ece104c2cd807314d629845328a3114c6250c53483fb096a04c476a4073802218c435e868308260f14005862b076201cc4a5894f12a2251c4a483fb07260edc893407383960b3c1e284470eea1d9c360837704f209dc03990f297072c6c98383d707a23f525a3c25904a62e0a58dcccb1f9207dc7c34ae796362d1c08d8ae69637047c58d4ba798fa322464281f5079e31fc9c28c86974b1e7c1a9927297431e7c90e4b738dc6523a5b7c2f9041d21665b7834f06962dca14ac4910aa616c414a885896ff0f3c6564b7d9f2633ac0ff906296ef08e46d346dd8cfe32dc674467f83e607d4692430f9b3a352c85e41a983520c3c36586c106fa0e0436e872f0c2e19fc3c046dd861e1b163b386bc861f06a418786c50dba1b02599cc0d0ba207d40f490589593))) (q (ReplayFast.packedGroup 6 0x4572177c49107262a4c48d8995152e2a742a681c10bc2324c17788f9084a1a5c5d54abd839649bc89544b594be2994489898f14d229cc2d881c1092a17842a584b4942b0f1400a86c709a2025c0e58155142a1c44387878f0f221c7c1898abd15ce28c44c78a69026e3bb43248e90957b04f400a81550016072c0ae84a100de0bec55e4ae7827a002c31583b30022004c2588b2315ce08b40558339062209bc0378d151a362bec6904b238396012410882fb0e46358c4964ae7801618ac1d981cb277e01b410893070dba181a50ac00b0c56072c50a821115ce01b2575c9210cc2248a574c7a50f462ac250ac62b142a2b9e8ef8d470de12b6e0e58b8315b607fc0f9903495b7072c55f8d12942b002c037801502aa18ac1d98a15136626dc4de890715d224b41c980551959285600a815514290e16008863109060e141264abd801601bc00a815521fe2af414a4ac386ce0d643a74abfa8864c1a55ed15b141d278e4f18de694cf17c45964a4b8bea308251dc7550bde1d3a519c49d10122d1409c48bb80b20b8c33292a31a3e33046838d13117604d43f9815e94470da406f4a1f991206346604a158e46283c3be915b1275283e39188ee937f25e4928896b12c625bc351866522c5215605e8e468f4f067c280915b026e24ea3aec97f12c602bc4b7463b86ee0de217ac35b06f1004e3638767173218ec376801305ea2d42319c5bf0b3a184c22845438f4212442db885511ca1d7200bc1c10a9a18ca009c6c70c761d9c376866902ea1a3c25389dd071a0e3c00b85430bfa0da40098755182a0c4c38f87a68027005c0ba89dd071a0e3c2a183690bfa19a431d87670d1e513436386ed00262e6417a832b062209b413c80dd036d150e09c85bf2409005e363863b0ece1bb40ba86690d1e129c4ee838b071e285400b8b9905ea26fc2a18a0f0eaa1d3c2f783631871283e195835724f6155489d49bf894e19a43b386c702aa26fc507874e937f0d8c38289bf0f3928562b1862f02721c0c955462f8b7e17ac18945438d8e18ec3b386ed13ba18bc1c7838b0a86158c5ff8703027118be3178a14943315b41f64a1593ba0e3c1c68175142a16fc2ce4a1582ea19a431d87670d1e129c5cc8b23141f0cac4e8462f82ea19a431d87670d1e129c36386ed17320bd4308862f13f31c4439649e39b6e377c6d281351bc122b64568ac3157a031455f4615804618524eec1750cd218ec3b3868f094e1b1c3768639012e277409c862f06261c7c793462f8c2218ba4eec63b0d8e19a431c809702ea1d9c3478b9913ba1d3c19584a713a1277636386690c7605d43b3868f094e1bb42f783130e3e3fc436049d98b7e17b490d49d191d21b024dfc6690ece1b1c4df85ef17121d3a4dfc61102721e3c9b249b980b226d658d8d1303ea33722c8c5ed0b2211b418949b18522087c8ea802715d526b616182bf06210996018826491c3238498749a98cda16642074973886e18f45ed85670765257e14986e0929b002440383c4928b002400784150c4a0eca064c07d019125062978473127b2e7c1e2493985e64cd2499cf6f1d1924be016802b1f0d245e0e5838b011e0062480c26906be4dea3b4c7670ed2115247ed3f30765231e06d94d901b9219e31f94709077008495a482190423b2426f8ee4904313842728ec28e5307fc2e847259cfa0a4c73646c591ee223c28d4153836e054a342c88d0fd518ce24c88548c530edc05f8e2e88cf0edc24584668a0b0edc76843f583d6083a17cc49905df177c25a42bb85760bbc2d985b516950bbe15d8b490b762fb215dc5b10b6e16e45a642998922125456d4073819a5032006c2990662003417c827716de2cf4188400d909a0aec2b8856d00e6003403883f70ad20a64198838d07120fd43428013015a18a495688210a0a0bbc00680710d890bbe177927b03ce18ca362c1e90c6718cc497811912bd0aee14c82bb054118ce1c4838b170618cca218d128c67015c02c89008c53003400980ad00de0e241c592ad10421414319872907264c1c02b89168a0b2b9c50a42bb8d8a0aea1ebc1c10f890aee7d2872e85331c942828073001a0e2c1c483ed0c521c94039838d07120fd41c788591076141414c83f707160aec846886707ae4c1a433c3890716219c3238d0e90cf07fc14789a890b31b8c2e384f487eb172c1fa483b8e4a141414c807307160e241f6800d07ee1a1431987290d8209b413c81e700de2e0a342c2730d0a1b0a394c6330e52073450f839314311ca64f1839313b918ce4df839313710f5e1c4838b07aa0f5c7e1462f8f1e3e943964629909a01ba15dc3890716340214cc07307160e2439283ed07ee00345258a150e5228cc13e829928d64f4435989b503d210b46938cc905750a66039838b07121c941f683f7142a292c3948a3304fa0c5c3718a670a0a1b441c5838907da285451982d5071e18cc314862f071a26d40f4842d10b21b0c34186850ee629844ec8313039a174c7d78c4705323ed47d98c4909b220eca224859936a0034136827913f201bc0eb8cda8e5301cc1c583890e4a0fb41fb8a15001a0bbc9b2872f0e5226d4360827304da09e44ec81e700de07347d18f8303ee331a426c27925e11ca61778277118e0b0c5b7472580e615a42b8856d10ce1c94533811b12891c964338729109a01cc006856d0ae2) (q (ReplayFast.packedGroup 6 0x93c24780af149e4b6c4dd448f93ea4b6c4d241a98dea004452e8a91145a25fc4e58347062e0cf416e848f088e49ec50580df035203146e4448f952206ec0e58ab5219e202c0d580b5018a091c505424b861a088c914813d0c6a1c44008873104962a444bf833d0622155413483cd1416037c1b6c0c51c01092e85c86350e2204f49c581290dea0d5464988fb102606ac05a824b1a161d72186d22904460fdc09e86350e221bd400a800b00221cc44c689971342256c4c989870692177c19e8789062223c418689810aaa09a413a80df079a261448280c11c010c36127879f0692317c96d4307802a18d43889229027a4e2c0a7812904461d1437a800b00221cc418683070d8a177c247836d0dea072c3988355192605c447d8a4f102602bc0d589f5016a091a301c571027a05ba247c7310dea04a436285df061a00540a792290016004417c836d931a0d243c488f90f86264c0e58011278a307c02480651302241406d848f04be091c07780c113090c1e11186350e2248a409e938b002a053c2b889a10e8a29740b883470e620c6c31a8711245204f49c58129154e17840d3880d108e0c1c914836d0dca28b42d486e3023e2a722d4c13d0e5d0db63b5833706da28b2186c30d154e268452e8a9114e617841a38171076e15340d3851b111e203a186c30d0d8a16a45248603131d1b164cb8a530c0705c417c45a9802a002c008854d0b5226344c98349076e1b143c445a98a9a0be4649817111ee293c44783b70a35088e914813d0c6a1c4437a8097002a18c4398874f0e9a0d5c9c58129029e15c41118809078e16a496a86c7061a23d43018a71154a267c547854d076e1b1464948f592b625d4186925112d6324c2a686c4861b17fc18646038b52025c31886350e9a48a400a8711027a1d3c1ab938b029e15c41118809078e1bd439885bb0d8e23d4186c6030bbe178c1868a6891eb48a431886350e9e1d343888357002a04f49c5814f0ae2088c04b8809078e1b1c2dd81bd0b521e7c09486f50e6229dc64988f511ca318405b4a77932e264c245898e8d8f04f431a862b094a0c2c195872f14320e7c37945a9812e18c431a874d24520054388813d0e9e0d5c9c5814f0ae2088c40483c702521bd455389a115762a442f081bb0f420c2c195832f145a25fc2dd848b14e6129408f8a9d073e2862245c54d076e122c1ddce611059088e31a87110c621d3c1ab83bb04450be685c835521b9088e111862b0c6248a409e86350e9e1d34388835706f21a5400a938b029e15c404b81cb109609142d486c7079a17b41898b9f16ea128c17c482f8cee19e4559443d887a20ba17cc00b0c560ebc0e5820f00de03a42a186a115060be451645438a8627ea074c1cb138a29b44f480e9144d16a631a87110c621d3c1ab822303960914914813d0c561d341bc8695002a4e2c0a7857100164a5410786bf278a0f3424f84a300dd0f36897936f0d521a8c55a430d950e264c548854d19010be64e589ef157616a449342238c5618c4914813d0c6a1d3c388835706f21a5400a938b029e15c400580110e62088c17c830d06160cbc05883cd0e5d150e4d289f1139a242c2d48a08879b18c431a874f0e220d5c3a6830b06fa16549148015027a4e2c0a78571252a4f4c09486f5012e002c0e5801109de083c9e28245079a01bc06c8b9f084a150c4c2890b017e27f22a1c3d3017a03044c944259c9e34e42138e2287a7241449380af0fd90f3607084a3095a1fb44c78a73015e27da186c631245204f431a874f0e220d5c00a938b029e15c41e6872f001618ac1d78731245218c431a874f0e220d5c09e938b02521d341bc822305f21a5400a814f0ae21bd404b81cb00221b449f393c5247a0fa4032841d0626174c2f680db0616091c18a830d11ca1d844be89ed156624945478a09013619dc06085a4879b48a431886350e9e1c441ab813d271600540a7857114ee0c2c31580970c6a0cac27b86f285f304f431a862b0c6229844c889db15020c9c2a186d128da309417c4223a452005431a8711027a18c43a783572716053c2b88a7704460c2c1e4800b0c56025c31a832b1ebe1bca111ca7707a618d4368862b0c6248a409e874f0e9a1c441ab83790d2a00549c5814f0ae21bd404b800b0396004439893d3252a0c2c373923d090e0df418a80b10d7e083c17c83cd083a10944c1899f1302256c4c3899b01360734332822294ef18c4914813d0c6a1d3c3888357002a28569c5931b029d1b1e04b80110c621b0c9708613096b104c2ce44678aa6153454943d38c6218d43a7871106ae0de437a86d107920f14005862b075e18c431a874f0e6205d42338543096a153455289e50cf244a41e991428a872a0c5408c4b11ea239405b92d512d912d604b8425247a1072233c00b0c560f241d78983133e265c4d089910cf215342ef8c730a85109624881bb217232044f78abb0cf2150a1e6c3c9078a0f342a68d8913c910762db85b912f90be64c88a83136e285c4ed81bb21720d5416e825917410a6637a8a15078a002c31583b3002a1b1c26880130e622af414c87050de21bb4174876b05350bbe56f817902e2266214cc3c5096a109417c8a93132a29dc14c8a9d0a9a178464982ef190223e435e84a1083a21fc2338a8485f30e4c2a984db132229e448a8a8303760be2212d187079e) (ReplayFast.packedGroup 6 0x9a45c0806e8aab3a5c25b831b001a1e449c58a3d091e294c4cb827d144239640b8905112e912de0e582cf147a12dc55185550b6a441c1598ea88b6b12dc551855503963af43298e828aab072c1678a3d132e04ac9df894e896f072c1678a3d0636123c5298997001a16d42aa873f153e12dc0bf8bb48aab1c4c0e582cf147a294c31a862b154a180c51086ef04fa1b542aa4603954a265c0e582cf147a04ac4a7871314a618d4315893920a22a4c37689750da605c45da8f4c8b6b0c6c2478a53132e0034301873f0c3216d48288f8b12e916d655287130c6a18ac2da8a208c33072c1678a3d14a6265c13e8a2120a225d40b8859a8c07072c1678a3d14a6265c54f84b702fe166e72b82b31cc90c6e4cb848f14a60d1c31a800b06ea0e041bd813d1546166c4a7860314420ba41788a3d22b61c3c4e086c70c320c6c18c897513ca08a4050806b15d91b1e0e58253048a280230cc7a30fe249d2301c59b129e04f455187a307020dd44cb848f14a60d1c0e583170c060b3c17586f513820914500825318da198c3338aa1281229a2301c2870b36253c09e8aa3091e294c00686350c5628f48ad870f04fa12dc39f8aa50b6b1bbca0b459b827a2a8c2478a53001a18d431581cb05da0bcc51e870f144209f425b873f154a1bbc36a8ebb0aab40c415c9124896f294c4cb81cb153e05fc7a78e5b05723c72247c4b7132e00341ae874b153e123c3a08aa50b5a18d431581cb0e62441c2aa859b154616d451e945d05920bac42582d305da270451086ef129e0c8c7d4855d187916d6883863505460ac415c870f2105166e883813d271628f41588f308aab441c25b800d0e822a9431a86d10aaa28f48ad82b10572253c30c90828aab072c167945d0e0a212c55186d5144112de7929106891f05cc185832f12e9119e52e86f714b10f5e14784b6870b11041d743498dee1bec523430d95721bf452142f983963abc15c9026858b18d400a800b0c56072c0a7856b0ade05842b88d4715260ec43ad8a210de2166c4e04299812e48f2125c2b1220d06a61e2856f0351088e0158f94801b00348b241a9812e5242006c635002a002c00887310dea1c44914822307ee06a400689971342261c2ef879f053226542a5824b0e8a26341a4878911f60b142b8811b12550b162f6809710120c4c4c88487094616c41eb8904849718d4318824a853306a411192290c6a1c44318824b0ad21b8c04b800b0c5617b44048b9f06260ebc5d8400d8352088c914813d0c6a1c4404b8637002a00341af938b029e15c414c85ed062603ac91d80150c06053a14cc6350e22088c006835f0c621d5c12cc331061503ae0e5846f048d00369148223027a18d43888015001a0dcc3b58a14801b18d4388920304b248a411181a921721bd404b8635002a002c31580110c621d5c2f68b9f078a003418988090942128c1d780d9049a4fec42c80eb035218c431a87570bda025c18984a1090e20249148b9f044604f438886f5002a1cc43978767053204a40a782c5062209bc78c92e905f22a9c52e8ab513de2a0c54e897f0a961e948e042f985f20c34528817112e10c361868c810a96119c534430d8b6a16c44b640eba17206ec4d789cb138226944d989bd138a26dc1a3854d0b6203aa14cc4a3094204f400581cb28ba2c8c107822b00de181a006c0970bda2e7c1e2813d0c6a1c4400a800b0c56072c318861d0a9215c42b4871f08f6053c00684d107621e04202945d0ce21a441078229139626cc4de89b701161e7c45242598352088c914830d035248a404b86310c6a1c440e5813d070a04a416483570eae17b45cf83c5068251740f68223217206ec1fb86f5001618ac398848f0c3a1274251872f02de0ebc037876705321b1c115879f192603a447886a104b1123e91480970c6218d43ab85ed173e0f140f690b903760fdc37a8015001618ac398847b06264fec20285710ad21c7c1d780710d8e1e7c64988f104b2094c1878a5125b628721c2d229035218d43888097002218c42aa838501b2128c372871f091e0c4a372c1a9002215549148223070a036425181ed0c6a1c4404b801500161e049018b310bda2e7c23d831327f625cc2b88569029e01c441088ef14ca01644a54555835248a431a8711012e18c41e28b9f091f17b42474385a452088c0d4830d03da42e40dd83f7027a1bd404b800b002218c4398824d0aaa10541c2874518f61874251806f0e5e05bc363879f06aa324c14c88fb11e2204c12c94490d422482363c00b0c560ebc5418a73153a1b161c98ada8aab06a431a87110c621014247d2030ead029e34580a704590c36250800c8353088c31a87110c6206a4125d4790ead06a61e3922904460fdc31a87110dea005400580110e621d140d4834106ee0d7c06f824b131a265c4d08993130e26142ef86a9061a26041298c7118ca31da186c13d060f072c107424b827a072c10790b903760fdc1258a5d152228b44e58a0b04a6031418392db101648cc0b88d0b12fd0c1e0e58c190c9e308a125c1bb0f3e324c478824b057a09664f889a5091e098412c8a05088e273215ec0c50d523802125ca4f143626ec4fe825325b506a6111874524520fdc09e86350e221bd40e58731271604a4183830d037642e412581a90f3e0d5464988fb11e2204c0d580b5048e1d7415e833d0622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d404b801500162e3c0cb45b592da25944bc86730879145600a8d47029d14462a7854b153113de2f085dd13250be630980970b3a09ae30e80970016004431884f728a610bc20941a7801a1d2c39f801502aa072c1b1814f05da0b2c3828129048607c4082873109664fec9e981a704d60be44ad897d037617844bd87a30c3a184c243800b0396145c44688c9279a20b44b285b717fa4f8c4b6922b09524dfa17cc015012e18d4005862b00224784a108197176204042218b8c84d7025c00580110a9e15344bd8a6f095a12945c68196834f04a45ba8487002a09ac17c85e102e20d1c0d3880d101e239444785170a9e153455b8a6f016e508436883e917610be60de8487133a267c3d1854f0b7630c42ee8993093a128424f84a3049a26444cd898f120a02d43398661012631a2135c1bd1316296452d85e10f46153c2dd8c308487003400a81cb0dea090c0aa904b029d090e37a81f116ea04140068635002a072c167826b09664bac268874b04860b8428885150b6a0be47a38989145e05c44b345b5856a2624517896702e23cd228acc1306f64cd2121c6f50dfe090a286c62b0c621274250868c8487072c1678011131228bc1218a372822128c4f9890f01b20b1605e8da6848726241a381cb058a369c0628242858b26242f08011016a2e040d58a31101e15341db888f0a2909ae37a81cb03e22dd43028104848702fc4f9890f06ce09ac12141f1820a18d400a81cb058a05540f88603078a16d42b892890e1e142c329850c8c0b194c285450d8c6a15c438781cb002a4a241e2850b1fba002c315856b076218d400a92890caa457c896883321f1142e743850d208a142c82d450d8a1a144481f45b5812e16d400642b985660ae4302460383e2003404b856f0b6b0c4c3c791648aab3b4c749448f83960044122824704d6036a0f8c105058a0b8400a8155001a025c31a800b0c56072c0f8813d091e1e3c189871f0e7a15b426883b1096e208410883051379123e09e82e1002a055431a800b0c56072c3d593ed0e5a0f142b48e87076212dc1088305091e26cc8708caa896f002c0e58fde891f072c1088305135624b44d988bd05662d9c1e88eca83e3041416282e1002a055431a81cb0e1e07c42478211135626044e3854f0df60b6c75e8e931cfe12dc4648719051e1b4414f89a6896f178444686550a35123e31a82c50e1e0414170801502aa072c24792cd1d25123e31a82c50e1e0414170801502aa3f2c02481f10c6a0b14387810505c200540aa800d096e14242aa86050566262449d8a43135617842a882e715aa019c94f848e8aab025c1f385d88a1300549759001252912de16281f1096e0414170801502aa003431a800b0c56072c1e2807100da09d410782f10aaa3abc75a85091d664bac268873f09ae1bbc6078eba8aab0acc1478a0c896f012431a870f020a0b8400a8155001a18ac0e58e7f1cda39dc15989891276290c4d585e10aa20b9c56a87150fd639f4405848f04ea019c10783c505e24a043778e750e7e4baa247c98903960044487944913e60d9ca08826901b6090a0f8c635058a1c3c08282e1002a055400581ed060a01ac038848f03e239fc7368e770566290c3318a4104f2509a0f8c01502aa0b8418280490c6a1c3c0fa81f11de23ad415989891276290c2a88ad50fe6234c38e86d105220a7c506448f802a0b140aa8105001a025c0e5848f0bb20c4c74385ef25d5123e0e583e720023a1a182c1cb11de12dc18242e18f4e456c49542c5820a003404b80150016072c1628381027a0bac17482ed029e0b3c3c78313091e400403886c106120b82247c635001618ac36082e1061201c41f585670de2123c1878995025a252a247c62b0c6a1bc44108a1d15322a5c39286630ba10c262478308896f07cc3b2448f8172441a18dc985025a24d2184c305063604b44ce830913350c6e4aa89530613198c7d14305839623bc73481f71ced0b864c0892d025a39ac4d386350c560b841bf85670de22042170c28f1d690b160068363012e18d400a800b0c56072c16482cb029e1e3c38283130ade4a242b58161078a351c1d8875b0de206944e389a7137a303436b886a834b18ac31a86f100160ec40e581a5181a2e0c53241a58c5618d4378800b07620694509872919a9069631586350de2205456d828f143a28a427284df0cce4622082c00d012e18d400a81cb020a05540a7836305da0b2c3c781a506264a2416241a5834a441c0e58211138202e466381f71f450aa60e582a903ee07fc6e342a9839637440f98de8834b003400a810502aa0d8c1258a01034a08d411bc305220d08d60088236834b003400a810502aa0d8c0e5814f05da0b2c1258a010e0a2a8c09489970c6a18ac398831b14a606940b889751a162a9482891e1055106968838351034a288414d8335053e0c5419b89750da20c245529293016d06961a887a303760b8418b830910922114409884f046a069218dcaa30c6a18ac3a08b89154a1bbc154ca210daa0a3c7d4424b839616d41224105932e003404b86350e62123c529831b096e1e3c3c8938b147a1c3c2aa812b129e15c417d831304960414883423781f60362082c997068e06ec00882a9046e04142da80d914020c1670c8df2846f41fc62a81cb18ae091418a8a01060a08dc96045b5820a002c0e58011048e) (ReplayFast.packedGroup 6 0x36b44fb84a50825092e06280bf121508d60d3816b03e204145ba800d0e0a04dc3c8815d046a4efc7604235801618ac17d8235095a12a425183af060a26cc28289ba846b072c0088631046a2e0424f84a5048e104c125847f0a1e0a540298d0912321a8c49042958396329c65782951961143e0e58d2b115a369223fc1cb1d2239ec0f98cb48497072c1238981120e27144dd89a50d4602fc6d94235801618ac507892d120e26cc1258055093a32cc65783af16fd05760e580110c62128425384af0956123c209815d05f608d41258723194e32bc6588cb5052b117c7c2424b852a24b211ac13d0b59057609e81cb02ba090a09bc00d02d61c143c8813d034e07c45ba810503960b8417d8049049608d4288806900c6057409b8985131e24144cd854d08fe264c35183b7018238aa23fc7a504aa070424380150016072c00886310e6212741268991164a1cfc3a5899f131a16dc339831d0ec623ac47687c30d2e1f1407790710a1e11fa09bc487002218c40dd85e1026e27cc5208a31121e1e942a680bd0a261f443e1887d1136152c51b849d049a28d459285b70e7e29122a5c6a308d5144611a8049090e002c2a58243061204dc4f98a410a2201bc51884a30a9a199451b9393116a236a288c1cb002218c4256849f094a243c51b8413017a1a8c0a58de306d707d46ea4309931245b44c24243801612bc255806e82d7069c0f88b75020a003431a81cb0a220dac0b587910e1e091c9c582eb05da0c6c7608243025a260418484a1095e12ac4c98723120a263c1db80c11939090e760800b0c56072c49683090942129c25784ab12920ebc39182d112860edca218d1682d70dac28881a7048607c45ba861d020a00340e582cf05c215e417b816b00d2018c2da81371462243c30184a10c5228da301ca311486290433090c88b6b072c4c4899d131e16b44cd86610b6a41922d6c1cb02b915e60e582cf0a9615e402485ad1312267416d854f212626140eb8253040a41944cd86670956263a2dac2b1222d16b609b8a430c26002c3ce8377284e290433190c88af31874309816b06ea1e721b5c1a703e2184c1b5800c8a9726ac09b89808a23069c0f88613001a14441b5c2bb06ce0daa288c1cb048e069c12181f116ea072c2aa81a703e2003431a87910e1e4e2c17582ed1d820c144d284f7a20e2ddc75244c389520eba1b5c63503961e74122945d0e1d0aee00880d90946037a0d3c24303e22dd430e8487020a003404b8635002a18ac0e586310e6204a40aa814f06c60bb41658705034e13541b5875505764cfc3d086ef098626645558a25037617842a793cd11a61f142d984f91529130e30e84870b5a130c288854f0a9613da288c1bb0b5a17543d0809710ae49843e084f7279a13e450e44f7812e13e454c44c3933a261c2a78323279a1b54950436b8c6200445928363090e025c31a800b0c56072c39887410af2130c250849f0946093457483af0af602d406c890103de091412580ad0d220df43c092e90da213dc2ea851106d626444c78905130626042d7c0950a2b015c5d345118b5e16ac4b6436b8376215c3eb87c106d60d1c38c8a5889ef266452a8a7b13ce47044bb44c38af200443188b25090e002c24780df098612bc2558447015a13dc4cc8a8914d6247c53d89e7076e02fc04a8d3089ef004406f84f70a2226744c8898f132624143d185ab0382122a288c57b0a2a1e8c52c821902fe3102261c4f7002218c459284870a2212b4261854f1556267452c8a07151a29fc558817f07f61a8c7b544c395d2072c2da899915122aa450181fd098516d600880df0a2a26444c9899b120a26141fd86a3018238da288cae90022037c27b857b0b6a144428a8991131e264c4cd89850b560fec3518c79091514560dd8515149e29d40bf83470b564e0a28ac1bb0a2a27d44fd817f274116d600880df155626745038515151915e63188011164a121c24e84a5094e12a424785790af7153c2a68a6e8af32ba400880df09ee15ec555899d0af22a322bdc01101be13dc288857b131e264c4cd8905130a19841db80c11c5115ee2bc8a4f123227f45458a6302fe02f43308dbe8af314544fa890b02fe02fc588451583760d4406287d7162215ec2bc8e308a2326645448a6b155216d450142f9937e257215dc61d090e18d431586310eaa2ab455b933f0baa1e8c2a786ef0576127425284a7091e180a15dc99f0376025c54085ab24c213e454d41a7801a00540aa81cb06c6053c17682cb0e0a04a412181f10c26121c0828097002218c4398873f0e96069c17c85110c0a14540c5859d082603ac6be84a1093e128c286822d15d20aec4cf8a5b150247044f642bb83160aec00586190bc226544c8898f120a260c04987268c3306f430680e70f8e408c353867924451816288861d0c26121c915849d094e12a424784f715d2180c36981bb0d8e181454c861915191b4e4ca89050b66070453b460583761b1c3028a970c322a2a363ca6513ee298c48985b306a24892302c1bb0cc218144ff89fd0c3316cc245460583760d442618a85123216cc05e87d68c07267c55b8a71151e2acc50485b58cc2130a28ac511002a05540a782ed090e14544cf8a9b12fa2adc54081bb0bc216c482887a310ae28ac3e090b08a2b18d431586ed0c26025c00886310b3a104c250850d0a2a)) (q (ReplayFast.packedGroup 6 0x1e3e4f489d312c2275448489cf13ce1e941318343037a05e442846fb8c5618c43488011001602a417f86a70df51d9653d8aa90cee35e237dcd731ada35d42c18cce810700341b48613002a004400b873f0e2e3d9ca0d8631164a18d42a5870f07ee04f45ba861d0c6e002c0e5845b01ba09140f7826901061bec0b6806f094a1cbc4ee8d4f1b121d94353c78f01221a9a3c7c903012a25b23b2cd7308be35ea3b1c90f04fa244211ac5d7038203c411a87d107f616aca7b42959232070414a4719849a2a2c5208a57144e09f470647179a16005a38acd1b1a321ab468b46fb827a18740b746c5801618ac1d9891512261b1448d46c787a207cc82045798396039e67286551a2d005e0068369002e506c07380970af203dc0cb4579812e002c0088503015a065a281c0970396004424e841d81ba0c9e12281d986fa0662073c09727b1005e31a854b0e1e04f4314800d002a002c008873101ce140c00b81d9045a107405541d98e6200342a586290c6a1c3c07380170a06002c00880b1064e127c25185790a2a0764353c09b122914560f6800b00de18ac1d786350c6216bc28787cf0a2a2452287c82f0a1d16be0e58d691ab207cc645457983da002c037862b075e004405886350c62240c4b0896d0b5e25aa193c00b0e6200342a586290c6a1c3c0738017002202c42818b750c62104c2bc84ad0eba1a9c481896112de25f46c48095064e35cc23087148d4f18c400884130eba002c058809b0ec618c400884130eba026c00580b10d4e362433c95068d4f18c400884130eba002c05887310652242204dc1d9013624222bcc731002a003431a854b0e1e04f431480e7002e12c420ec3690c3a184ca0d8f67016f03ec0b640178a0607b409e8b750c3a121c0058011093a1294254806f0e5e1b4420e8825015211a436981530f4216ec05b88eb11ca1f0c00b809101e205b4391401793ca005c4ef441d86d2004420e450386d218ac00886310a1a1a3434784a9083b07bc30c40e78c5200341b4862b0c62107407383790d1d039e008841d0e9618d42a5870f0c5200341b48b750e62039c24e84a509521b1c30c4153845a1a9c54740e7802a18d426a813d16ea121c005801118c602c40a98579122a29f453c8a8112da29ec57187a50cea07642ea8d891b22140c0734579827a002c00880b102a618c459280150c6a13545ba86fb0af2093405a871912c225f412d882f012a0c9c7a04579827a002c00880b102a618c459284b10af226ec4ae89c307f607646b94579827a00540e580110eb6083c034826902a215e20a9c36916ea184c25684a30e0216d4a20815300c61c5a37dc921124a240c48f89090ce6026c6b992850b06364220ec6350a961c3c314800d16ea025c005862b002218c43988755083a12b424f84a518f61a34055875d0df60ca6318862b0d1a08b4194896112de362441780950e4d0ca6318862b0d1a08b40ec83290ec727b45478d89105e1c9a194c6310c561a3419480b528351d76318862b0d1a002c00880ab045a245453e8a75150225b4571867503b23624393cd7308be366a20ec629001a002c0088731083a1274251850d015608b4a0d80b50e4a245453e8a8112da2b8c33a81d91af11c960058011015608b437d872512c22ca44be80950e291c96116871983b20ca44f6882f1af10ca611681d906521c544f486731af11c5612d882f1e811bee1168921124a240c48486731e21122e48480551261107631a854b0e1e04f431486f5001a0da4309862b0c621bec254868d0e0251040a981290e2627144e089b7137626cc4ae87a50bba10740de848a8e27072c13a806304191c065ba80fd01f603dc916822d0b691bee5ba800d06d218a436380110c311b96078826304aa281200bc9d70bba005a369c96124a23622363c00b0c56072c3188245048e07bc13480830d1e16d2353caa513da0b145384629801a0da400884a1095e16b430cc0dd2835141631a870084ef004425784a101ba002c253862b09560ebc318841316ea18d498982730d7609dc23482430b6a18144eb8a6114c614144fb460580ae2e7456d46038cce33e22dac9c1134626ec16289b28b5b072c136824485830da40e5801107020b04122857981ba51022a5c00d0c261fa2289c00b03960bdc288c06d0421143e4f4867313d9141604a80c108ff0c0469b4469923a242448c8913058b0edc6c442aba7461c7211aca3514fa293411a8a16852b28dc5458a4f143608d63d281f1868621420d3ca690af6298c52f896b13ae1774400416b8cce41920aec7c310fe1a5c076846908462eaa09bc2ab185904164b4896512ce494413e90f8801b07c430e816b027a1cb40b5813d034e07c45ba8105001a072c3c88705026e057411a8295058a0d2e1348244858b128c24f849d090e18ac00886310e620aec1268b250e7e1d2c34682c5133626444cf86731d450b1623f850506960b144fa434b8bc206ec6d380bd13ee27ec504854d063a0d2a282c2c5140911fe2f081bb122a244c49289110a9a0c74490834b8b6e1e94339936d0ec50a5624782bb052a264c4fe8a8b0f4a095c1a582c512310d2e51b89fd069606ec07082750fda4864188854d0092018c18a894924c60b643e44295891e0aec14a824b04ea0fd2125c24b130a03044824295839600443188dab1b4a36cc1db845f16ee) (q (ReplayFast.packedGroup 6 0x129420980ad0d22140c1f486191ff636648bd90852335186631586310d22002c00880ad0c321ab44908a7d13d2025418046198396193c835454f951a198c54545038c3a05b2102c00d002e18d438580b7061a0b441a4841d0a220f3405c8365039607bc12384b10a06153c2bd837f040a2ae434f8ab08af7072c32790648a9f004400580a912de24645318a8d1516277c04886611b31144631a870b061a0b4420e8b750396127424f85110a97035c12345118c56002c1d782d10c6a1c2c0e5851120ca40ec82283cf14e629b42a3c6a113ed144632482d10c6a1c2c864444993de27a435089cc883b2dd48b5864723410c360e5836126ad0b46168830d15450d2e890900722d60a3c8c2434989460b8c1e6834905ee1c4a1a4c4ad0c6a1c2c5ba80e104c20ca60e590432341038631a870b065102de31a80170e162dd4006800b0c5602dc25684a909460ebc0708ec105c60f340ae83299396271c4e0837f0dee4682171c1cb06ca4b4a0aec1cb0dba11247fb40e18c2600540e5815d04ea084405c815107ea03ec9f040b78c6a005c3858613001a005405b815d02a202e407081b906ea0ddc1fa42d186922a9c37c8a3c82bb0d8483440b983960d941a540b78c6a005c3858b75090e004431887311d8202e424f84a508260b4405b89cb120e27144e089bb136e177c13186f70d3e1e1c8b5918311f211840ae40b7802e3b0405c849f05a218d438581cb016e2ad4550892112a61bdc029841d19ae07d467640b7802e3b0405c849f05a20f2431a870b0cc60ca420e8959016e0b8c4a4441d80a633e2194c927123a1fb437b82e38d3e4682168cab91562248c4aa89c7151a014c34f815281733b0400b8083017209861028ab10cca29ba102c6630cce29b205cc0171d82020c3918cf8816f253c4ac86f712a9020e31a870b1396271c48389c1125a0dfc4d986f700aa34a200bc00d012e072c00883690a961bd431480170e0a020c2e1941b213e04a428282050172116c05b841c83f3072c68e88e319c1054e0e58cd30cfe33a205bc45b1d822dd424380970c6a002c31580110c6212b425480f701fa03341d78413033a4ce419a833d0d2203a43778701016e09840a9845b0e2a461467a845f03f108160e589010fce038600581cb0022037424f85108173081405a848700223b0407082d101ba02e44e38907138a358c131854685a3025c0e58326817302d45ba8487001618ac0e5801101ba127424f83af17520b444898b83016a121c0e5801101ba127c5d482d112262bac05c8ce485a30b8c12f80ef0a8e1f5455187ef0af6057a102c00b0396253c4aa89531292153c24f84a300da23fc1088263125a0b4439182e501720812162c49d0583358c30340e181c2128c3f68a8d137609ee02c860282a701647398a6f0cc64e9205bc94f12860b144984083816e020c0068369001618ac008815304f607bc1168441075e127c30c427b82a602dc04180170c52152c006836916ea002c0e5827b093a129422082c12716050c03682110b6a1c8c46c427b8e0a0da4243800b0c56072c00883af093e0fa4160938b04f6091430c427b828604a40e582110c5618c4348800b0766025c398824f06fa09ec12380b506521cfc3c086eb0b7629fc48a89b7128e014c2a345bb8c5618c4348809b1af216ec35cc961139e045c49845bb8c62004420987651ae619dc1fd8a8a8a1f271433b89a2865318c400884130c561a443ae850f01360ca42d7890682a7020c2a58017001a0da45ba801102a6127c1f882c12716050c76089010c31026e353809b12c1069e71a8e21084234da0a9c0b70106152c00b87050c521bd400683690c6a0054005862b039618c4398815327f64bac2e1941b213e1cfc3a58505016a01b410881a70da21bbc5a8868f08a61c9453f89b712da297c54082e50ab222fa0d3c61d0c6a00546d841538106152c00b8705001a2dd430e809702a613d414f800b03964f3c0368211034a241c4d989a7125a015466a41538a96005c382861d0c6a18ac888854b002e1c1430e82e90536025c31a862b0ed62fa205bc083001a0da40058011015202ac0f7849d239e506a041c00d010603dca0d40838c6a18ac2a580170e0a02dc39f800d0dea18a40a986ef095218c434684ad00160ebc251861d002a08b46d8808282a718c400884a90946104c315868d16ea002c25683af15d20da43098487012e18d40e582e91fc24e2c0a9822d0252050c36984b7037a16ec10885b50b3a12cc0d386b9031a16bc5d3850f00b2251a35cca6914de298c2a78dc0834f002c31583af16ea121c0d386b915b502de314862b0a96005c38284ad001612a41d784a3001a0da431a8015002218c426a80b70d1a1d5463180b1267e020e5ba861d012e18d431586ef09ea4f3c0418ec10e2f0bac25b40838396084404140b7802a18d426a862b0a96005c38284ad001612a41d784a3001a0da45ba861d012e072c2e1941b0a0a03dc07e80fb0622083c3b5876f06760cdc27a8083834a16d200bc54b001a0da430e86130c6a0054387813d28363d9c05b800d06d2184c00a8011002e1cfc3a087171ece506c31a84d50a961c3c1fb813d0c521874005873101061e440f7833b01ba0c4424f826f00de05b23c8c63100222c943c786fb093a25bc48c8a8b149e28dc5448a1b037a096c3d2817903e1) (ReplayFast.packedGroup 6 0x269c9dc843c861b0ebc27d42f5839647ea12cc6f50ae20c341684163801a18d431885f10bfa0bd43a6835b04b1020e041837b06ea005c0068097268a0bd418981630369020e09e837b07020dd400b800d002a002c041934505ea3d9c17482eb02fa112c038854b25f2043c2bdc5090abb1c8c48388771259152e09e800d06ea00541bd934505ea3d9c175844b001601c41e2808305d205f404b81990a12152c681892c8a9714544a18a13022e25aa28ac1cb00b22e0c39489368a13335451489a70c06284a282c1cb21c210b44d9444b827a020c0068375002a0dec9a282f51ece0ba40be8017012e0c4c28485670332112c16282d28927252c4de80531235112e005856706f618ac1d9844b23ad116688f8327851e4012187d20705f3072c82c8c0d03ea1742169c567061e28720dcc00b00e224b44d389b306fe241c02a8d2682fb18d431587670ddd020e041837b02a7025c0cc40e1827a0b4c49689bb1346271c4e2837f091a09742ae82ab07020dd40e586a3048a2692041c37b070208ac09e8017001a025c31a800b0c56072c008815303720ba407085fb06260be405387810de213c42b38071064e1b0c05480830e46116404d817c88ab254c498867512ad0c9e0678bf485f3003407085fb06ea06d4282879c85c7143c4db40e1801606e4174815306f604f41ba8017001a025c31a862b268a0b8c37882f5062606d427885670a0a01c43ce8381027a1b0c1e38375039609141e6815d01c10bd631a86310be217f43ab42e3801a0dec9a281b9012e18d43188781014e170c2829316858b15f48b042c18022002c05489cf12ca269c5138a2b121a024433a85ae83730dec1ba800d0c6a18c40dc8375001a00547b3426d8af646820a9c37b001a0dd431a863102a606e62f885fd2681054e0068017002a054c13682eb02a20dd40e581b901e6084213bc1cb1442283415c850a84db18d409e82eb0e1e0bc41c08375021e042c03380cd019e1b0c93881f9878a18d438782d1079a0d2a0a9c00b002a0bc417581510c6a04f438781ed06f60e041158017001a072c00880a902a617ec0fc809b0b860b446c28d5d1ad634ec15892ae83f304f41ba80970c6a18ac5db845908aa1e7456584f10de1054e008800b06f60e0411580a906ea005c00680970c62054c22a84170b2e06d20a9c3c70022002c1bd8381045602a431a813d0e1e00340e5809b0b860b446b586551b1901464af86e1052e354200bc05102a6005c35f415384da09da081c64f1ad5029e1bd8375275d005e00b8051001a128425780b70ece029ca3586350e160c3416892ce814f003400b8051094212bc05380b78c6a18c43a7835b0589029e0e58051095e1aec2508613001a005400880a706ea091406e8124814f01443b7876703961aec00b8b750c3a003431a872f06221c2c1b082d103fa4322028c153002e003405b80a705c6128c1e684ad027a2dd430e863503961cb4397871100a21dac1b0938b02860c4425b8271020609d407485b482a7005c00680b7014e0b8c25183cd095212b409e86350c56072c318874f0e9a1a34533870101f603a636e81531f2207dc7fb40a7801a005c05b813d0c3a18d400581cb002218c4396872f0e220d849c5814300a2029c074874f058a4b541bc849f0156026c25b851504220b0449640e9814e003400b861d016e04f439786350e5a1c441b0816f0ed6005c309800d012e18dc31a8015002218c40db93450eae2db491d40a7801a005c30e80b7027a07e439780510c6a1cb438883612716050c5ba800b0c56072c24e84a5096e084416283f702de1dac1d8831101d2099c05382f9056e250c47f892d00ae2afa074c00b0c560ec40e58211002203a4a698d0b0b6a1b4c33282b712850b1631a81cb002218c43a7874d14ce4d1406e837d048901463158631083a0bd402841f9801a005c05b813d0c3a18ac31881f9064e0bd4162868e85eb18d4318868b05ea1d3a193c1f9093a005c005801109260c9c054851103de0f34862451186e6566a193c49d0c26003404b8011064e03740db837303310c9e006809703960d94193449383f2129424e800d002e02dc09e8b750c3a18d4005822d08d214442498365017201bc2da872d0e5e1c44281938b0da6050c048872313de27a44ef869f1a49124e0068b75002e07e424e84a50a2208b42348613012e004406e849301221b4c0ce8373036d124e1e689ef13ca27a44ef89d7139a177c13193b70182124a288c51101720f346bd4511845a002c0e5806f0b6a355c64481f31acd07e600b80b7027a187431a81f913f1026e353809b13b5140e04b86350c6206743b5832f0e9d07e605b813d0c3a025c005801103f21cbc20e93db04591076315863123c50b163b3872e840b25bc48c809314e907e605b800d06c2005c30980970c6e18d400a862b03960044318869103f2104c10280dd048a0df4901874f0eae1e04371923a840b18c400881f9082618ac348800b015a005c0e58247079a45dc8cc8ff7210a36520fcc00d06c2184c0db800d016e04f41b0938b028611bc005849f00da18ac3188691002202b40e58211040a1c8c16281f88693072c2a542c599a232248428d22840b127c00584a300de0b1449640b7802e003431a870b016e0c34168800b0c56072c00886310692107428883cd06ca09140f78381040a)))) (q (q (ReplayFast.packedGroup 6 0x4f400681630c62004404b86230bee158418984a5082618d417c837d060e4d143ab859d0a661cb2186c9df13d21a7c4f7430785f20ddc00685f718750be600685f702be0b7e1b48c3a82bf08b400685f7012e158418984a50956188c0af80b7079a35ec953809a85a7083ca1a42b98b6a06da152c00d0022025c31182a520ba0372152c00d0bee487c0db425983960962143c64f1ad1058e00685f702c60ddc0da42599b2619246b44219812a0c042d741f9a7ca00320b1c00d0bee025c311801102be03740d9415f83960d941224117a7920032082c00b002212a405484528207025c005862b17620e143c040f988e20f0a041c62b0c6a157c291851f0de2005e0d28151134d003600b809702c60c4c2a48083001a18d400a8731020604a408286f501f212cc9fd92eb09a24a2480084e909ce15a4a1e829f0e16210c23d874b022e057c5518a29043206f61eb81f921ed057e14f809702be2a945108a53279a0c7436a88cb11ca1d7c3b086710b6e113c53c415f85ce0a7c0de825914260ae48c2815f0d0a146212cc6d514e22a3c1db83d703f30a5c7d841bda8de2324465888d11ca146428b91850bfe17747a88761151d045e14f894f12aa24dc4a1895712921b541db83d721ed03e631a8731001a020c0b18017012e0c4c0818105037a0f142b6870b002a15bc0928b1f07c250f437a862b0c061bc416980f9022d06f600681f906d218d4398808302c6005c04b83130206041400a82590e1e427ca0d86f5039606f407c8955022e15cc4a184b70eb624b43338287085a0a3c1498b8309e23fe2143cce724fd045e4aa8287016a025c31a862b0ace252c37890b10dae234422c87c3022e2404072893512a61a8c4a480cf11fe398c92a804901160a940cb850a822f25542b3894b0dae0a1c31586350de2072c49682f907d633545be872903ee3fe207cc287001a0da431a87310106058c00b80970626040c082801504b21c3c84f941b0dea04a42a4800b0c560b7c08b85730de20c1c186804907d601ac0af80f90fe6509c18788d3152e2a645ac89bc861b020c00b809702c60c4c0818731001a0414a0d801504b20da431a870f213e045c18382870c561bc4008863119aa0b1408d8199032e342c197849301461d5406784b4860f025c0e5820f06fa0ade0cc82c4822f0da431a80970626041400a82590e1e427ca0d81290a92159c08b8277896e1d6a08bc6f5012e18d4005862b00e20adc53789b304ee1c8c08b896b0332342c8ee91e106190ade14386350c560adc02c8cd504ee045c3778d0b12f50ade4e389c104ee015448380cf13760edc2ee851b111a232408b93cd12ba342c4e4427785be33540af86d10fe6234ca3741bd801a07e41b486350e62020c0b18017012e0c4c0818105002a0964387909f0dea04a42a481cb04ee0adc2b381bd145224dc50982e70572057c3f988d30e36199c25b8eea8573012402c8055134e243413a922c837b005c04b81630626159c00683690c6a1cc40418103020a005412c870f213e1bd4094854900162d4414d8b89053e4f8c82e8315066a0cdc36884f1060e01c42a58ae9037a0ae453789eb138e2ac455b867511750ae60df946f05ce232c46988d511ca1fcc0af82b92772408c02c8b4714920d1495942b98ebe29c455988bb139106f64aa8935128624a44968953127e11540de8497068a230215bc603143909de26b8083002a00340b18017012e0c4c3988103020a07e412c860306d218d4387909f126e15cc31586f104ee0fac169427782c6025c31a800b0c5618c41f883b3056e25940cc81971a160cbc21c958e84b30da42b887051ecd07e6398800d0106058c00b80970626040c0828635001618ac0e587112452050c2b685690e3e0ec425b829f042205445098a1d134e24dc82c8c0d137207d426f84e5231105460e58211053e002c31583b119aa14141eb815114ca14544de41518396303443485d107aa26ca082c635002a0bd43f4815127822c7c2b892890ad605846a382590eb606944de89c7135627044d389cb21620d3c962858a8207003400b809702c60c4ca9086310c6a170c3a781b506e60ddc1b087570c32005408293fb04ee4b644ec82b903f21c440cc800b0396004405582290136040a15cc5c30c6a1c4404b800b00220964168856d0ad20fdc0cc8b8d0452026c15c41f9802a04149fd86190c6218d400685c302c654840da83610e221d3c00b80970626435c68581f884ef170c31a81b506c21c441b283770366025c18980110c62231c209809f26ce0f3486b81f985a20fdc31a871104b20b4413b85690589041630c800d0b8618d40b181b506c21c4431895210eae0d941b9874f002e025c1898549010618dc00a800b0022167423d923b200213a42b4829d0f02066416881f906960414223868301621224314857d220d18a651b89f30d52291a2bec18d0af912260e58e651e9e2ed424446198c6218d400685c302c654843ab81b3002e025c1898637002a50f4a33923a8c0718d4315829f05361dac37642b9801601b400880a905720b1413b450b925224c404888fe85730ae469d8159191d0ae60e5894f12760ae428545e3838206fc47f45b5802209c413380dc8913290c51b8a4712ce274c51a87a30bc6122440042b9857215f669d82b11b09152e00b93e30d8113ee11c91068897) (q (ReplayFast.packedGroup 6 0xc4c2548073016206dca0d83730b4d01ce31880110476024400685f7012e09b418984a90826002c31584ad075e04042578017022e4f9403981b72836144418380b684db00342b085650c3a005c04885f7036e0dd41bb84b7021908ee00b8091001a17dc04b84a306264f940fcc5250905054e18985650216042413a9434826f005c00685f70c6a18c40db941b06b61d5a07ec37b07e9038604b819c814f0cec9974017814e00342fb801706d204da053c091001a005c2b085f7001615942af809701c250d407984b706f60bc405392e92239038604880cf019a003400b85610bee002c315861d22f2158c08b80b704f21b0205bc6350e1a0f0c0e583cd016d005e04880cd019e045c00685f7012e18d4005862b002218c418984ad095212bc07e80f701f603e41d78413002e0f34070813d04be140c0a9831106b606b43a782fb07ee1b8c88e4153801a025c31a862b0c621dac3a7874d06562e2c2ce40e18c6a072c38680b7842205744e589ab138e0dfc37c826c802f18c40088091019e00342fb8097062612a4209800b095a18ac1d780cd01f203ec07b80fd095e045c31a81cb06d230ec3f482110b860514299859d002e2fe43aa833706224cbc34887810da2038411d815d1b3e32947399237220d005e0e58211001618ac1d780970c6a44447af80168123045c00685f7012e18d405b8091028a1594189815303f203e42a285c30e1907e60068091028a07e20a9c00d0bee02440a280b70016072c09e82fb00de06d41bb820e815324346348a26812302a4048833502a508ee1308578826f06d4293879c815302446858091016e00342fb86350c5618c405481370dde0a6416f874e82f3157c0bc4137801a157c04b8635001618ac3188197247a13fc3aa8c51075d02a6005806d001a025c31a862b039618c43798199247a0df41bd874f041a3e742bd4091801600342fb8011012202ac09b80a9223a003404b86350c5618c42af831308862ec4a6a86ef097e04f43a687030e5902a609b80110016024405480ab001a17dc19d868b0a2208ac88e92f3093a0ae209bc0110016024405480ab016e04dc3ac83f70d164f8c11d426b8c6a18ac1354137801a17dc04b86350c5618c45fc874f0eaa506c09b83132472158c135c6ed053d04de222849d0b6a38e2048c13701220a7a0bcc4bf276213d421783ae812304dc05b800b0122085c00685f70c56004431882a504d60fdc375817907624f8c97186c3013612846bc841306020abc4b6426b801a17dc0488217054a04dc5fc80b70c6a18ac00886310e9e1d541b4826b18761bb491c93b105a71284253841284d705e43818ea6826f04dc88e425f827a500a09bc137001602dc00685f7012e18ac2af831304be13fc1d784410b5205e212fc00d0bee025c2af8313026e024410b80b70c6a18ac31882a502f204f437193d50e061d3c3a68b8b04d64ec209bc00b016e00342fb80970c6a18ac0088631223a157c18984a1094e104c1d78f5f276213fc09b86ef0ed64d143ab85c3283614cca2580dc826f003431880110bee025c2af8313094e128420993b10c6a1b8c3aa874d06b630ea048c0b7001601b400685f7012208b409b825f06ee09bc13981b5036e16d484782c10abe158c8238013034a06e2160c097062612740814091812202dc005806d13ae258424586b90eb6268c4eb829f0232278437389eb0cce287a152c00d012e18ac3188767002605d4347855f185d097e04880b7001601b400685f70c6a072c318822d026e08a4414837306f61dbc106874f04be3e7428487231709097e0068c3b02f9024605b800b00da178c08b81cb0e6224ec4a188ff12520244498822d0ce204dc49b82d506420a94114882906f61dbc49f820d12ae0d0c49687a1113a097c9a742a5849e09bc1338273125a34ac2838952826f0ccc9f182288123250c47f84991252002c03685e301221d6c496872305ae2fc409b425b85620acc661413783960c9412d809101e231fc09b8c8282f3072c005806d042208b40bc89b3125a268c483837f12ba01540488c8882f3002c036872302c7098467c41038c560034318868d083a1a443b782290d02447408192f2816f0d2c05b830f001a17dc04b8561062612ac17c82a502c6051431880110c46129420981170c6a1cc40bc93450eaa1d5ca0d80dd166e1e3c37d85330fd105e600585f7012e158418984a50956188c31a862b03960044318837306fa0dec0db82d301ba48b41ec822d01361ae40bc83310dde0b04564844a82f30bfc116809b0b761d944b6817914990d2e1878097032d02de18782f9054a00340b18145012e18d431580b70e7e1bbc0cb8097223a057e25f9234816f0c3c17c82a5001a17dc04b8561062612942558623022e18d431586310e1a02dc3a2834b0d22057c1bb837d21ea1bc425f911107be50b21a5c097001a188c2fb80b7061e0cec114837705710c3e00686310022025c2fb856106261294255800b0c5602ac1878d0b0d190c5612b826312150c3e0058011001a17dc04b85610626129405680ab0672188c18742f982c618c40088097001a188c2fb85610626129420984ab00160be405580ad06720c1c187c511057208aa183c13d001a17dc04b86350c62107411292c31f3a0d6c299952485f304f400680970bee158418984a509560be420e872e85f3) (ReplayFast.packedGroup 6 0x1fb43b18e0c849f002c03783e50c26121c1e683c900d60124621853d253a04a437a830901561f4437283d3121502ae478880b1896291c548824b08b902760068097001600442fa8313094a06640554057802e004406c800d012e002c31185f300de0c4c074849d013a093c15484fb1216015c4fb424f801618ac1d781cb19f2098409e816f038e266c4908a7d14da2ad454b85e7157e1e7c2a983b51155071e332854714e5027604b800d0be60c4c24380e90c46005c00880d90c621cfc3ce8c3b1c5a1bd413c824d09f60ed4502890b13ee281c02b82e50ab20272076c1630676111c053808b120e03b413381c7045503b64e2849b04c6005c4c08731134a02f407687d111e2202c12787410e7e26bc4e185db02fe3d6a127d3711896272a0e3c163088e271448380171302029c045800d012e072c00886710ece071c4d281ef048e0dd405a80db0e5e31a4311837e838f27144838097017a31a42d286a31376188c12f837e82c7029c0458017012e002c0e580110e6207c41898163094e4c4c25084ab0156036c19c822b0ce2091c0e383750a26509c0b9830b1302241c4d289c9136e26bc12a80bd063a3d020e3c1630016029c008809703e20c4c25380ab0672072c00b84a101b64c4c11582470ce2022c3989051041e509c0b98981120e26944e489b7134e095405e83231e8105ce0e5801101b6091c074826d02e5058e04b81f10626029c00b800d0c6a072c008863102c614440e381b9093a036ca2a824f18760de43a7424f893a072c16b826f0a26083a0e3c0a703e2058c28880970626121c0458017001a002c008873101560ce4115824f070209bc1338229187641440e342298c6a18c496a874e838f08a400880d90c6a18ac37782dd05be0bec0e38a7f142e198c17c42fb95d2266c5588921144e2acc0dd835105ca03b41918c2c838f18d431586ef038e28ac51486730cc639120e3c2f90cc6248c0e38ab685f338446e882911c910b7e4f88a051412242c0e389fa85bb18d431586ef012e092c09b826d09f6188c4f88a05141227ec50389f704c216dc3398540826f025c0398623026d08a64c08907134a27244db89c5134e02f40e3c3230ce63d020b1c62b0c62071c346412f801600342b2806d0ac6058a053c0a7045a1a2c0dc800d001604bc16e8b4f296a08a216ec12f014e08b434581b903e2005c00680970c6a002c31580110c620b7424e8273080a1d343aa835d0f3a07bc06c82c0825f484409742dd8396004400b80db048e029c116868b03721a1c00682d7027a158c39780130dce04ba0dcc00d0ac206e216bc2af00e50b0624e84830573148c18942af801601bc00880d904da09e44d289c50d4626ea139d17908a104be11680a70d1607c4139812e84f309840484273914e029a0f8c00d0c6a18c42f58852825f04bc0f880a7045a1a2c0dc800b045209cc03780970626110421882790c7620a213cc00d0c6a18c43aa874f0c6605b40b383750a661e72139c1cb05ee09bc1074229845a029c34580970c6a18c413884a9105208a20f8c0a7045a1a2c09781b9012e18d4005863103e201b403884a9112e08a651d831283e3029c116868b03721a1c00b800d012e18d400a8631169e058c09e872f0e5a28cc00987070e060f0c0a6874d097e2ffa0b1c17d02c506e600680970c6a18c425293f910a60c4a0b1c1cb042206e42ae8162825f00342af81158aca4472053c22d001a025c31a8631014e111c139811510524ce41b9837b066628ec0f7812f095e4f0c18985650ac212da097c6310c6a1d3c3aa8a3b002e003404b801101b204bc209850d0626120c291879c825f003404b859d27621e742998103a51a4472053c22d001a18d431586310d1a0cec1148377014e17ac2fa9340817f092c4c98919017a27f2053c22d0c6218ac346833b001a025c05383130aca15840ce8102814f08b420e86310c561a3419d82290d0209bc1c0824f06ee005c1ec8011014e03643388097090e18741bc819d017e04bc0b9823b04f207c4482890b124224340dd834709f61e9415c41f1802e092c338800d012e07040f88347017a258c4f88a0513fa0c8416e862315a219944fb41f1802e003404b87311336261c4c987a50c460b040f88fe7131109e615781c104f2266c4c289870f4a13ec1a282b985ba0c5c8f986b4855f24140b8890284f305c46a0423b9316244405e89f482e70aa464c412f9302241c4d289b7138a269c4d7895d017a0c5c0b885b901264e9a05fc61d002e004406c800d012e002c318806f07ca188c1f484130e5e04bc4c08907137626bc4ae80bf02e22c42097c6310022104c00b80d9001a04bc39f879d0e120c2438c9061047605cc136c24b040b13ec4fe41738c62004420981730a9e081469a41738d462c440b989628477004406c81cb026e092ca51412f802e004406c83cd026e092c5888e511c6e388c6ea812f1a71054e1258e4706d637b209bc1cb1436153c6228ff681d3072c074411780220364005806f0e5e01cc9b88261012213ec4f889f71216015c693409185523282039c00b00de072c03982610dba3fda039c01101b2260448389a506fe215200bc23b0122003400b8073026e18c4008800b012e17dc0a984a908264f940db93b1028a0dcc1ba819705364472039c017026e299c048800d0bee025c005801104da))) (q (ReplayFast.packedGroup 6 0x18c17880ed026e1e04348809f09524bcc1624137802e003402b80a1012e029c05f8107022a029413a862b0396083c17880ed0422018c1e186350c621a3c3aa81fd012e041c1e1813724720ada09bc097095204040ce8136814b03cc05580a5053e03b208ac097001a02840538017017e041c1e1801101be015c31a862b0c620dcc1be837b022a0cdc19a868f0eaa1d3c61d83f5015604dc254862f0aca2fd209bc00b002202c486284fb139a27f42328d88822b025c00680a1014e005c05f810701e6015c076825f06f60df41fa80ab0149041e2b084ad0625029e00686350c6217ac8e440a5814a13ec86240a593ea39c413e8fb68143004400b80df00ae0034005862b0c62028405280a7020e0f34348835d0e8230ec185837d06f60cac19780b1022a4a6c1fa80ab1bfa03b427d90231ce23fd208ac00b002202c406f80bf013634ba083c01101be002c0e58299016231d405f809b1a59029e050800d0c2617d40f883cd06622742052c0a1001a025c05285f503e20f3419886830f0102960508017001a025c05283130abe1594053830b06ea309407ec1992239029e195832f2239029625484a5094e0f341ae8c3b06160abc1be80fc8143004400b80df001a18d400a86310142029456084170b2e1d2c053862f095202fc70040a78ac61594386814d264d02960508419014a0f0c008801701be003404b800b0c56029c05f84a9020e07c418982730abe1594051856304d64472083c01101be0f0c08a80a7017e072c09b809706621e04185837506ee3094076810725f2042a09bcf910caa3f5a083c291229645a48c0802f249903b64f88a1b018a261a053c1cb294102860528011002e037c02b8097001618ac31880a701da1e043488107016231d405041078c5618c404b87810d220c2c1bb80110016067497880ac81db004400b80df014a18c420983c3014e0c2c1ba8c2506ba015c00680970c6a07c43a6859d276248f40058015002202c40818d7b029a14cc04d8713258631d40558328814f015c00b800d002a002c31580110c620df41bd833106560cbc34a80b11af6026c0858c75020e18740538103029a018c225872f04c24312053c61d0c56002c1d7809709fd029602b8017014e0df4198832f03720292053c00d002e015c185837506ee30942b0801101be140404b86310332029420c84a527f249641898e2d1fde029c05f810d00ca4472053cdc31c6e235c71f40a58022037c00580b12536028605f809b1a71015e00b800d012e18d40088631014e015c13880a5014203b43118561095a0c4c2f585f503e21d5c223833b18c60c2c20e837506b2483406f810d00ca447400a8097246a19448b240f3931228dc06289f281db029c02b80a504e2003404b800b0c560ebc0768101026e03cc25b807106f60bc4115817702fa30ca0bbc00b01da03cc03884b7014e015c05082f1223903ce0538057014202940768101026e03cc00680970aca1e0c18985f30bea07c48498447079a02ac8624137801a025c09e856327aa12dc189853925190456706823713f903b6053805701da424c07b80a1001a025c31a863103de0dd4288835906ce2b0c3b38757241a17ac91c8115062503b600580a700ae029431583af04e2005c0e5813707e60434076875b09460f0c0b189f7140a26945c1866515b61b1c67c416389f603a40a9c9bb018a260209bc0a700ae02840528017001a025c00882bb01be17cc189855f0ac6159488e826b053e3f84223841c81db002c052862b075e028413881cb07e604342518d7d0786528404e89f713fa378c3ad89a5012207dc55f409d8786326404e8df707a237d204eca6d0d46298a02bc017001a002c02b861d0ac615942b0806d013a004411980d9039608440bb807380e602ac27d8dfc813b003402b85610aca158c30e809d001601b40e581170aba03b46724117801601b43ad409d801a027402b40ed8152099c36080ab84c20dfa054c9f7140e199c4d2409d8ac2002c2b286110c5618748bc8563001601b40e58211001601b42ae8cf9198e33c40fa8b9d18120dfa02bc1630676111c053808b002e003404b863503960044398805704de084410782eb045601241ba813d0a260bc4338868b0792188c06d936928aa02fc04e870d0bea1d0439f8313090e0f9438c826d20c20c542d280a90d4608d44c2817f13e902a64c98a4f02fe0a5204ec1cb013a4c641e6409da94e37b202bc1630676111c053808b001a025c31a800b039618c4076805706ea144433887670d161cbc906809d0c4617cc037826101560d641af824706ce1d5ca0280b5114202a4413853d1a4e12fc21686c504fa31a452b40ab801601bc07483750e5e098400b81cb0022036408b827919f21d041b184fb047610b44f9827d13e1027600b800d0016072c00880db02e6091c037809d079a054c09b405781da058c19d8447014e005c0068635001618c40f7805702e601bc04e80ab27f24d02055c1ef02c6111c0768057014e0cec00b8173001601bc04e800d012e18d431880ab062617ac1bc8756815718c400884130016029c0f78163088e0cec037806b013a0f341e48049002e0364045800d03961cc424383e907ca093c154929d17620c2420e822b07024a3409480ab0fa21b9448587ed121e075c1258de28553002c0088635002a2e34269426d921a) (q (ReplayFast.packedGroup 6 0x8cc15d9325094e129425481bb151502be0288057054a025c18980f1002e003431a80150c56072c0088631158238b409784a710121294254842f13362a2c1e1853d0a7e1bd409480af0a262ad4107870327c64442097c2330576025c005862b002218c42098623094612841d780ad133627a44908a7d017a0254070842481e3014402b8017001a025c00a80110c62051c0788ac11c5a165c18982a5025e0b4c502412f812e0c4c00886311c5a2734005812f13fa202425189fb121602b433b809504b104be04b8313130a002c0e580110c62116c20984a509520f0c48580bf0a7e04a4108804900da398c94e87d113e6202c22e40f1802e051c4c28057139a0144006873102d6184c2e985f30bd617d44fe813914160d542158a05079a0974246878b11f21f0c34b80f1279619dc4fd40f183960844024806303e2184c0288769011603c44858275041e0dd4097416b80ae051c4e68051002e025c18982a5057605ac25684a9095e128c4fd8a0513fa0f0c33b81fd82f207f48b3846322ad07f6232846122fd05ae15d816b264a12944fe81bb817e0f0c0bccdf71c02117c6fc416b92162734005862b0396004405689fb012a35ec0af83af07d208420afc09503960c041434147839609a41228375041d045601594fe81eb06ec0df892a814b1d044d7409b83960c143be812b085a25544a182b5056205aa031c1f10662029a028c00d0c6a18c402880632866026c1ba82ed01ea0294114874d24724472052c0f501360e041ba805105da0bac1bd800d00c64c4402b80970c5618c43c080a523fe072c1228057002e003404b800b0c560044318811501be239ca1a812f8616029a08ac0970016072c31185f300e22fd4189810f087e020c23d908f059d029604d837b012e1e0407a838103960dd4122805105da0bac006943300c6015c00b800b00d6045434180a50c4617cc0978312814b004406c80bf079a05cc0528dd51ca20a444d3411581360e0407a80570c5618c48ff40f581360e040e58375048a014417682eb06f6018c006931100ae005c04b862b0c623b0415d81470f0203d40af8691095612842ae80bf02e632544d381151349057e34184a5093a0b5a0a3c09b06ea0034028837b28664eba04dc00d00a250cc04d837706fa0c2c0e58051001a50cc04d83770596517429c80970a4e0c4c0a3837d2622015c00b8635001618ac318874f0eae1e0435d80f502be1a44036849d0422123c16b415fa7f212ac348409b813618c431a805106220d5c3ab8063001a169c0af417785260c9a0afd29d012e002c315911d02be05e491c41378bce06aa04dc05100c6003404b81cb06e64e2c16581470a4e14cc09b833d013504de0e5805106e60b2c006938b012e149c299814700c608a404dc4f92239018e0068635039618c434082e90ef2212c14e8709066e1d3a028c057001a002c008863100c617cc0bb8051015a02c4251809b0902105400685f3012e0664685837310b608a204dc00d00c617cc04b800b00ae00440bb8051015a128c18985650ac602c4311939101360dcc19a833d0eb608a4041879c81fb072c02c89b915ee347a068c015029a261c5068a1d126e04ac410409b80a2025c0058057002205dc0cc80b080e7072c068824680a3003402b806302ee01cc07e94150136002c04b86230c560ebc2f98631053e30cc88e85650626014425080eb143a1a446358301142d03f60398097001a018c0bb85f300ae005c07e862b0c62128c25082bb01361a446bd80e1139a28144fd8677087a04da070c4fb1a5d01ce0e5807301c208420f7c1cb04d2445410641b9843e43320cec983017a24220bec09508fd0386039800b012e0034031862301c2128c03682f70396067410740e18be6188c189856500da09d4a0a817d07e901ce00680630be6025c311800b00e601bca1a84a3186d01ce00681b92806025c006806303de05dc3118057002e18ac008863103fa08d406c80e1066a0cf42a1869525c201ca11ac17700c6015c04b86350c56072c31893e9048a1a441b98781158507f604b819c83ef17cc189852308f507be251810f033b0df40ce41b9812e05f61bd819c82ef025c0be819702fa005400b800d00c617cc04b849d062615940a685630abe188c00580a300da05dc301875b0aba020c66a8987141a269c49b812b15d905de00b81cb00220dd41c0838302ed05f6006809700c617cc24e80fd81fa0c4a0bbc00d0be6025c31a93250582101421f8af481fb157c2b2829f2239018e02b8017001a025c31a862b039600443188063048e123c06d837306ea0d641b38ac3053a029c3ab878101ea0c4c91c856501f903d625780f4822b08dc1488e02814b372c11b8e7113e1018e00b8063014a213405f40a58022005c06f8e010143193c88340638142004400b80df00ae018c05281b902fa380408a817713fa28dc13e91071436075c17889ba8373004400b80df1be505f60508063014a004400b80df00ae380408a8177132628dc13e8db9143605c414e833512dd05de574817713362ac44f48a41140a06ec2f2834d05b60c641288371220e204c15881aa82ef1a8c4f9827d026f0a7c4f8411594ae27d43518a4e814b004400b80df001a04f47ce809f879a3802031c00d04be045404b800d0142029c00b80bf020e015c31581cb0c62029413a8211041e) (ReplayFast.packedGroup 6 0x29c22489d7126250cc0a680fc814f094c00680630ac61584055800b0aca184404b94350c5618748bc80ad15b6029c5ce40ad801a018c2b18ae9002e159407a80510c6a18ac2af86ed0ac21524368898f14da29bc4a183510d420b9c38e8a7311aa1d0495983191491029e0e58adb0d8e2e0a04ec00d00c6158c30885610016159400b8097014e02b404e943502c6281c49a89f704f6269204ec00d002e015c03180510c220a942b1862b0c6a157c378809d03960bc43f340ad814e02d484940a7801a005c02b806300a2184415285630c5618d42af86f1013a158430e85650016025c053943505e212da053c1cb0022084405380df26ba02ac1e18657220d029e0e5821107e602ac6fe409d8ac2002c2b281cb0022036c03682110aba027405f8c98813b072c2b0856304221874048d35d00cb02ac67c4063802e072c03180b50122019404e84af013f091c05f409d80a2015c04e817500ca024403180b5002e025c18980a7013e350c05f409f839603c204ec06500a2003404b84a70c5e0c4c2fa81390d7901960488063016a0274057805100ae005c0068097039600443188731013e0c4c2f585f503e238b409c8247134a27344c289fd140a02fc1e68a0b104a123462588f90d2e46d435a86b713ee19dc33189fb01d2281c9348065027a4f54383816f07ee0804081409f8122184c076409180c602d404e80af00a2015c00680970016072c00886230be60c4c15284a309421274056806f048e26944e689fb140a242c33b80950b5d018e04e80af00a2015c006809700c6188c2f98313054a128400584a300de072c04f8247134a28144fb86650121027e005862b093a0ebc25084a300de025c23788a1013e268c4eb86051211027e005806f002202b46c480f7013e27144d98907136e181c1ea809518d1027e005862b075e16bc8be809e81ef002c31583af00de004405682e3013e086433b8920813f002c31583af0c6a18c453086051229018e00b800d0022018c07685f5014e027c06f8359091d027e0e58247013d03b604e80af00a2015c00b800d012e002c0e5801106260a9407684a5095201bc06d8173048e2692076c01101da037c06d8b8101f2123c07d80f706ce041c4d1830d01d1041e005862b075e18c40088413020e26ec5458a750cee45f42d741078c56002c1d78107136e29f4541810d8d3e03a2083cd89020e143c33b830114da109c56d4107a2fa1c9a076c6310022104c04b81cb048e27344fe89fb140a19dc0fe875307860f9408380ec80c70274057805100ae005c04b800b0c56072c008863100c60c4c15284af048612ac25380db075e104c12380ec80c7014400686130bd617d40538063027223a43614105827a4f52078c35928e903b60058011015a26944e689fb0432242a04ec0f101da003404b809d062617ac2fa80510272004400b823301be380435e83cc813b004400b823301e2037c0768dc9015e014402b800b0c260a9404e84a7094a12a41e1806f02e6268c4dd89c502be05e43518dbd1a710276005862b039600443188413020a02b408084ad095e0f0c1d7809d294104166e4957d028d03c60768233015e014402b8017001a025c00a800b0c56004431185f306260a9415d84a30942127405683af1bfa05ac0558ac1025e11b429e87031c02071c9b840ed82fa13ec057805100ae005c04b800b002203b418982a501e2128c24e80ad033a06e46bd40f1a20e05f427d815303ea4312076d10702fa13ec119805100ae005c00685f30bd617d4053813902a6075c0f980f319f603b44c180c513bd03b605f81b91af6073407680ff109502be0288017001a18dc31a862b002218c40788233015e184c2f985eb0bea037c09c842b079a380405f8275021a019c1e18bf7214102be0788233002e003404b80110c620c4c15d80af020a38b42ba81a70d3a38020d3c01500222b04028800d0a02002c31584fb02fa441c79f90bb008201f49258027005e35ec3fa909082fb13ec7d34105802e03c4119809706260aec0288057054a0034005862b0022041431184a3093a02b41d7816b033a13ec6bd81b91f4d05ae6e4814701c2057c4ed81a70846109c70d415f843e37fa082c0af002e03c4119809706260aec0288057054a00340058011020a0f2408384a5017e02b46e4814701c21a8c4ef87ed012a29d20a3ce4f1c6e42146bd4105815e005c0788233012e0c4c15d805100ae0a941e18147020a07f433b8179046602fc06284a91321041600b805700a203c404b8313054a02bc0a38233020a02fc27d84a914ea19dc8664105802e015c02880f1012e0c4c15280af028e08cc15d8105095229d433b8dfe820b005c0788097062600340288057054a02bc0a3815f0d5612c408280970396144c0ec820e82bf0f0c12b87a50466025c18982bb001618ac0e583af095202fc62f82110a2605e4024806d041e264c48c8e63253a4f8c1a887c3146e286c16a831f0f5d051e1e182330576072c4c189df018a1a8ca4f8de2815f005c0788233012e0c4c15d805100ae0a94006800b0c560044057814702be039425084af075e0f0c05f80ad1b9205ac4ed81a7084a03848428df882d705e453a817d1231057e11982bb012e002c3158011133627a453e816b0c46128c1d780ad1242057c04a8d7a82d7072c54580c502f20f0c1f28210828f))))) (q (q (q (ReplayFast.packedGroup 6 0x54f40a4813f052205e498486dd1a4a0084a664137826e50ba0a4c4fd234104de09f814925ba140409b41499102222c40b883928c2076c95f41378056558409f8291026e05e4a548625001e0614a91819d28c20ef42ba81f3029245545aa8d8a829305e4312800f078a4c241d084151a3904fe0bc863f027e418c0bc863f0c9e467a09fc1790c7e1924ad04137826e192407c413782f218f486140f9aaa2015e0bc863d00ae5642058c07f011b00dc0f8405782f218fc14f86270c4a0024147805702e603e40888e17026e083c04683a107860f14a0889d90be614940a486430626172c2e6874d05422c8479d408d851e00ac0bc863f29822314445863d03360a7c0df813f02de023432180b0827f0a3c01581790c7e5304462888b0c7a066c356813f016305e431f8009001e085c10f80b11b2e08a46c7408d82f218fc31e86270c4a00240e9808d15e6206c3c082a3106a171c0f493bb05060eb417e83e321ea08061ba8214837f0a3c01581790c7e5304445820f053e342c0b786ad037e2f0433b813e837f05e431f829f0c7a4c2c9d5416f851e00ac0bc863f2982222c5df8bd90cf2190c09fc64b03a63dcc8d28185231503e60b98057040205e41f083e302ce0e941d0863d03360a3c31f829f001e044c0b781bf0d5a04fc5dd8b0f0cee19cc07c8bd106761e043bd858f27be05a45e68bc507f63b5c0ac8d1c827f05e431f829f051e18f40cd83a5037e0e8410c8119161604fc3398b410f021dec2c781690d362c3210cc1790c7e0a7c147863d03360e940df83a1167219dc33980f916820cec3c0877b0b1e05a434d8b3a837f2f3c59f8119162505be0bc863d009a342c0b78bcf17b22efc58985b30f4219e40df8557172e0ce41188199032a304c56c808b02d22f4c24a8219178d05be0bc863d009a189c3d286b10d5e08d433993ab17762c2c19c82310b6606fc2ab8199032a304c56b808b099a05a45de816f17724f942eb926716c108d63d28d0b17a22f0458a86770b6206fc2ab8b9b067206640ca8c13011605a45ea8bc90433175ca8d91f8840305cc02b83c509fa413a0cdd3e7283e0f0a0b9c057295249e202bd4a9214205cc02b9573215e020479f405782e6015c0948e0100fa01fc03b811302f218940048f6b1a9210e49c38b9108e650fc4a283ad0b1a131c1f0949080af0a3c01581790c7e015c72882191c8e36cc71f8e17298213847258e5280af05e431f807d00fe0ff47b5805703363de20b9c1790c7e43540bc863f053e0a3c01594c1111623140b982a7041e50a41148875001207c4100803919f60f8c98483c3046a0eb426090ba846b116c20c83ff215d080610c82008453138496e86db0a020f141d083a527510866259931e84033b8c8c38e172b5505ce10c820103e205cc752803f1c01066e0bc8625001e548c96e85750a0210541d083c482e70a3c01594c1118a52a409481731ec63dc41fe8e1709c24adc7bd41738432066c0b94219a95255cc850420f851e00ac0f581e7054646720b9d4a902e642820cdc111051e00aca6088c5111605e431f829f0c7a52a4004941f28a6083c307861108e613e40cd915c841f05e431e941f02220a3c01594c1118a222c241943f1c2e066c986420182f218fc86a41fd878617cc09b848083e300ac91841d98c8a42520ebc64f1f0d073600287b9102e52ba0e3c831050106ee3218ec682f301340bc8643212106e63219134834f193c6f0412f825e20ec40e419d8b06548a0cdc02b09c2061436d8bcf0cea074a0c2c81b106a20743f084e115e2049a0bcc04d211905d67e686431f9105ce1e18625001e0f1c20b93f9082505be00783c72b4a231a0b5cacd25ca2b4c0298b0282c742646fa415d8b1a0c4a0a9c291025d051e2fd8124827f19dc339808d162904e6019930907c604dc40383c2826f514c3a941338bb21c42097c1ff00420742083c1bf027d040e088819a81fb0b649cb40f781ee166a01ec56d0899008e011803c81f32bfc57240f782522ed2078c081030903b61aa8136815f13bc1ed40ad86c21622054c6cf0b9d029e2b4872a814b00bc1cd409d806a432a04dc6cd112102462df8808810b04448df4003800604ca033c4ad00ce4652031d42903cd016611e838d003201b4042936280af222c41c8881102e1ffc78940518012003c06f80db00a2130c9a94051801e2e049aa40178bda4ca2006c017013a014400680630ac6015c30882a50ac218742b280910f1a1d6c2ae80588123002c039806c80b31d6c048401780a218d400680630ac618ac2af86ed0ed61bc430885610aca005c14d89f7126a025c00582f1286a2694054805919f1005e0288635001a018c2b1862b0abe15943788561002e0bc413b4017802e003403185650ac2158c3088057012e002c0e59435014a148c292865d059e029c055809b130224b44d5812b1d41026e0318cf904a200342b085650ac6005c074809b00b202b204dc1cb059e24ac04d893a814f018c02b861100a20a9430e86bc814b003403185630c56158400b856501ea014431a855f0dda015c30882a50a92187436886bd15d202ac0538981134626cc4e3892d138a0d4412882e70e3a125c46a82ab25664dc418c80a4814f005400880630c3a184404e847b158200342b185610c56014402b82a50d7a02ac0058565012e50d48bc801702ba) (ReplayFast.packedGroup 6 0x280a098c635002a2d8c9f284d4813f01c400685a3220e026410a93e503620d841b280bf12a228fc54f8131013d026600685a305420264085ca55017f00340518f3d1e89028e45c800d1aa9026600685a30eee026418190b521823aac70385830342266204cd107001a168c3bb81cb1e723d1472c8f371b7216041588a89133228fc062945d013101c68838071001a004431880a3119a005420b80970b3e17c40a78777022e06f2038c071001a004431880a3119a005420b80970b3e17c40a783c70bde184430984130c6a072c167945d0e16555418a83cd1c0202fc0858439143106f600680110c6223341e381cb048e027e00682a11d4a2ddc4fe89f5055211946d34071801a004431880a3119a005420b80970b3e17c40a785ef0eee18d40e58071013e06f412383cd1c02441c38b871101e6045c1598efa837b004431884130016027c0368417012e0034051859f0c2601c413a810b087e1af208bd15b05620b8458b40b78eee072c4f18e431c4a20cc6da409f8eb601c600680110c62028c4668015082e025c2cf85f1029e17bc3088613082618d400581cb00e2027c08483f3056e2fd421c838128ba1c4439680b6813f15740058071001a004431880a3119a005420b80970b3e17c40a783c70aea072c08b8213037a027c56741bd8eee00340e58f2b1a1e337465681c91a21045e3188011082e17c42f7861303961af412383cd017e328a051c6310022105c209800d0542025c00581cb0b26028c189826b245612a41e1806d022e15745ce8f2b03e626ba051c6310022105c2c982f70366400430e8413001a18d400a862b014613a426885630de21bb49f1833728320a6c9b4868305e246dc08582d6814740041e1800d0c62004420b859305ee046c154861d0eee18d400a800b03960a7c05184d1230a15a413e81bd059e5174385836305920bac0388bf50aba33520ded00b146d028e14f86310022105c2c982f720021874209800d012e002c31581cb097e147c2b19179059e44740cb8c13087e028c1b9837d0fa601b43cc86c3016d046e80083c30c62004420b800d054200540058a4926fa293c18e829f037a28441db8a53097e046c528431d801a0a8431a80150c5613a42688a510ac61bb46858119823225a218cc01117290c5e11689d4862b0fb421b9212861f2a9c1db8a72861b0044318849f049d0c2e4fe8a01076e27da184c635002a0044318860909a90c1e5058a030e7227d2182c00d012e17b42d04301949e2a4439a8a8e85ff025c005862b07620ecc2b08b7885f7195415441bd853e003415082a9037a284217cc35f091d0bde31a801525121484176c125029d099e68a86431a25091638593d70e2108ae133824506e608aa16ac53102220b52143c16d02ce0bb414342e580664a1c20483e3261218ac022846d253a0162171c53b02a90b7e181828285bb127c5a2417988de05e2138cdf90472405212cc27104b10b6e80b82391bf50a1e08891ea84bb13ac0ae8313082a097400784d484871b34121427189ce0f841388b350755096616d8b91050e0574239825885b7064c312862d25de139c27583c507be3bf418942d5a8460552169c6cd093a49dc2668045073e2532166c11128410b1694a938e857316fc2e284ce856f12a4a6740cd819a4d62157c78511c10aae3c2830311c10aa683b90a71e690a9e27786c909990a9626a84cf0d9236ea14ec03320250a66366894123710a56239924704a1064e14a85290a3a09ac23683bf083e05740c942958ea614a428e826b083e05740b2428797220574207409d813a00d4467427b808a1322057c63f0d923c3c2e585c1015d09e61ef83ab093a1d4a13bd31514964bda139c535057109c60048045076109be13584eb13522c041d7410f918e043c9a98377267509ae21a8bf283370944335819b04d6104a136c66b087610c43178e2c84d711b40ae4261a1de1e14874425f8a5e292a12ec5eb0be6103a12cc1690625095e2928312844f21d411341f3936a2c6c0f981ff2069094e8a48649207905762c9815c84a310ec218831283e707cc58d415f9a5e057c6e4424fa92a159c189424b90ca0292121c5d90e1508de1ba81b6846b01142978600846300c446742298f661ef440f822790ca4d2a10fc35908520c2a103c5650c5d015e1bb8056813b0114004800f087247a404e8207251e4a1ca1e83df08ea11cc3e68312840f01145f5840b040d066e592841508760c4a0bcc47706250566274851f0999013610c80450012003c1e18eff27e60c4c5828410808b01147d18159009a011432186452a8e39ec70b900682df1924734404d809a01147cc414987c214741e2404da95201340a44159a952052602294d6809b013432180451f4501360228ff72aa605e431f8045200a18f40cd8129009a189c10c95311fda0a7c29783c516ea4c2414983a1074a334c0b384cd02b24a541138b0b162619cc58a404d82f218f4022804d1ffe497202bc2752645011602b9578807700ec0228148807705bc6d2803b192105be020803f02dd08661f09532842b4f940d985fb078d083e17b941c837f0674887858721f506762c18585220906160f594e929b60ddc16641738852536a09bc037039903e63228cfc80af015c07c8649026d05be01b8ca6829300fc01c8c96827f0f8c929413781f204dc158864f0ca6)) (q (ReplayFast.packedGroup 6 0xd84126820d08ae157439680648047024ca0d863500e217ec0d98145015a1c449ac80230eee441c6dc8f4305660af44f94093804601c404990931b7202642369538813300347a291070542025c008863101c202648f28f3f04720c1a04cd1070aca15bc1e286551e69024e00682a100e20c140498a552126008c6dc80bf0476026425180ea8127424c038830500461ddc0068635001618ac883809301d6128c24f849d075e3cac0518f371e0e0a3c570802f077206c49ce82fa814701c41828db9017e266450180bd123d024e8838071060a02640f98db9017e08e450140238eee01c400682a1012e441c0498023060a03040518a55060642d470390c10082057c07585fb05de25dc91f828f0189057e00682a114aa002c315849f093a29ac1d78a7b1e560e541c9888681d7025c189847d0aca15bc1e240238126441c3bb8071001a025c005862b002218c404f80e1082a106407583031c0e430403e815f062615942b5856f078a0ec41548f2b1066008c0d8816119fd057e0068e0700e2072c2fd824703e613ec15b898481d701c4049809f01c2441c00682a10396295412389f501d616141c390d881d7072c16d90ba81c317b4098409f801a025c00886310c26167c592409380e21ddc00682a1012e18d400a928901320c4c04f85a101d611b40af89f501260a3c0be8dc8812701c4075849d0946003415080971222293450889f5247e25a46be809301c235ea0afd107001a0bea04fc071012e18d400a928901320c4c24e800d054200443188b2509a6027c17780c10efe03143d4923f05e62d44286896912c23fac6a940c59422261c0bf8a2481831ddc00682a10db23eb47cf858714a9026631a801527f901c63bb800d012e0304062809900e21b640af82f7132605c44b7923f051e286a038c09903320314038800d0352168c05f8a88835300347a28f070eee0a8431a80151fde0a3c50d87a912720c0429691b0813303040068099055203143bb81a91b72118479b41a9801a0c0c85a84611c0d02660cc80c51fca0f1c2fb85370131066606280c10eee00340cc8205060642d40d48e06840b066406280c11b723cdc0d4c46303e5066604b800d018a168454480bf012e003406285a102be2a2406087770c6a005426984d51e8a003400a800b00221ce439b8a91151e4f1c3d48a3904fa286a0afca89018a0304038817f017e027c4c940c5818a03043bb800d212627f40f984fb01e709d470340c58c62004420b8413018201c400680c5040e04c41e386110bde0aa484981f3079a03cc005801107da084c9f340f3861e1aa418540c58c62004420980c1001a072c21984a7086212941e182a9048e031411680c1139a07cc232815e818b08b406081f308ca1a8c0af89e8818301c400682a1002218c452780c50826105c84989f501e6066409884330862030418b4199801a0a8452780c5002218c420b909313ea005400585ef0be21db41b6898c8263003404b8635002a167c94483128183085c1e380110c62104c21984a908621294060846881e70044103856504da10cc254822d12222754060c0c102bd031684980f3012e00342d085ef00e208140d4801500220a840058131131a293c0e589f50eda0314a5040f3802a004400682a1001604c44c68a4f00e2025c52a81990aca03cc2fa93c70626424c4fa80c50f2a1e6c381837506ee09c41fd8a4d094e12a425283f505ad09c60e582711c6d03ce00682a1002a00440058131131a072c12380f2814f00341508a550eee18d400a81cb0f1647dc39986f505661be452d8f2114b2029c2694199801a0a8400a863509aa042a098c00d05420bdc52a8071017e027e31a80150262051426a4071801a0a8400a800b002201c404f82f105c2424c0cc8a4f131a1db417b8a5521b242bc2c38f3e85ef003404b85f10b410666038819903e50b8600680152836053c9e3814c83331ddc006910705c20c0c85a8e07070e0662178c09f00e21ddc0068015033e053c0a68205278e424c07981f3056e0c0c170cf371b7213ec0cc42b7a20e00347a2838702fe280a0ccc46313f903ce00682a1149e27d43b6836c813f01c400682a1002a002c008809f026203cc9be8a4f131a066452a820514a604b484989f5018a369a0ccc01500220034150813100162634527819913ea03147038db90b0e37e20ccc575002a004400682a10262002c4c6809703961f4c0de8a2f025606643bb80150396397c07b8da108c249dc72e419985de06644b44117801a3a7472c85871d5503ce04f813100e21ddc0068015022e15d40d880f3037a441c1588a37131205fc79b8db91e8a118439c82a9148e3f9493b83c0837b072c0de40f38362005431a857509aa04c43bb800d220e0ac415b83030e7236e407993c714160af627d8f3e856f06c43bb9107056215d4098800d002a072c85a8e071e8a03cc0bf82cf132649dc23082a883631ddc0068e5906063aaa08bc09f026201c408b8da7036208145448999212603145014205801a025c57e41b19b4e00340e583c70552091c75284650409045e04f813100e21ddc0068097039606c42d085eb220e045ca2e9555039207cc1c3823904eb0c0c6dc41f38eee003479f830321b1072618d8a00837b5174aaa41b1813e04c40068635002a072c26a8a8912a226640958a3f28ba4f1caaa8aaf057a) (q (ReplayFast.packedGroup 6 0x23c444687890a2e12cc2bb859f14a9020e032800d0542011c5298023016a00540058011131a1784041940114ba0d54076881311f6022c37a80a123ed022e00a81cb25760b3a041c00d0542011c52980150022002c4c685e100ca008c05a863503960d041ba837706c60d7c0d589f50576036440988fb01060b3c0a780e10e26135452a89af011615ac2b7857102c20f146a381a48117008c04b8179017d020e52e8a530bc21bd48fb86a11632295a032c00d0542011c01187770c6a00540949107056228bc032807300e20c149af810a80e7072c16786350b860d84385813d059101c600882f901bd019600682a10eee441c1588a2f0046025c008863100ca01c420b859f0be20be418c40718252072c00682a10eee441c1588a2f059e011c01180970c6a05e48dc813d0ae24e2c1b080c080cb04a40e5800d05421ddc88382b1145e0b3c0238023012e18d400a84d100ca05e42b491b880cb005431a84d50b26008c04b80110c62104c46384a9062604c408d4047801a0a8402389f500ca184c2f985f70bea293c2478a5d06ee01c434f86c114ad01c600682a1008e27d403285f30bee123c1af8a2f06ea17d452e80150022002c4c683550bd629543088631012e38b42e98023016a1ddc0e580a71e4623ec158881301d9019600682a1008e27d4011809729962974032831300e2293c03984af01f6295c0f7869f01d226ba039c00d054201c4527804713ea532c52e8023012e002c00888c701b606b405c81450b5a50d44d7810d14ad01c604b80650626121c00682a1008e27d4a658a5d0f3e008c05a8015001600440bc86230946128424e83490b4229244888a57149a263452a81c104c616ac2f38071127e01cc93292550ab21f4452c880b027a03b4094928c80e7293431581cb0c62022c04a83d904562752038c1c10ab6015430687db1cc5019600682a1008e27d4a658a5d0eee005400581cb002215242b285630ac24df452c8a4905ce01c4517834f00ca020c0398349122201b44c693e900aa084409580ab04b6329a041c00d0542002c00880150aca4df402389f5299629740388a2f069e019431a85630e1a157c04b932709a6046c2d04071801a0a8402389f506be4f24041848e808f008c00682a1012e005400581cb002218c411980472792037c15d80d900e2188c2f985650abe4df4528808306e6028c167908f0a42027c23d40a3808e008c11980112792037c038808306e60034150800b002a15949be855f14a217cc06c82bb012e18c428f81f7013f167c20a92830231020e2b185650be6025c311800b0396027c16782c905d20baca1a8082813f158c2af85650be6025c3118023001a0a8400581cb211e149c29082cb20d20ba4a1a81a5135d01c604b801101be0aec2f9831280cb04a43bb800d0542025c0e585490a4a149c290855f0ac615842cf82ff14b2292452a86f900ca027c0388f5922a2161489f409f9eca45bc2c2915e80e30b641e883cf04b5019607e903b07a24112023c00d054228bc0ef91068047003415080150016072c0088023015a011c9f280a326fa26340328a2f0256091c04f40658146003415080ad037a27d40e582cf00e2025c0238623149217cc032800b0c56004431882c1082a0ebc526859f097e058c1c98a50814702b40d8804700ca01c43bb800d012e072c88382b10146091c0f982390caa27cc15482cf08da09ca051c777001a03ca023c0a3039601c402382470bf602b4011800d0542030404fc4f713e9011e032802300e200341508635002a002c3158011024a03d405b809f09660c242688575002e0c341d780c514a6263452680c1149217842488023001a0a840058011002a4df42a880ad0eee441c74d8da71cb23a64615804700fa0e543dc87b3106e1fdc8ec81870b7230c2062c00d016e2dac15440c1802a002c00880c526f9027e03880b700ca027c24140bd812e18d4005862b0e7a1c3c09e8b9f0e3e0ec425b829f02a2034205bc01500460494056806500e2003415080970c6a002c31581cb002211b41e28c1d06262e7c56384d11fb21e5416782d1016e02f49be915b1d5102f60e58247015a008c0d881f309f60722056c02300e20054060806500e2025c2f980ad08da095a056c02300e217cc0058097015a50d43118065039602f425184a1013e1574299810501cd02f6a628070815b01c42f98023002a02f40a681b706ee0dd404b86232126002c90c806d094602b205ec071012e188c0328023001602f430e84a3094211b404f806d0a6603ac175922d06ee41a2075c00b00da072c2ae936501cf02ac07340bd80e217cc04b80ad83f20c4a032c1cb048e008c0388097002a019488380ad017a03060a3814e817b17cc12b847c815b01940389191001a01c40118065015a02f43bb82b1060a18d400a81cb26be02fc4a88a3f153e0b3c09680c10bf62662062ca53025a2632060c0970c6a11f4139893d0e1502f60388305001a0a840d8811714a902b60388065012717e4240406580ca184c0388305001a0054126809324ee1e52032c07109420194251800d0542028c4fa823b14ba295c3508e008147441c04cc64f03e5024e032802300e2128c005849f00da0c143bb800d054202fc0518a5512a229ac48f805519fd019601180710946002c24f806d094218743098015039606cc0db837506ee) (ReplayFast.packedGroup 6 0xa4495f815323860a8c0f6870f28d640dc4548ce8836f034481c4103800a040cad041378222503c09b41af807e00ec9848e84823b06bc0db8ddf1be21b3404b8da50a5e0f1caae845b023906de0d781b7000506f63de91d310ca15d49a180a4836f1b3404b852f078e116c0db803f1edd06de03f83f90c863c8c8e941af9046000a0bec081203640440be8ddc835b139c137416789ce0972082c6cd02090156015805482c714bc1214103852e541202bc26900ad0146022805081fb040c92440d989d2036207ac4ab06dd00f6308803c80f718fc07e4031810201ea011c0310045002e1c7800a81d7011490440e7a45e059a001c00302c60fe407a81af011603ac7798ffd1c9a039c8d340eb811654640d6845b07861cec1f1889f00fe03ac73b8ffb1ff200fc15a929881d717440da8eef01d632ca0dac03f0399058e0018de920ce058ca078b570cf9000e00183f90a6204440d9c3c716ea0fbc0d8c2a50901000e00181af9d6a4464708911307ba161c7a44003800614bc0d79519248a0c0c98e948480070fe41e283c716ea0f2422d83ef03621b3426684d72a32000c7798ffd1c9a4524aa4824a83630f1c22d9519035e000e0408587060647448e988710ff220d40018283051e39da0d7d1a90c96468a0d6c0810b0e0c0c8e891d310e21fe441a8003050639dc1488eee82c73a3401f81632a31037e06f81ab9bfa00fc75040df9bfa3e8c75090c901be431a0b1c0810b0e06ac181931d02c6474a0d5ce8307ba40ba0d4cddb1bb237541818587055d0696796900c833338247118e25055636a20bfc1dd045105f6aa481dd044d05ae824907282c7118c74840e5848e33740b1816a80c703940314179997603ac7804171a38a3efa0b0c03f1d71057e238875282b70a3c26f8dc482b30204a8c40b59aee02d467c41518b0654620a5c02b23a5051e84481dd2159051688d8095223d01e603c8d7282871d345258754820f0a44083413182623b1209ec86311124e0405284b9097617542d5854d09224e7a07bc38901ed04de367939d0a62165426882ed28422fec1ba8c3e82630a3c1dc40998d960262096c1d9211903068ba80c081430a3c050412b810201f46994127900a02e602280b8824b1a24752411b808a253208cc26b27e6527208bc4e1024d04362929430821701e403e8d2e820f52040e94101a7f60404294851d04a104162958dbb0999040605493fb0d9e166433692770a5209dc2e3875504be1d3207fc1ff039d03f627792d080f701ec69f40fb81160524297873b16ea0914a1b8b4481ef00cc00c40f582924924a078f2f05a903ce01c865e81df1b3c04b40ed806e01fc32f40eb8522008409b40e982022d72073c291072e52c2070c81d106e09fc59540df85220ad403f92b081bb0ad401f92b081b7128c24040d98d9a056438f874281a3022c29786cd02920f145ba83c7048a4a54169816905b9033e0ee806c8017002c13d409d80160272066c00b119d01660058058818b002c13240c1801649f205fc00b280d02f6005823c8173002c32040b780162d0a05ac00b0c3d01860058060815f002c47940ad80161b7a055c00b2401029e00587ba8033002c00c40a3801618e2050c02f2386076c958409f80664c241f194770785022e04580908133002c5b840738a6201ca04bc531273a04442de4095801619a44374091854e220c0a48091078d022e29785290a3a18fc27780af04f20c4a009c6c9002650ec26640738d9204442de91ba80e31d1c385406d8d9a21ea035c22d067d0196005823080ab0a3c3104053a8ca01b2023c49d16a5008e07f820900d500562988111099d0046147947c801b17ac0ad400ba20e0264011800d054200540e5804714a6019402a83c7001600443ca8a5d00a601c451781550dfa1552029c00d0542002c008879514ba011c529805308ce1bf409e82f5145d014e005800d00221e540238055078e0a8452780230396014c0d68073161241ba039ca5d0eda1a7c2d68a5680a7002c00680110f2a0a8402a8a4f00ca3bec0da83650ed90046005805500ca0034150804714a6008c3bb8635002a072c0298a2f0022297437e80730be206bc26a8a5501ee3c0c2c28ee680e70034150804714a601540298a2f0046002c0088a5d0dfa0f1c0328015039605542aa4011801a00442fe879706ce037a005c055008e008c31a80110016014c38885fd0f26123c06f4053804601c40d7807280171bd400682a100aa293c0238023016a18d400a800b039600440458a5d0e221c2c038836100e6050c9be8095019a24042d68911135e01ac52b80530d3e33a466981f50295025600682a1004601540458a5d008e294c52785dd016a025c00889f501ba1db41a991f711f221fc2358a49095a15b4189408b801a00443cd94cb144501560238023001a025c31a801500aa45948dc871118ba17e4a008b9f06d20f1415d83130ae215a426880bc810717e43ca405580ca0034150804714a6008c3bb80150016072c008808301ae033c1b0807313ea2444a00814304aa29749be879f06a601541659069027a0ba44d7806b14b2119c508805324ea0a2c66b4055801a0a840238a530016004400a808300e6050c9be85510046035c4fa8361280229741a985df019e244412a85fb00ca02d404b86350dea46e45cf8a490932015407787d1020e)))) (q (q (ReplayFast.packedGroup 6 0xa84a8c804500460004002852f0d9a3f6439d83c516ea4e1403193bf007a50dc1e483ef0cde024c6028245032e114426686e30dce135c3498b21042e08bc0f688b7051e438a002c11100023a7400080b322025464095802900a60f1c22d803f0dd2001411988170cb5008e001811100023a7400f82a10006044402295190002014c1e283c716ea0f2422d943709020fbc30880250d9a3f640828133270a133460293bf0dce1c8437182c30cde135c0118311044a0cfc0c58f9f007600ac719803f034255240c18865014a3caa012c00f02463e7c6fc83c9007600fc01286e90f724e24119881d0832079c0f680671c164732029c0010a0214bc0298f9e807701f46fc4003aa3200041c5801900ea00ec0d983b50a62000a01dc06d00023e7c029850110e60f1c5ba86c907de133c26b80b31f3e014c28083c5079200fc01d95490f72219405290e329f644da029c0b30076304483c82b5216500ee0178025a26a192c89c401f804a02e401280890d9e16649ce8c670cda007c05493fb158249dc26b851d0a52050c03a92f308da302c20c84a50952014c08a803b04222d7c98280e48113166433686cf07164e1411a804509c602a42948143015a4bcc080846d081d0096367800101120324022802481130e2c00c801f011100a60148d87004e3f1200fc127003e0326000955a803f049c00f80450d9e0004012d3850cd2051a00fc06d003e049c0008b7a803f048c093800100da007c01280b39c6e192c71d4025aa321b3c439809700da140400081852a56304415193bb03d208049ad401f824e5464367809702460004a958e330716006403a86cf10e614a428e8501034200fc60887b105461f949dd81eb0276087c124815701d24aa494a92f30ea1000e30586451dad00060018001003e02cc06480d1004902ce1fc8001003e036406880b281b314bc367952d261201b41e28b75078e03ac94a82c5286e0b740b184ff02661b8c3a89203065e0cb45b2401f8006007c06480d8803f000c000816d026e007c06f80c9800205b409b80da80f733a43218ce4803f032403d80030056007caa7407b800205b409b80c9059e000c03d829f042a54640b982b1056a088a0b9c89f03422d6c0b9864f02ed05ce01580e785263e4a064c00102da04dc00180db011654640c2823301ce007c66a80c90056335a064c2b50192071a0b8c02d1f9905b60918002826306ec76240fb965e39da000c0010a5e0fe41e380030122116c3669519005a53bc0d7802b1fa5024636680fa8003000c0008091281e048e1e5802b1f35024600083f9012202ce00180b3020733c40108f9a8003000409180030206368c01780db1b51048e081812301b70f8c001801b07f20f141e181490a52036c02941238002546409181a91b95048e0008003005e389c2c381988207000400180e7803e00ac64a40df81be007c65c40df8c8a4d3206cc0d90c8a007c68640d9803e341a000c003000200ac8e540bb8ca61f8a000c001017605c2067c6a5205d000605d81a50002000a05dc02b00050006000951903420c0c2c380a10f6e0ad423190068143068418185870ff50246a0781110a622dd492480bb029250dc2fd80e7029d000e001958501be033c06c80030a5e024403981d52a7e192403f8041014204c206cc0d92b0a000a06cc0cf0006036406fd49b00050366366809703aa54fc324807f0c9e3c94a78919e819f313c00140bb822214c4a07814905da0a1c11b816c80270df40b940038206000c06f80d10026048c0678df480270e2c11a83f90a5e2dd439d86cf0146024c1f780d100260364a1b8133057e058c9c780bb0ea201b407582fd054603bc0bf907d019e05f4756417f81a203bc09180cf211a0a143218837072e3b1a091c06d01d6564206fc1030006037c091889e82fb01fc367803f02fe41d2091c123011605ec07786cf02fa01fc3218645229a05fc8d541238fba227c0778e81072e048a06fc1030006037c44f808b02f603bc367908d00fe3b840d5817e81bf064400180ef01bd004e1e38b7509020fbc6dd938e8007040c1fc80030a5e1b3439d83c516ea116c1e4951901261c4438582bf0ada1cbc04581b71c0e47440d7886d1c122174067839b0026384a0dbc52f0d9a0fe439d8b7501261c2c1e2856d0e220afc397808b0792116c04b807f036e07048778ebf1f8200fc0de41c180fe0fe403695190d9a14bc1e283c90e76116c04b84b30b0e47448e9886d007e2174a938e6d019e029475b801389ae50dc00941b78a5e1b341fc873b16ea024c38583c50ada1c4415f872f0116025c6e782a32a32085422d81af036e0a8403f8ecd1e5600fc1cb81a1030620dc6008aee836f14bc36683f90e762dd4049870b078a15b438882bf0e5e0b0ca8c83c908b6025c067811d08421064869943700c6004c26b80bb07361a4c43282252a9234f20d7c58723a20c0c438883511ba51ea0bec03f1d01054e2b782ec800721e400141238c86191480394fb235d04769fa839882070474613810301a201b46f080eb03ba37aa081d5a7023a309ca8c81230102040c0a980d12049054e367817f205a03ac0364103823a309ca8c812301021b3c1c590190206022c04a815302fe40420a9c0ef0d9e05f4747412381de14bc01f81af00da357c0758e8e8207190c0818123106e207429786cf036e) (q (ReplayFast.packedGroup 6 0x8c1fc80470062000c088806d184d00c60008003022200ec29880a7078e052422d88a1057205a416a85752a3200c40cf80d7080607ac43882a3106a55e43fd8281051e1b62023c003022214c400083c7180a11e430b943d115d008e001940f022201b40238023228d011e001940f022201b40ec40238006503c011403b81de000a00bd0e90c86439a001c001043a14bc1e2873b10321b3400b803b237215b4001808b180900ee366838b046a028c29783c501a23014a1e856d00e2133200bc21d0d9a0e2c000823501461cec2979301078a2064a9688a1007646e4337801700070914001872e802f1b3439084ed0ee61334379801705362d4407a86928077087402380012a5a1b341c58235014614bc5ba881919b209143a485c30002087439d952d114214bc5ba82c50b92206466c92952a320a7c5908c67000214bca96881916ea336401d900e808f000439d952d11421b341c58235014601b4007809b0a5e4c041e28b75103209049d6806300ae0dec02391b9280219bc39787110eea13b446f86f3002e2d4434940478d9a19a41628cd90ee21724023829f048a52343a4806a80af26b410581e88047192c0114053847e015c0f3403da06e190c81a403b851e039a012d19301060f1a011c6452289004633581c2801710848e3920e800b190c8a4400386ea1e6a000c0030016001400080030122460c0008010800b000c002800b832609641e283c708e64fca002c0010c9600ea001c003004641fa001c0030136227c011800301360024003801b000200147f190070016009473d400b80023f8c56090090afe3c4a002c00300460014004800b004a3a92005c00100163b62002c0230006026c0048007003600f456080050ca646cc82f8f7a800b008c01e800300a600240038ac1013646cc8a6906f000a3dea029c0030036014c2bf947e80a7000c0048007007a2b040118645234500f6001809b004600048c1803b8c8a45da005c5310015009600480070a62025c5ba9493249218b423980fd02a60572005c09716ea492400581b08047000c325809b2571007e32580118c8645ea005c4c5078e2dd41f74003800641fc001800b2219000e0058003003e004401190091f22009473d811100da45ca012cdd502e2417c7894023a92e080c32781d707160094022811103ba3c147348f8f00ce008a012c06d1f190046005801f004a00f4a4c81110966228c039802f0022010401d805307f9004679480111d2101ce81b8f571d8e00ac82f403d807a37b403693b4807b4364848802f203a00ec01e806d0ca63dea01ec04100fa0c0c071883523aa3a9403990d48077417c79f40258016000c01280450076069c0ee864f071637ac335864b007a37ba01dc0250222002c001801f051a00ec32781dd008a0e2c80d902100cf19ac01ec6cd014500ee3278f1f1d0a24bc008c07d060600fc0084025801601b4810400b800612cc012803b1f5e372c7dd803d008a0774a94802d1e123ee4aa4866b10ca002c9c283c50d920f243d68fbc807b01b485b403b896600ec70a90e9005e00f4022934703ba3d2caa4911b10ca19ac0059385078a1b241e487ad223d00f6036945a807700ec83a81dd008a1f649c286cd28bd00ee036945e804b00947008025007600f40888da6804b00947d380250076000c2598067008a0444a8e81dd1cf219ac9c286cd2395019e012806d1745009601d8003003e12cc0128085001e0114088806707fa3b1c147807d060607740708ef5107619ac65a800b28a24e1414a84cb082902161c580cd00324364848802f1e7e0c0c7528d7b0a62021404b8b75249201cc3168473080e103486a80151362041c60e85c7107a4332012c03b0006007c0128045022202240ee80930d9a4e143358ea281273a0495e408982223a62033c111008a003c7338ecd00fa077477b866b001651449c283c508e61b240cd83e702f100961c5806d00320094033864b1e860c0c7549493249201cc1e4840d21b6005414884d701c2218c05240678c96425201dc0030076019c6ea8dcd011201140ee8dd30cd64e143668be4811301b45f240678076380401d81290006007c01e8045042a019c29786cd0e760a649c2840b0542133427685c9053e53245908db880cf00ec44f403d80da192c702403b8006007c000803b007a3e9c7cd8067008a077404486cd0c364e12044c1dd1e2e008e01f807d03420c0c01691bd0046060c2ba9003031a3f3c6ae4067871601b4066801900ea3c1c181811500463eaa01ec01f000600ec01e8067000a3cfa033c03f1eae00ac029c28f00fa0c0ca3e403d803e000c01d803d005e014c02281dd00ce1b349c2866b2b21019e2f48005805e00fc03e83030f720012029c03f0716006403a9230807b007c0018129007a011410a802b00a614bc366873b05324e1420582a1099a13b42e48f33053e0a3c59040539e56425410d8f32807b0e2c03680cd00323cac03a81150046425201dc03b1f5a011401e914f1efa00bc0ee807d051e46b406e866b23661b349c2403d808a425c01781dd007a1b349c2866b21a500f69a4864b1f0100ee03688c2804b192c86f4003803e00040018025022254648148e8929063e2401f807d0056038c41a8b0700530c0c0e240258002000c0368b7a804700fc0c74005851e0382001c0011f3e000c0888215003e) (ReplayFast.packedGroup 6 0x34a5d8112804b07ec008c03d26a20034008804f1e1a54642d18f2b0542000c0128e171d3242246788103010203ca012c04f03aa00945f38049006209848764011801a003c9a88475078632349808501002200f40278f2b0542013470b80530d8601447998699212101460279096809b003401e804f025900f60069351007a013490a803928c501360069351009a485400f403d801a4d4490a8051001a4d440268af90b0254647cc8fab007a3e9a028c00d26a201347d682890072448a026c15f08ea4c0402883c3009a1584996400da6a200ecac49351001a087470b80032a3200ac01b819d27ba41e467780f31d2d00de01c848480473ac402d90fc801b4d4405e808708ea0f0c646800d1c2e2064463806700ba00da006c08726a211d41e18c8d2b1211d41e183c9260214040e1862d0c4a02f441f812d00c20e9c1d181650aea003425e85c111023c3c40b802300d2230c7aa946280d33cec798955f1979019e23a808700c20274087401b8036033408a405188ea018404e805080bf2e4403083e30cda04e41e283c30c4e17cc02f840711260b94a4381eb15864d6a031c03310cd018604f8045017d017e1c583e302360a7201bc3c3191a50aa00ec0370039015e055804507622b1c56e8819170d007603b801c80933e6c0278fa0803b00740634047886e18f433586cf27be4bec0b380070c2606b2020c035019900e601d951924da00ac3df402982b200ecace821d1c2e01040148039026100a601d8041004200a2020c3f9000601ec01d83f92a32000c10e8e17008204d4654404187f2000c13340298f7a00a201fc15101d900f61818ef8806300b4613402f81f23b7a016c03b2b3a04b2014d26d2a31005641d94ea8007000ca8c400ba6ee4a94163806908ad000e0018484800b06e48984003800a04fc00140058006002c00283e3000204e41e283c3008a03dc06a80cb03d64a74442400b8002000c01983e303fa0f12001c00300520054027800a802b005400081e28053005c00ac03b00062264000808f0017031408a9253079203142c180490716002caab80b4800b000432c800120a5000e0019577002a000400181bf000a020401480311c2e00bc6e58e6d007e00b432f402f9c2e0204017865f297a017c0b040318006518a014c001037e3ed4707802f0052385c75983dd221100a600091028007001400a80810002023c00180290b0604d40188041060649b43fe883903120a140cf82a305c600f4000808f0102160c3fe8189033e0a8c1718135005e1ef40f089328083160c04080471f2e376c02088b32606222a023c135005e020493687bd008e01043248e4c808f3a540a093bc8063005400280030052015c0189489005e0c0c09a85830002023c04083b524a649b41e487fd10722fbc0788189008e0a1202bc015000602ec0b54029805200047d04029810200a403185870606015c9de937708b60f249ca886d10e221743fc8835014a061c08f82de80af0c0c01780810002015c6f387cb1b5d015e0178001263a493c74540298002415a001c015000a000c01485830002023c0408f770606494c93687fd10720624142819f054607a4034814d00c100a609a80571c2e3aac93688390051015e01781350b0600040478081076a230c181925324da197c1e487fd107203c40c48285113e011e151819f005e02040d180c327ee4b7c08e85010dfe136c26c841b02aa30d41dd4003800238f400085a300063c2c7f98303008e385c10a8e7503420a845b4404780023fa2001c0570006385c01780630606000402340638002430202bc0010b0e015c70b8ee9005e020401f8397103a4c841fd885e80af00048cb86452319001600080151ea600146bf80630102019c7e98dcd1f0e0c0c02b8e6f00d63f449de926d08b620e48b892df02420a0a035c30318064762033c06324da20e4014825280c7020400091411f8e387487290330082194c89f80571d864ef422d814a80af020415880a0800b000400a8f5300ae04b400b8e1724da1ff445880050606314c0984005800a453a02bc00122823874872830300ae385c76181a1237a1edc231913c80af00048a0913f227a118c3da403d82de39da00ac015007a54fa00ac03d0076005470b805700c355bc09a80fa80af05d401ec05718ce033c01e803b00ae005409a8c672a5a1b2c499853b277a50dc09982a31bad00f602b8c670079015e01d8015113200bc70b8057297a0e2c02f8eb9007e552444390bf09ba051202fc5830c860f7475a40579c2e04d434481351d49011e6fd91bd1d3d00ee00082ac806342ac82a4015800604b4110946318ce309c2c1808107163db492983c908020054011d0d50c96436a00ac0951005000e000918f0002192c9864001800614c4000930100463da401880230006044403680472202000c0888015004601b45bd838b0006044400080570032067c29880a7004600ec1e383c50292228406b83a300f242d40f5816906060a8c2ba87fa803f007c8574047808e00c601880232ab6000c29893010001015e001800101a6492200ac003022214c41c5814f05aa0b349b080148047000c088806d189e000c088806d0046309c1c883f9008e00c60018531078a0f1c0888001071600c400c806100be079c06b814e8063000c29883c5078e044400080d301aa053c03481e68047))) (q (ReplayFast.packedGroup 5 0xe003801700060042003cb9100020e2c00380090066027c98483e3008a18fc1e1801900b2103444982a10aca083c99a904d1c2e0a3ca52829f163a2c82004c009004e00840054009813a00240058d7b002a01f404e8d44801702740c0400980ee005446c4007aaf25624003957b0012003c00089170016422c6fa800d00064224081803f19e1003600780010012245c02280b70259002e01b80450012003c3368b9128a211cc08d824f11f9001eac480072af600ec001800b2b3a00746fa80b12111002e001838b0022002c01c8df8801700ac00a807500fe01dc00c80351ae5001e0058013210e0a3c015909d003633cc0328d71003e2b0405493fb001a001c26b855f23b61f7c40d886103a20e7405281ed08320f2435989a900de4a74a0a81e4803f421c84e801b19e601946b8828f0056316c62c83f90e62426c26f94b10fc2476c09e401b851e18546e2815b0832135c97d909a8027002c6fb909d008235c403b828f025e33cc79a818d0026426c03180a9008e0a7c2758d89045a065c59340139ae20634147802b0cda19148528c072962428c3f0811680170004009800b1bf656746fa400b8046004c00d801f00ca002c0128077051e06d40924025800235d4ace8d6e803f004c00f4023802600b200fc01b0002007400a807d1e725674799401d800233c4ace8cf68027000433680af013a2e4402f829f051e04240098195003a36e46fd8d2f1c0632646fe810b03e2063427081ff158a012c02a401d800219b4057802b051e017c1c6801d0d9619ec00f802300ea0062011c0151726073200fc0b7043219b400383a928a2164420a401d8002017c015801d00ea0054017401d800219b402f809d28a2116c239801d023210540868590803b0614119801f1a7e007465e401f82161ba400a8ca8802f023403e9518802300e467a400d80023cd2002c025001a0044334935102f619c4a339589000a087436580172af20e440ea8028802f56047b691810c860302002d589001a4d4400881d5000a087404c8029002d0016006935128ce004400f8099000900469a8803b002200349a89467043a562400180231c2e00f474b8cef00b641ea011d4670006385cace80231a09004601893512b12004401c9074807b4d4401c9588806300449a8800d28ce001200fc00d26a2519c00f40118022009601d935080234d440af95890022003c00480450272087470b881904320c4c012803920f641fc83e8cef1d2e07fc0e78d6d00ae13cc9cd9080804b00349a894670909004600693512b12519c0538011000641e483d907f1ada41f407f8cee802300349a8958928ce00da006c011004a) (q (ReplayFast.packedGroup 1 0xac00380090016000a004c00300125402005c04329c6000a004c64d0005001ea558003ab1255ecabc884100020ab400180072b3a4242003d59d1129) (ReplayFast.packedGroup 0 0x800310550006a5480012af5000e00280031836)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40152 : (runProg 6 (evenMask 217) (s40152,get4 s40152 0) p40152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h77 h82 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s40152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R Z7558 u82 82),(R u1 Z4 1)⟩,⟨Z1010,Z4398,Z1010,Z1010⟩,⟨(R (R Z1896 u33 33) u53 53),Z6038,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u48 Z2457 48),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u1 Z212 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4614,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2027 u119 119),(R (R Z6719 u21 21) u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2771,(R (R Z7320 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨Z392,Z3976,(R (R Z7708 u89 89) u119 119),Z392⟩,⟨Z1479,Z4962,Z1479,Z1479⟩,⟨Z2189,(R Z6829 u89 89),Z2189,Z2189⟩,⟨Z3028,Z7396,Z3028,Z3028⟩⟩,⟨⟨Z638,Z4190,(R Z7812 u119 119),Z638⟩,⟨(R u96 Z1652 96),Z5418,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2312,(R Z6987 u89 89),Z2312,Z2312⟩,⟨Z3210,(R Z7488 u77 77),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R (R Z7576 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R Z1119 u21 21),Z4446,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1931,(R Z6146 u116 116),Z1931,Z1931⟩,⟨(R u112 Z2485 112),Z7132,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z3759,(R (R (R Z7656 u21 21) u85 85) u119 119),Z287⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4678,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2064 112),(R Z6742 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,(R (R (R Z7337 u21 21) u85 85) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u10 Z479 10),Z4034,(R (R Z7728 u89 89) u119 119),(R u10 Z479 10)⟩,⟨(R u32 Z1531 32),Z5060,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2219,(R Z6865 u119 119),Z2219,Z2219⟩,⟨Z3082,(R Z7415 u77 77),Z3082,Z3082⟩⟩,⟨⟨Z735,Z4250,(R (R Z7838 u116 116) u119 119),Z735⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R Z2345 u77 77),(R Z7053 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3577,(R Z7599 u116 116),(R u1 Z100 1)⟩,⟨Z1191,Z4498,Z1191,Z1191⟩,⟨Z1962,(R Z6315 u77 77),Z1962,Z1962⟩,⟨(R (R Z2574 u82 82) u116 116),Z7155,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨Z310,Z3847,(R (R Z7672 u21 21) u85 85),Z310⟩,⟨Z1396,Z4741,Z1396,Z1396⟩,⟨Z2113,(R (R Z6787 u77 77) u116 116),Z2113,Z2113⟩,⟨(R (R Z2891 u116 116) u119 119),Z7353,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z542,Z4080,Z7753,Z542⟩,⟨Z1572,Z5125,Z1572,Z1572⟩,⟨Z2238,(R Z6938 u77 77),Z2238,Z2238⟩,⟨Z3135,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4290,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u115 115),Z5623,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2377 112),(R Z7077 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,(R (R Z7521 u82 82) u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z183,Z3637,(R (R Z7619 u116 116) u119 119),Z183⟩,⟨(R u32 Z1219 32),Z4556,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,(R (R (R Z6470 u21 21) u85 85) u116 116),Z1990,Z1990⟩,⟨Z2645,(R (R Z7301 u77 77) u116 116),Z2645,Z2645⟩⟩,⟨⟨Z353,Z3872,(R Z7688 u89 89),Z353⟩,⟨(R u32 Z1426 32),Z4865,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u10 Z2146 10),Z6810,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z2983,(R Z7377 u116 116),Z2983,Z2983⟩⟩,⟨⟨Z600,Z4130,Z7781,Z600⟩,⟨(R u96 Z1604 96),Z5238,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),(R Z6960 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R (R Z7455 u77 77) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R u51 Z956 51),Z4342,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1846,Z5701,Z1846,Z1846⟩,⟨(R u48 Z2408 48),Z7097,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3418,(R Z7541 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7563 u82 82) u119 119),(R u65 Z21 65)⟩,⟨Z1021,Z4414,Z1021,Z1021⟩,⟨Z1905,Z6050,Z1905,Z1905⟩,⟨(R u48 Z2461 48),(R Z7118 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3704,(R (R Z7644 u21 21) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u10 Z1310 10),Z4630,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u48 Z2032 48),(R Z6725 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2777,Z7324,Z2777,Z2777⟩⟩,⟨⟨Z401,Z3990,(R (R Z7714 u89 89) u119 119),Z401⟩,⟨(R Z1490 u21 21),Z4981,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2203,(R (R Z6835 u89 89) u119 119),Z2203,Z2203⟩,⟨Z3044,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3044,Z3044⟩⟩,⟨⟨(R Z644 u9 9),Z4206,(R Z7820 u116 116),(R Z644 u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2318,Z6996,Z2318,Z2318⟩,⟨Z3234,(R Z7493 u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7580 u89 89),(R u1 Z42 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4458,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1946,(R Z6238 u82 82),Z1946,Z1946⟩,⟨(R u113 Z2509 113),(R Z7139 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z294,Z3763,(R (R Z7660 u21 21) u85 85),Z294⟩,⟨Z1368,Z4694,Z1368,Z1368⟩,⟨(R u112 Z2071 112),(R (R Z6767 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2807,(R (R Z7341 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z512,Z4050,Z7736,Z512⟩,⟨(R u32 Z1535 32),Z5091,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2226,(R Z6872 u116 116),Z2226,Z2226⟩,⟨(R Z3100 u116 116),(R (R Z7419 u77 77) u119 119),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z748,Z4264,(R Z7842 u116 116),Z748⟩,⟨Z1757,Z5495,Z1757,Z1757⟩,⟨(R u48 Z2349 48),Z7058,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R Z7606 u116 116),Z141⟩,⟨(R (R Z1198 u85 85) u119 119),Z4514,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1968,(R (R Z6359 u82 82) u89 89),Z1968,Z1968⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7160 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z326,Z3858,(R (R (R Z7676 u21 21) u85 85) u116 116),Z326⟩,⟨(R Z1407 u89 89),Z4767,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2125,(R (R Z6795 u82 82) u89 89),Z2125,Z2125⟩,⟨(R u113 Z2927 113),Z7359,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,Z4090,(R Z7758 u116 116),Z551⟩,⟨(R u32 Z1576 32),Z5158,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2242,(R (R Z6942 u77 77) u119 119),Z2242,Z2242⟩,⟨Z3146,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3146,Z3146⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4306,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5630,Z1818,Z1818⟩,⟨(R u112 Z2387 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,(R (R Z7525 u82 82) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z187,Z3656,(R Z7623 u119 119),Z187⟩,⟨(R u96 Z1232 96),Z4566,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2001,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2001,Z2001⟩,⟨(R u113 Z2712 113),(R Z7307 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z374,Z3876,(R (R Z7693 u89 89) u119 119),Z374⟩,⟨(R u96 Z1440 96),Z4921,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2165,(R Z6814 u119 119),Z2165,Z2165⟩,⟨Z2989,Z7382,Z2989,Z2989⟩⟩,⟨⟨(R Z614 u74 74),Z4146,(R Z7791 u119 119),(R Z614 u74 74)⟩,⟨(R u96 Z1608 96),Z5263,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),Z6966,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3190,(R (R Z7462 u77 77) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4354,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1857,Z5757,Z1857,Z1857⟩,⟨Z2427,(R Z7101 u116 116),Z2427,Z2427⟩,⟨Z3428,(R (R Z7546 u82 82) u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7568 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4426,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1919,(R Z6078 u116 116),Z1919,Z1919⟩,⟨(R u112 Z2473 112),(R (R Z7122 u89 89) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z261,Z3722,(R (R (R Z7648 u21 21) u85 85) u119 119),Z261⟩,⟨Z1316,Z4646,Z1316,Z1316⟩,⟨(R u48 Z2041 48),Z6732,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2783,(R Z7328 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R (R Z7718 u89 89) u116 116),(R u65 Z447 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4985,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2209,Z6841,Z2209,Z2209⟩,⟨(R Z3051 u115 115),(R (R Z7406 u77 77) u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u10 Z678 10),Z4218,(R Z7828 u119 119),(R u10 Z678 10)⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨Z2329,Z7017,Z2329,Z2329⟩,⟨Z3250,(R (R Z7497 u82 82) u119 119),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7585 u89 89),(R u65 Z62 65)⟩,⟨(R Z1147 u82 82),Z4474,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1953,(R Z6270 u116 116),Z1953,Z1953⟩,⟨(R u113 Z2517 113),Z7145,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3826,(R (R Z7664 u21 21) u85 85),Z298⟩,⟨Z1374,Z4710,Z1374,Z1374⟩,⟨Z2079,Z6771,Z2079,Z2079⟩,⟨Z2844,(R Z7345 u89 89),Z2844,Z2844⟩⟩,⟨⟨Z522,Z4062,(R Z7742 u116 116),Z522⟩,⟨(R u96 Z1549 96),Z5105,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2230,Z6892,Z2230,Z2230⟩,⟨Z3105,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R Z771 u77 77),Z4272,(R Z7850 u119 119),(R Z771 u77 77)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨(R u48 Z2359 48),(R Z7062 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,(R (R Z7513 u82 82) u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z150,Z3615,Z7611,Z150⟩,⟨(R u32 Z1203 32),Z4526,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,Z6410,Z1972,Z1972⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7167 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z336,Z3862,(R (R Z7680 u21 21) u85 85),Z336⟩,⟨(R Z1412 u89 89),Z4812,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2133,(R (R Z6800 u82 82) u116 116),Z2133,Z2133⟩,⟨Z2946,(R Z7364 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u67 67),Z4102,Z7768,(R Z562 u67 67)⟩,⟨(R u32 Z1580 32),Z5198,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2249 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3154,(R (R Z7443 u77 77) u89 89),Z3154,Z3154⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4320,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨Z2399,(R (R Z7089 u82 82) u116 116),Z2399,Z2399⟩,⟨Z3392,(R Z7529 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3666,(R Z7629 u119 119),(R Z191 u67 67)⟩,⟨(R u96 Z1241 96),Z4582,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6541,Z2010,Z2010⟩,⟨Z2734,(R Z7311 u82 82),Z2734,Z2734⟩⟩,⟨⟨Z379,Z3880,(R Z7697 u89 89),Z379⟩,⟨(R u96 Z1450 96),Z4927,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,(R (R Z6819 u21 21) u85 85),Z2176,Z2176⟩,⟨Z2996,(R Z7386 u116 116),Z2996,Z2996⟩⟩,⟨⟨Z621,Z4162,(R Z7797 u116 116),Z621⟩,⟨(R u32 Z1642 32),Z5330,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2287 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3194,(R (R (R Z7475 u77 77) u116 116) u119 119),Z3194,Z3194⟩⟩,⟨⟨Z991,Z4370,Z991,Z991⟩,⟨(R Z1867 u116 116),Z5955,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u112 Z2431 112),Z7106,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,(R Z7550 u82 82),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3491,(R (R (R Z7572 u21 21) u85 85) u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z1107,Z4436,Z1107,Z1107⟩,⟨Z1924,Z6119,Z1924,Z1924⟩,⟨(R u112 Z2478 112),(R Z7126 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z265,Z3741,(R (R Z7652 u21 21) u85 85),Z265⟩,⟨Z1329,Z4662,Z1329,Z1329⟩,⟨(R u48 Z2048 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2792 51),(R (R Z7333 u21 21) u85 85),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u10 Z472 10),Z4018,(R (R Z7722 u89 89) u116 116),(R u10 Z472 10)⟩,⟨(R u32 Z1521 32),Z5002,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2213,Z6851,Z2213,Z2213⟩,⟨Z3075,(R (R Z7410 u77 77) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4234,(R (R Z7833 u116 116) u119 119),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5440,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2338,(R Z7025 u116 116),Z2338,Z2338⟩,⟨Z3260,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3561,Z7594,(R u1 Z90 1)⟩,⟨Z1167,Z4484,Z1167,Z1167⟩,⟨Z1957,(R Z6298 u77 77),Z1957,Z1957⟩,⟨(R (R u113 Z2521 113) u115 115),Z7149,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z305,Z3830,(R (R Z7668 u21 21) u85 85),Z305⟩,⟨Z1380,Z4726,Z1380,Z1380⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6777,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2866,(R (R Z7349 u89 89) u119 119),Z2866,Z2866⟩⟩,⟨⟨Z532,Z4072,Z7746,Z532⟩,⟨(R u96 Z1559 96),Z5118,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2234,(R Z6897 u119 119),Z2234,Z2234⟩,⟨Z3121,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z775,Z4280,Z775,Z775⟩,⟨(R u51 Z1773 51),Z5617,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2363 48),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,(R (R Z7517 u82 82) u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3619,Z7615,Z161⟩,⟨(R u32 Z1212 32),Z4542,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1976,(R (R Z6457 u21 21) u85 85),Z1976,Z1976⟩,⟨(R u51 Z2635 51),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3868,(R (R (R Z7684 u21 21) u85 85) u119 119),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z4834,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,(R (R Z6806 u21 21) u85 85),Z2138,Z2138⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7373 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z567 10),Z4118,Z7774,(R u10 Z567 10)⟩,⟨(R u96 Z1600 96),Z5214,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2259 48),(R Z6954 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3158,(R Z7451 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z944,Z4332,Z944,Z944⟩,⟨Z1840,Z5648,Z1840,Z1840⟩,⟨(R u48 Z2404 48),(R Z7093 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R Z7536 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3677,(R (R (R Z7635 u21 21) u85 85) u89 89),(R u1 Z199 1)⟩,⟨(R u96 Z1247 96),Z4598,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,(R Z6613 u119 119),Z2021,Z2021⟩,⟨Z2754,(R Z7315 u82 82),Z2754,Z2754⟩⟩,⟨⟨Z385,Z3884,(R Z7703 u89 89),Z385⟩,⟨(R u96 Z1457 96),Z4942,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2185 u74 74),(R (R (R Z6823 u21 21) u85 85) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3006,(R Z7392 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z628,Z4174,(R Z7805 u116 116),Z628⟩,⟨(R u96 Z1646 96),Z5357,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2302,(R (R Z6977 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3205,(R (R Z7483 u77 77) u119 119),Z3205,Z3205⟩⟩,⟨⟨Z1001,Z4384,Z1001,Z1001⟩,⟨Z1871,(R Z5974 u82 82),Z1871,Z1871⟩,⟨(R u112 Z2435 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,(R (R Z7554 u82 82) u116 116),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z7559 u82 82),(R u1 Z8 1)⟩,⟨Z1013,Z4402,Z1013,Z1013⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6042 u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u48 Z2458 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3699,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u65 Z221 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4618,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2028 u119 119),(R Z6720 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2774,(R Z7321 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z395,Z3978,(R Z7710 u89 89),Z395⟩,⟨Z1485,Z4969,Z1485,Z1485⟩,⟨Z2191,(R Z6830 u89 89),Z2191,Z2191⟩,⟨Z3031,Z7397,Z3031,Z3031⟩⟩,⟨⟨(R Z639 u9 9),Z4194,(R Z7813 u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1653 96),Z5421,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2313,(R Z6989 u89 89),Z2313,Z2313⟩,⟨Z3211,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R (R Z7577 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1121,Z4448,Z1121,Z1121⟩,⟨Z1934,(R Z6155 u119 119),Z1934,Z1934⟩,⟨(R u112 Z2487 112),(R Z7133 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z3760,(R (R Z7657 u21 21) u85 85),Z288⟩,⟨Z1360,Z4682,Z1360,Z1360⟩,⟨(R u112 Z2065 112),(R Z6744 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R (R Z7338 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4038,(R (R Z7729 u89 89) u119 119),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u32 Z1532 32),Z5063,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2223,(R Z6869 u116 116),Z2223,Z2223⟩,⟨Z3088,(R Z7416 u77 77),Z3088,Z3088⟩⟩,⟨⟨Z739,Z4254,(R (R Z7839 u116 116) u119 119),Z739⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨(R Z2346 u77 77),(R Z7054 u82 82),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R Z7601 u119 119),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),Z4502,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1963,(R Z6319 u77 77),Z1963,Z1963⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7156,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z318,Z3848,(R (R (R Z7673 u21 21) u85 85) u116 116),Z318⟩,⟨Z1404,Z4743,Z1404,Z1404⟩,⟨Z2116,(R Z6788 u77 77),Z2116,Z2116⟩,⟨(R Z2892 u116 116),Z7355,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z544,Z4082,(R Z7754 u116 116),Z544⟩,⟨(R u32 Z1573 32),Z5128,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2239,(R Z6939 u77 77),Z2239,Z2239⟩,⟨Z3139,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4294,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5624,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2378 112),(R (R Z7078 u77 77) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,(R Z7522 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z184,Z3639,(R Z7620 u116 116),Z184⟩,⟨(R u32 Z1221 32),Z4558,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1993,(R (R (R Z6472 u21 21) u85 85) u116 116),Z1993,Z1993⟩,⟨Z2646,(R (R Z7303 u77 77) u119 119),Z2646,Z2646⟩⟩,⟨⟨Z354,Z3873,(R Z7689 u89 89),Z354⟩,⟨(R u32 Z1430 32),Z4866,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u10 Z2154 10),Z6811,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z2984,(R Z7379 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z601,Z4134,(R (R Z7783 u116 116) u119 119),Z601⟩,⟨(R u96 Z1605 96),Z5241,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),Z6961,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R (R Z7457 u77 77) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z967,Z4344,Z967,Z967⟩,⟨Z1848,Z5724,Z1848,Z1848⟩,⟨(R u48 Z2409 48),Z7098,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3420,(R (R Z7542 u82 82) u119 119),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R Z7565 u82 82),(R u65 Z22 65)⟩,⟨Z1023,Z4418,Z1023,Z1023⟩,⟨Z1911,(R (R Z6054 u21 21) u85 85),Z1911,Z1911⟩,⟨(R u48 Z2463 48),(R Z7119 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z247,Z3706,(R (R Z7645 u21 21) u85 85),Z247⟩,⟨Z1312,Z4634,Z1312,Z1312⟩,⟨(R u48 Z2035 48),Z6726,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z7325,Z2780,Z2780⟩⟩,⟨⟨Z403,Z3994,(R Z7715 u89 89),Z403⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4982,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2204,(R Z6836 u89 89),Z2204,Z2204⟩,⟨(R Z3046 u115 115),(R (R Z7403 u77 77) u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z671,Z4210,(R Z7821 u116 116),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2319,(R Z7003 u116 116),Z2319,Z2319⟩,⟨Z3235,(R Z7494 u82 82),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3540,(R (R Z7582 u89 89) u116 116),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4462,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1948,(R (R Z6247 u21 21) u85 85),Z1948,Z1948⟩,⟨(R u113 Z2510 113),(R Z7141 u119 119),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z295,Z3764,(R (R (R Z7661 u21 21) u85 85) u116 116),Z295⟩,⟨Z1371,Z4698,Z1371,Z1371⟩,⟨(R u112 Z2073 112),(R Z6768 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,(R (R Z7342 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z518,Z4054,(R Z7737 u119 119),Z518⟩,⟨(R u96 Z1546 96),Z5095,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2227,(R Z6878 u119 119),Z2227,Z2227⟩,⟨Z3101,(R Z7420 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z749,Z4266,(R Z7844 u119 119),Z749⟩,⟨Z1759,Z5511,Z1759,Z1759⟩,⟨(R u48 Z2350 48),Z7059,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z146,Z3596,Z7607,Z146⟩,⟨(R Z1199 u119 119),Z4516,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1969,(R Z6362 u82 82),Z1969,Z1969⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7161 u116 116),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z330,Z3859,(R (R (R Z7677 u21 21) u85 85) u116 116),Z330⟩,⟨(R Z1408 u89 89),Z4774,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2128,(R Z6796 u82 82),Z2128,Z2128⟩,⟨(R u113 Z2930 113),Z7360,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z557,Z4094,(R Z7763 u119 119),Z557⟩,⟨(R u32 Z1577 32),Z5163,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2243 48),(R Z6945 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3147,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4310,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z5631,Z1819,Z1819⟩,⟨(R u112 Z2388 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3359,(R Z7526 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3660,Z7625,(R Z188 u67 67)⟩,⟨(R u96 Z1235 96),Z4570,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2002,(R (R Z6489 u21 21) u85 85),Z2002,Z2002⟩,⟨(R u113 Z2713 113),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z375,Z3877,(R Z7694 u89 89),Z375⟩,⟨(R u96 Z1444 96),Z4923,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z6815,Z2167,Z2167⟩,⟨Z2991,(R Z7383 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z616,Z4150,(R Z7792 u119 119),Z616⟩,⟨(R u32 Z1628 32),Z5271,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2281 112),Z6969,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,(R (R Z7464 u77 77) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4358,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1859,Z5759,Z1859,Z1859⟩,⟨(R u112 Z2428 112),Z7102,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,(R Z7547 u82 82),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7569 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4430,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1920,(R Z6110 u77 77),Z1920,Z1920⟩,⟨(R u112 Z2474 112),(R Z7123 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z262,Z3733,(R (R Z7649 u21 21) u85 85),Z262⟩,⟨(R u10 Z1317 10),Z4650,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u48 Z2044 48),(R Z6733 u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2784,Z7330,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4010,(R (R (R Z7719 u89 89) u116 116) u119 119),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4987,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2210,(R Z6842 u116 116),Z2210,Z2210⟩,⟨Z3052,(R (R (R Z7407 u77 77) u82 82) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z695,Z4222,(R Z7829 u119 119),Z695⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨Z2332,(R Z7022 u116 116),Z2332,Z2332⟩,⟨Z3256,(R Z7498 u82 82),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,Z7590,(R u65 Z65 65)⟩,⟨Z1148,Z4476,Z1148,Z1148⟩,⟨Z1954,(R Z6272 u116 116),Z1954,Z1954⟩,⟨(R u113 Z2518 113),(R Z7146 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z3827,(R (R Z7665 u21 21) u85 85),Z299⟩,⟨Z1375,Z4714,Z1375,Z1375⟩,⟨Z2083,(R Z6773 u116 116),Z2083,Z2083⟩,⟨Z2861,(R Z7346 u89 89),Z2861,Z2861⟩⟩,⟨⟨Z529,Z4064,Z7743,Z529⟩,⟨(R u96 Z1556 96),Z5114,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2231,Z6893,Z2231,Z2231⟩,⟨Z3108,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z772 u77 77),Z4274,(R Z7851 u119 119),(R Z772 u77 77)⟩,⟨Z1763,Z5597,Z1763,Z1763⟩,⟨(R u48 Z2360 48),(R Z7064 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,(R (R Z7514 u82 82) u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3616,(R Z7612 u116 116),Z158⟩,⟨(R u32 Z1206 32),Z4530,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1973,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1973,Z1973⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7168 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z341,Z3863,(R (R Z7681 u21 21) u85 85),Z341⟩,⟨Z1413,Z4816,Z1413,Z1413⟩,⟨Z2134,(R (R Z6802 u82 82) u119 119),Z2134,Z2134⟩,⟨Z2958,Z7368,Z2958,Z2958⟩⟩,⟨⟨(R Z563 u67 67),Z4106,Z7769,(R Z563 u67 67)⟩,⟨(R u32 Z1581 32),Z5202,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2253 48),(R Z6949 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3155,(R Z7445 u77 77),Z3155,Z3155⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4322,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1826,Z5643,Z1826,Z1826⟩,⟨Z2401,(R Z7090 u82 82),Z2401,Z2401⟩,⟨Z3393,(R Z7530 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3668,Z7632,(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z4586,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6549,Z2014,Z2014⟩,⟨Z2748,(R Z7312 u82 82),Z2748,Z2748⟩⟩,⟨⟨Z380,Z3881,(R (R Z7699 u89 89) u116 116),Z380⟩,⟨(R u96 Z1451 96),Z4929,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2179,(R (R Z6820 u21 21) u85 85),Z2179,Z2179⟩,⟨Z2997,(R Z7387 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z622,Z4164,(R Z7799 u119 119),Z622⟩,⟨(R u96 Z1643 96),Z5339,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2292,(R (R Z6974 u21 21) u85 85),Z2292,Z2292⟩,⟨Z3201,(R (R Z7477 u77 77) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z992,Z4374,Z992,Z992⟩,⟨(R Z1868 u116 116),Z5958,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u112 Z2432 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,(R Z7551 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3493,(R (R Z7573 u21 21) u85 85),Z35⟩,⟨Z1108,Z4438,Z1108,Z1108⟩,⟨Z1925,(R Z6126 u89 89),Z1925,Z1925⟩,⟨(R u112 Z2480 112),Z7129,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z267,Z3755,(R (R Z7653 u21 21) u85 85),Z267⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4666,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2050 48),(R Z6737 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2793 51),(R (R Z7334 u21 21) u85 85),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u10 Z475 10),Z4022,(R (R Z7723 u89 89) u119 119),(R u10 Z475 10)⟩,⟨(R u32 Z1522 32),Z5014,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2214,(R Z6852 u119 119),Z2214,Z2214⟩,⟨Z3077,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R Z721 u77 77),Z4238,(R Z7835 u116 116),(R Z721 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5441,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2342,(R Z7027 u119 119),Z2342,Z2342⟩,⟨(R Z3261 u119 119),(R (R (R Z7502 u21 21) u82 82) u85 85),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z7595,(R u1 Z91 1)⟩,⟨(R Z1172 u21 21),Z4486,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1958,(R (R Z6306 u77 77) u89 89),Z1958,Z1958⟩,⟨(R u113 Z2553 113),Z7150,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z307,Z3831,(R (R (R Z7669 u21 21) u85 85) u119 119),Z307⟩,⟨Z1383,Z4730,Z1383,Z1383⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6778,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2882,(R Z7350 u89 89),Z2882,Z2882⟩⟩,⟨⟨(R Z534 u9 9),Z4074,Z7747,(R Z534 u9 9)⟩,⟨(R u96 Z1560 96),Z5119,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2235,Z6930,Z2235,Z2235⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4282,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1775 51),Z5618,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2364 48),(R Z7073 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R (R (R Z7518 u82 82) u89 89) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,Z3620,Z7616,Z165⟩,⟨(R u32 Z1215 32),Z4546,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,(R (R Z6459 u21 21) u85 85),Z1977,Z1977⟩,⟨(R u51 Z2636 51),(R (R Z7296 u77 77) u89 89),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R Z348 u67 67),Z3869,(R (R Z7685 u21 21) u85 85),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z4861,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2141,(R Z6807 u89 89),Z2141,Z2141⟩,⟨(R (R Z2971 u50 50) u57 57),Z7374,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u10 Z568 10),Z4122,Z7775,(R u10 Z568 10)⟩,⟨(R u96 Z1601 96),Z5235,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2260 48),(R Z6956 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3163,(R Z7452 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R u51 Z945 51),Z4334,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1843,Z5666,Z1843,Z1843⟩,⟨(R u48 Z2405 48),(R Z7094 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R Z7537 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3679,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R u1 Z201 1)⟩,⟨Z1250,Z4602,Z1250,Z1250⟩,⟨(R Z2024 u119 119),Z6641,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7316 u82 82) u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z3885,(R Z7705 u89 89),Z386⟩,⟨(R u96 Z1458 96),Z4946,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2186 u74 74),(R (R (R Z6825 u21 21) u85 85) u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3009,(R Z7393 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z632,Z4178,(R Z7806 u116 116),Z632⟩,⟨(R u96 Z1648 96),Z5362,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2304,(R (R (R Z6978 u21 21) u85 85) u119 119),Z2304,Z2304⟩,⟨Z3206,(R (R Z7484 u77 77) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z1002,Z4386,Z1002,Z1002⟩,⟨Z1873,(R (R Z5982 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u112 Z2436 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3447,(R (R Z7555 u82 82) u116 116),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3455,(R (R Z7561 u82 82) u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1014,Z4406,Z1014,Z1014⟩,⟨Z1899,(R Z6046 u82 82),Z1899,Z1899⟩,⟨(R u48 Z2459 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3701,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u65 Z227 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4622,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2029 u119 119),Z6721,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2775,Z7322,Z2775,Z2775⟩⟩,⟨⟨Z398,Z3982,(R Z7711 u89 89),Z398⟩,⟨(R Z1488 u21 21),Z4971,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2192,(R Z6831 u89 89),Z2192,Z2192⟩,⟨Z3032,(R (R Z7398 u77 77) u82 82),Z3032,Z3032⟩⟩,⟨⟨(R Z640 u9 9),Z4198,(R Z7814 u119 119),(R Z640 u9 9)⟩,⟨(R u96 Z1655 96),Z5423,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2314,(R Z6990 u89 89),Z2314,Z2314⟩,⟨Z3222,(R (R Z7490 u82 82) u89 89),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3515,(R Z7578 u89 89),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1137,Z4450,Z1137,Z1137⟩,⟨Z1941,Z6158,Z1941,Z1941⟩,⟨(R u113 Z2507 113),Z7135,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3761,(R (R Z7658 u21 21) u85 85),Z289⟩,⟨Z1362,Z4686,Z1362,Z1362⟩,⟨(R u112 Z2067 112),(R Z6765 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z2804 51),(R (R (R Z7339 u21 21) u85 85) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4042,(R Z7730 u89 89),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u32 Z1533 32),Z5078,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2224,(R (R Z6870 u116 116) u119 119),Z2224,Z2224⟩,⟨Z3094,(R (R Z7417 u77 77) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z745,Z4258,(R Z7840 u116 116),Z745⟩,⟨Z1752,Z5480,Z1752,Z1752⟩,⟨(R Z2347 u77 77),Z7055,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z7603,(R u1 Z102 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4506,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1966,(R Z6351 u82 82),Z1966,Z1966⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7158 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z320,Z3849,(R (R (R (R Z7674 u21 21) u85 85) u116 116) u119 119),Z320⟩,⟨Z1405,Z4755,Z1405,Z1405⟩,⟨Z2121,(R Z6793 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2921 113),(R Z7356 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4084,(R (R Z7755 u116 116) u119 119),Z545⟩,⟨(R u32 Z1574 32),Z5146,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2240,(R (R Z6940 u77 77) u116 116),Z2240,Z2240⟩,⟨Z3141,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4298,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5625,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2385 112),(R Z7079 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,(R Z7523 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z185,Z3641,(R Z7621 u116 116),Z185⟩,⟨Z1224,Z4562,Z1224,Z1224⟩,⟨Z1996,(R (R (R Z6477 u21 21) u85 85) u119 119),Z1996,Z1996⟩,⟨Z2647,(R Z7305 u77 77),Z2647,Z2647⟩⟩,⟨⟨Z356,Z3874,(R Z7690 u89 89),Z356⟩,⟨(R u32 Z1431 32),Z4906,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u10 Z2156 10),(R Z6812 u116 116),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z2985,Z7380,Z2985,Z2985⟩⟩,⟨⟨(R Z612 u74 74),Z4138,(R Z7786 u116 116),(R Z612 u74 74)⟩,⟨(R u96 Z1606 96),Z5242,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),Z6963,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R Z7459 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R Z984 u115 115),Z4346,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1851,Z5728,Z1851,Z1851⟩,⟨(R u48 Z2410 48),Z7099,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3424,(R Z7543 u82 82),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7566 u82 82),(R u65 Z23 65)⟩,⟨(R Z1036 u82 82),Z4422,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1912,(R Z6058 u89 89),Z1912,Z1912⟩,⟨(R u48 Z2471 48),(R Z7120 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z249,Z3716,(R (R (R Z7646 u21 21) u85 85) u116 116),Z249⟩,⟨(R u10 Z1313 10),Z4638,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u48 Z2038 48),(R Z6727 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,(R Z7326 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z404,Z3998,(R Z7716 u89 89),Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z4983,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2205,(R Z6837 u89 89),Z2205,Z2205⟩,⟨(R Z3047 u115 115),(R (R Z7404 u77 77) u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u10 Z676 10),Z4212,(R Z7822 u116 116),(R u10 Z676 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2326,Z7007,Z2326,Z2326⟩,⟨Z3236,(R (R Z7495 u82 82) u116 116),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3546,(R Z7583 u89 89),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4466,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1950,(R Z6250 u89 89),Z1950,Z1950⟩,⟨(R u113 Z2515 113),Z7142,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3813,(R (R Z7662 u21 21) u85 85),Z296⟩,⟨Z1372,Z4702,Z1372,Z1372⟩,⟨(R u112 Z2074 112),Z6769,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2841,(R Z7343 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z519,Z4058,Z7739,Z519⟩,⟨(R u96 Z1547 96),Z5100,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2228,Z6888,Z2228,Z2228⟩,⟨(R Z3103 u116 116),(R Z7421 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z767,Z4268,(R Z7845 u119 119),Z767⟩,⟨Z1760,Z5520,Z1760,Z1760⟩,⟨(R u48 Z2351 48),Z7060,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z147,Z3613,(R Z7608 u119 119),Z147⟩,⟨(R (R Z1200 u85 85) u119 119),Z4518,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1970,(R Z6393 u82 82),Z1970,Z1970⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7162 u116 116),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z334,Z3860,(R (R (R Z7678 u21 21) u85 85) u119 119),Z334⟩,⟨(R Z1409 u89 89),Z4785,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2130,(R Z6797 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2933 113),Z7361,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u67 67),Z4096,(R Z7764 u119 119),(R Z559 u67 67)⟩,⟨(R u32 Z1578 32),Z5176,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2247 48),(R Z6946 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3152,(R (R Z7441 u77 77) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z894,Z4314,Z894,Z894⟩,⟨Z1820,Z5633,Z1820,Z1820⟩,⟨(R u112 Z2389 112),(R Z7085 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R (R Z7527 u82 82) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3661,(R Z7627 u119 119),(R Z189 u67 67)⟩,⟨(R u96 Z1236 96),Z4574,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,(R Z6494 u89 89),Z2004,Z2004⟩,⟨(R u113 Z2724 113),(R (R Z7309 u82 82) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z3878,(R Z7695 u89 89),Z377⟩,⟨(R u96 Z1445 96),Z4924,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,Z6816,Z2168,Z2168⟩,⟨Z2993,(R (R Z7384 u116 116) u119 119),Z2993,Z2993⟩⟩,⟨⟨(R Z617 u74 74),Z4154,(R Z7793 u119 119),(R Z617 u74 74)⟩,⟨(R u32 Z1638 32),Z5314,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3192,(R (R Z7468 u77 77) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z989,Z4362,Z989,Z989⟩,⟨(R Z1865 u116 116),Z5800,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2429 112),(R Z7103 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,(R (R Z7548 u82 82) u119 119),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3467,(R (R Z7570 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4432,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1922,(R Z6114 u82 82),Z1922,Z1922⟩,⟨(R u112 Z2476 112),(R (R Z7124 u89 89) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z263,Z3735,(R (R Z7650 u21 21) u85 85),Z263⟩,⟨(R u10 Z1324 10),Z4654,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u48 Z2045 48),(R Z6734 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2785,Z7331,Z2785,Z2785⟩⟩,⟨⟨(R u10 Z470 10),Z4014,(R (R Z7720 u89 89) u116 116),(R u10 Z470 10)⟩,⟨Z1519,Z4989,Z1519,Z1519⟩,⟨Z2211,(R Z6844 u119 119),Z2211,Z2211⟩,⟨Z3054,(R (R Z7408 u77 77) u82 82),Z3054,Z3054⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4226,Z7831,(R (R Z718 u74 74) u77 77)⟩,⟨Z1725,Z5438,Z1725,Z1725⟩,⟨Z2333,(R (R Z7023 u116 116) u119 119),Z2333,Z2333⟩,⟨(R Z3258 u119 119),(R Z7499 u82 82),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z7591 u116 116),(R u65 Z68 65)⟩,⟨Z1154,Z4478,Z1154,Z1154⟩,⟨Z1955,Z6287,Z1955,Z1955⟩,⟨(R u113 Z2519 113),Z7147,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3828,(R (R Z7666 u21 21) u85 85),Z300⟩,⟨Z1376,Z4718,Z1376,Z1376⟩,⟨Z2084,(R Z6775 u119 119),Z2084,Z2084⟩,⟨Z2864,(R (R Z7347 u89 89) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z530,Z4066,(R Z7744 u119 119),Z530⟩,⟨(R u96 Z1557 96),Z5116,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2232,(R Z6895 u116 116),Z2232,Z2232⟩,⟨Z3109,(R (R (R Z7425 u21 21) u77 77) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z773 u77 77),Z4276,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R u48 Z2361 48),Z7066,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,(R (R Z7515 u82 82) u89 89),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3617,Z7613,Z159⟩,⟨(R u32 Z1209 32),Z4534,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1974,Z1974⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7170,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z342,Z3864,(R (R (R Z7682 u21 21) u85 85) u119 119),Z342⟩,⟨(R u32 Z1414 32),Z4828,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2135,(R Z6803 u82 82),Z2135,Z2135⟩,⟨Z2959,Z7370,Z2959,Z2959⟩⟩,⟨⟨(R Z564 u67 67),Z4110,(R Z7770 u116 116),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),Z5208,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2254 48),(R Z6951 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3156,(R Z7446 u77 77),Z3156,Z3156⟩⟩,⟨⟨Z936,Z4326,Z936,Z936⟩,⟨Z1828,Z5645,Z1828,Z1828⟩,⟨(R u48 Z2402 48),(R (R Z7091 u82 82) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R (R Z7533 u82 82) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3670,(R (R (R Z7633 u21 21) u85 85) u89 89),Z194⟩,⟨(R u96 Z1244 96),Z4590,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6557,Z2016,Z2016⟩,⟨Z2749,(R Z7313 u82 82),Z2749,Z2749⟩⟩,⟨⟨Z382,Z3882,(R (R Z7701 u89 89) u119 119),Z382⟩,⟨(R u96 Z1452 96),Z4938,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,(R (R Z6821 u21 21) u85 85),Z2183,Z2183⟩,⟨Z2999,(R Z7388 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z626,Z4166,(R Z7803 u116 116),Z626⟩,⟨(R u96 Z1644 96),Z5342,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2295,(R (R Z6975 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3202,(R (R Z7478 u77 77) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z993,Z4378,Z993,Z993⟩,⟨(R Z1869 u116 116),Z5966,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2433 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,(R (R Z7552 u82 82) u116 116),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3495,(R (R (R Z7574 u21 21) u85 85) u119 119),(R u1 Z36 1)⟩,⟨Z1113,Z4442,Z1113,Z1113⟩,⟨Z1929,Z6130,Z1929,Z1929⟩,⟨(R u112 Z2481 112),Z7130,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z277,Z3756,(R (R (R Z7654 u21 21) u85 85) u116 116),Z277⟩,⟨(R (R Z1355 u82 82) u89 89),Z4670,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2058 112),Z6739,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z2794 51),(R (R Z7335 u21 21) u85 85),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u10 Z476 10),Z4026,(R Z7724 u89 89),(R u10 Z476 10)⟩,⟨(R u32 Z1523 32),Z5015,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2217,(R Z6857 u116 116),Z2217,Z2217⟩,⟨Z3078,(R (R Z7412 u77 77) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z723 u74 74),Z4242,(R Z7836 u116 116),(R Z723 u74 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5442,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2343 u77 77),Z7028,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3262 u119 119),(R (R (R Z7503 u21 21) u82 82) u85 85),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7596,(R u1 Z92 1)⟩,⟨(R Z1174 u21 21),Z4490,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1959,(R Z6310 u77 77),Z1959,Z1959⟩,⟨(R u113 Z2554 113),(R Z7152 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3832,(R (R Z7670 u21 21) u85 85),Z308⟩,⟨Z1385,Z4734,Z1385,Z1385⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6781 u21 21) u77 77) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7351 u89 89),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4076,(R Z7750 u119 119),(R Z538 u9 9)⟩,⟨(R u96 Z1561 96),Z5122,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2236,Z6931,Z2236,Z2236⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7429 u21 21) u77 77) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4286,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1785 51),Z5620,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2375 112),(R Z7074 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,(R (R Z7519 u82 82) u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z180,Z3632,Z7617,Z180⟩,⟨(R u32 Z1216 32),Z4550,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1988,(R (R Z6466 u21 21) u85 85),Z1988,Z1988⟩,⟨(R u51 Z2637 51),(R Z7298 u77 77),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3870,(R (R Z7686 u21 21) u85 85),(R Z349 u67 67)⟩,⟨(R u32 Z1424 32),Z4862,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,Z6808,Z2144,Z2144⟩,⟨Z2973,Z7375,Z2973,Z2973⟩⟩,⟨⟨(R u10 Z581 10),Z4126,(R Z7778 u119 119),(R u10 Z581 10)⟩,⟨(R u96 Z1602 96),Z5236,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2261 48),(R Z6957 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,(R Z7453 u77 77),Z3179,Z3179⟩⟩,⟨⟨(R u51 Z946 51),Z4336,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1844,Z5679,Z1844,Z1844⟩,⟨(R u48 Z2406 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3412,(R Z7539 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3680,(R (R (R Z7638 u21 21) u85 85) u89 89),(R u1 Z205 1)⟩,⟨Z1255,Z4606,Z1255,Z1255⟩,⟨Z2025,(R Z6717 u82 82),Z2025,Z2025⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7317 u82 82),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z389,Z3886,(R (R Z7706 u89 89) u116 116),Z389⟩,⟨Z1466,Z4953,Z1466,Z1466⟩,⟨(R Z2187 u74 74),(R (R Z6827 u21 21) u85 85),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3018,(R Z7394 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z633,Z4182,(R Z7807 u116 116),Z633⟩,⟨(R u96 Z1649 96),Z5372,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2307,(R (R Z6979 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3207,(R (R Z7485 u77 77) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z1004,Z4390,Z1004,Z1004⟩,⟨(R (R Z1892 u33 33) u53 53),Z5990,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2437 112),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3449,(R (R Z7556 u82 82) u116 116),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7562 u82 82) u119 119),(R u65 Z20 65)⟩,⟨Z1015,Z4410,Z1015,Z1015⟩,⟨Z1901,(R Z6048 u82 82),Z1901,Z1901⟩,⟨(R u48 Z2460 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R (R Z7643 u21 21) u85 85),(R u65 Z233 65)⟩,⟨Z1307,Z4626,Z1307,Z1307⟩,⟨Z2030,Z6722,Z2030,Z2030⟩,⟨Z2776,Z7323,Z2776,Z2776⟩⟩,⟨⟨Z400,Z3986,(R (R Z7712 u89 89) u116 116),Z400⟩,⟨Z1489,Z4979,Z1489,Z1489⟩,⟨Z2199,(R (R Z6833 u89 89) u116 116),Z2199,Z2199⟩,⟨Z3035,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R Z643 u9 9),Z4202,(R (R Z7819 u116 116) u119 119),(R Z643 u9 9)⟩,⟨(R u96 Z1658 96),Z5431,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2315,Z6993,Z2315,Z2315⟩,⟨Z3232,(R Z7491 u82 82),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R Z7579 u89 89),(R u1 Z41 1)⟩,⟨Z1141,Z4454,Z1141,Z1141⟩,⟨Z1943,(R Z6234 u77 77),Z1943,Z1943⟩,⟨(R u113 Z2508 113),Z7136,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3762,(R (R Z7659 u21 21) u85 85),Z293⟩,⟨Z1363,Z4690,Z1363,Z1363⟩,⟨(R u112 Z2070 112),Z6766,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z2805 51),(R (R Z7340 u21 21) u85 85),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4046,Z7733,(R u10 (R Z484 u9 9) 10)⟩,⟨(R u32 Z1534 32),Z5089,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2225,(R Z6871 u116 116),Z2225,Z2225⟩,⟨(R Z3099 u116 116),(R Z7418 u77 77),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z747,Z4262,(R Z7841 u116 116),Z747⟩,⟨Z1753,Z5487,Z1753,Z1753⟩,⟨Z2348,(R (R Z7056 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R (R Z7508 u21 21) u82 82) u85 85) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7605,(R u1 Z104 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4510,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1967,(R (R Z6357 u82 82) u89 89),Z1967,Z1967⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R Z7159 u116 116) u119 119),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z323,Z3854,(R (R (R Z7675 u21 21) u85 85) u116 116),Z323⟩,⟨Z1406,Z4758,Z1406,Z1406⟩,⟨Z2122,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2122,Z2122⟩,⟨(R u113 Z2924 113),(R Z7358 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z548,Z4086,(R Z7757 u116 116),Z548⟩,⟨(R u32 Z1575 32),Z5150,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2241,(R Z6941 u77 77),Z2241,Z2241⟩,⟨Z3145,(R (R Z7435 u77 77) u89 89),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4302,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5628,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2386 112),(R Z7082 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R Z7524 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z186,Z3654,(R Z7622 u116 116),Z186⟩,⟨(R u96 Z1229 96),Z4564,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1998,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1998,Z1998⟩,⟨Z2648,(R Z7306 u77 77),Z2648,Z2648⟩⟩,⟨⟨Z357,Z3875,(R (R Z7691 u89 89) u116 116),Z357⟩,⟨(R u32 Z1432 32),Z4911,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2164,Z6813,Z2164,Z2164⟩,⟨Z2988,Z7381,Z2988,Z2988⟩⟩,⟨⟨(R Z613 u74 74),Z4142,(R Z7787 u119 119),(R Z613 u74 74)⟩,⟨(R u96 Z1607 96),Z5248,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),(R Z6965 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R Z7460 u77 77),Z3189,Z3189⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4350,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1853,Z5746,Z1853,Z1853⟩,⟨(R u48 Z2411 48),Z7100,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,(R Z7545 u82 82),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u65 Z28 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4424,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1918,Z6063,Z1918,Z1918⟩,⟨(R u112 Z2472 112),(R Z7121 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z256,Z3719,(R (R Z7647 u21 21) u85 85),Z256⟩,⟨(R u10 Z1315 10),Z4642,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u48 Z2039 48),Z6729,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,Z7327,Z2782,Z2782⟩⟩,⟨⟨Z405,Z4002,(R Z7717 u89 89),Z405⟩,⟨(R (R Z1516 u77 77) u85 85),Z4984,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2207,Z6839,Z2207,Z2207⟩,⟨(R Z3049 u115 115),(R (R (R Z7405 u77 77) u82 82) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u10 Z677 10),Z4214,(R Z7823 u119 119),(R u10 Z677 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5435,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2327,(R Z7016 u116 116),Z2327,Z2327⟩,⟨Z3249,(R Z7496 u82 82),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R (R Z7584 u89 89) u119 119),(R u1 Z45 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4470,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1951,Z6254,Z1951,Z1951⟩,⟨(R u113 Z2516 113),Z7143,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3823,(R (R (R Z7663 u21 21) u85 85) u119 119),Z297⟩,⟨Z1373,Z4706,Z1373,Z1373⟩,⟨(R u112 Z2076 112),Z6770,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2843,(R Z7344 u89 89),Z2843,Z2843⟩⟩,⟨⟨Z520,Z4060,Z7741,Z520⟩,⟨(R u96 Z1548 96),Z5101,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2229,(R (R Z6889 u21 21) u85 85),Z2229,Z2229⟩,⟨(R Z3104 u116 116),(R Z7422 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z768,Z4270,(R Z7849 u119 119),Z768⟩,⟨Z1761,Z5571,Z1761,Z1761⟩,⟨(R u48 Z2352 48),Z7061,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,(R (R Z7512 u82 82) u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z149,Z3614,Z7610,Z149⟩,⟨Z1201,Z4522,Z1201,Z1201⟩,⟨Z1971,(R (R Z6403 u21 21) u85 85),Z1971,Z1971⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7163 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z335,Z3861,(R (R Z7679 u21 21) u85 85),Z335⟩,⟨(R Z1410 u89 89),Z4800,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2131,(R Z6798 u82 82),Z2131,Z2131⟩,⟨(R u113 Z2936 113),Z7362,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4098,(R Z7765 u119 119),(R Z560 u67 67)⟩,⟨(R u32 Z1579 32),Z5196,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3153,(R (R Z7442 u77 77) u89 89),Z3153,Z3153⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4318,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1821,Z5634,Z1821,Z1821⟩,⟨(R u112 Z2390 112),(R Z7086 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,(R Z7528 u82 82),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3665,(R Z7628 u119 119),(R Z190 u67 67)⟩,⟨(R u96 Z1238 96),Z4578,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,(R Z6525 u89 89),Z2007,Z2007⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7310 u82 82),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z378,Z3879,(R Z7696 u89 89),Z378⟩,⟨(R u96 Z1446 96),Z4926,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2170,Z2170⟩,⟨Z2994,(R Z7385 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z620,Z4158,Z7796,Z620⟩,⟨(R u32 Z1640 32),Z5328,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2286 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3193,(R (R Z7470 u77 77) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z990,Z4366,Z990,Z990⟩,⟨Z1866,Z5954,Z1866,Z1866⟩,⟨(R u112 Z2430 112),Z7105,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,(R Z7549 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R (R Z7571 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z1095,Z4434,Z1095,Z1095⟩,⟨Z1923,(R Z6115 u82 82),Z1923,Z1923⟩,⟨(R u112 Z2477 112),(R Z7125 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z264,Z3739,(R (R Z7651 u21 21) u85 85),Z264⟩,⟨(R u10 Z1327 10),Z4658,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u48 Z2047 48),Z6735,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2786,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2786,Z2786⟩⟩,⟨⟨(R u10 Z471 10),Z4016,(R (R Z7721 u89 89) u116 116),(R u10 Z471 10)⟩,⟨(R u32 Z1520 32),Z4996,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2212,(R Z6850 u116 116),Z2212,Z2212⟩,⟨Z3073,(R (R Z7409 u77 77) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4230,Z7832,(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5439,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2335,(R Z7024 u116 116),Z2335,Z2335⟩,⟨(R Z3259 u119 119),(R Z7500 u82 82),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,(R Z7593 u119 119),(R u1 Z89 1)⟩,⟨Z1155,Z4482,Z1155,Z1155⟩,⟨Z1956,(R (R Z6294 u77 77) u82 82),Z1956,Z1956⟩,⟨(R u113 Z2520 113),(R Z7148 u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z302,Z3829,(R (R (R Z7667 u21 21) u85 85) u116 116),Z302⟩,⟨Z1378,Z4722,Z1378,Z1378⟩,⟨(R (R Z2105 u9 9) u33 33),Z6776,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2865,(R Z7348 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z531,Z4070,Z7745,Z531⟩,⟨(R u96 Z1558 96),Z5117,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2233,Z6896,Z2233,Z2233⟩,⟨Z3115,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z774 u77 77),Z4278,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨(R u48 Z2362 48),(R Z7069 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3324,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3618,(R Z7614 u119 119),Z160⟩,⟨(R u32 Z1210 32),Z4538,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1975,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1975,Z1975⟩,⟨(R u51 Z2634 51),(R Z7294 u77 77),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z346,Z3866,(R (R (R Z7683 u21 21) u85 85) u119 119),Z346⟩,⟨(R u32 Z1418 32),Z4829,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,(R Z6804 u82 82),Z2136,Z2136⟩,⟨Z2962,(R Z7371 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z565,Z4114,Z7771,Z565⟩,⟨(R u96 Z1599 96),Z5209,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2255 48),(R (R Z6953 u82 82) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3157,(R (R Z7449 u77 77) u119 119),Z3157,Z3157⟩⟩,⟨⟨Z941,Z4330,Z941,Z941⟩,⟨Z1834,Z5646,Z1834,Z1834⟩,⟨(R u48 Z2403 48),(R Z7092 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,(R (R Z7535 u82 82) u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3675,(R (R (R Z7634 u21 21) u85 85) u89 89),(R u1 Z195 1)⟩,⟨(R u96 Z1245 96),Z4594,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R Z6585 u119 119),Z2018,Z2018⟩,⟨Z2750,(R (R Z7314 u82 82) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z383,Z3883,(R Z7702 u89 89),Z383⟩,⟨(R u96 Z1456 96),Z4940,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2184 u74 74),(R (R Z6822 u21 21) u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3005,Z7391,Z3005,Z3005⟩⟩,⟨⟨Z627,Z4170,(R (R Z7804 u116 116) u119 119),Z627⟩,⟨(R u96 Z1645 96),Z5351,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2301,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2301,Z2301⟩,⟨Z3203,(R (R Z7479 u77 77) u119 119),Z3203,Z3203⟩⟩,⟨⟨Z999,Z4382,Z999,Z999⟩,⟨(R Z1870 u116 116),(R Z5970 u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2434 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3445,(R (R (R Z7553 u82 82) u116 116) u119 119),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3496,(R (R Z7575 u21 21) u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1114,Z4444,Z1114,Z1114⟩,⟨Z1930,Z6132,Z1930,Z1930⟩,⟨(R u112 Z2483 112),(R Z7131 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z286,Z3758,(R (R Z7655 u21 21) u85 85),Z286⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4674,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2061 112),Z6741,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,(R (R Z7336 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u10 Z478 10),Z4030,(R (R Z7727 u89 89) u119 119),(R u10 Z478 10)⟩,⟨(R u32 Z1530 32),Z5016,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2218,(R Z6863 u116 116),Z2218,Z2218⟩,⟨Z3081,(R Z7413 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z724,Z4246,(R (R Z7837 u116 116) u119 119),Z724⟩,⟨Z1749,Z5450,Z1749,Z1749⟩,⟨(R Z2344 u77 77),Z7029,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,Z7598,(R u1 Z99 1)⟩,⟨Z1180,Z4494,Z1180,Z1180⟩,⟨Z1960,(R Z6311 u77 77),Z1960,Z1960⟩,⟨(R u113 Z2556 113),(R Z7154 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3842,(R (R Z7671 u21 21) u85 85),Z309⟩,⟨Z1395,Z4737,Z1395,Z1395⟩,⟨Z2110,(R Z6784 u77 77),Z2110,Z2110⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7352 u89 89),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z539,Z4078,Z7752,Z539⟩,⟨Z1570,Z5123,Z1570,Z1570⟩,⟨Z2237,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2237,Z2237⟩,⟨Z3134,(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4288,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5621,Z1796,Z1796⟩,⟨(R u112 Z2376 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,(R (R Z7520 u82 82) u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z182,Z3635,(R Z7618 u116 116),Z182⟩,⟨(R u32 Z1218 32),Z4554,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1989,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1989,Z1989⟩,⟨(R u51 Z2638 51),(R Z7299 u77 77),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3871,(R (R Z7687 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z4863,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u10 Z2145 10),Z6809,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2978,Z7376,Z2978,Z2978⟩⟩,⟨⟨Z590,Z4128,Z7780,Z590⟩,⟨(R u96 Z1603 96),Z5237,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R Z7454 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R u51 Z954 51),Z4338,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1845,Z5686,Z1845,Z1845⟩,⟨(R u48 Z2407 48),(R Z7096 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3417,(R (R Z7540 u82 82) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3684,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u1 Z207 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4610,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2026 u119 119),Z6718,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2762,(R Z7318 u82 82),Z2762,Z2762⟩⟩,⟨⟨Z391,Z3974,(R Z7707 u89 89),Z391⟩,⟨Z1478,Z4959,Z1478,Z1478⟩,⟨(R Z2188 u74 74),(R (R Z6828 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u51 Z3019 51),Z7395,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z634,Z4186,(R Z7808 u119 119),Z634⟩,⟨(R u96 Z1650 96),Z5389,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2309,(R (R Z6981 u21 21) u85 85),Z2309,Z2309⟩,⟨Z3208,(R Z7487 u77 77),Z3208,Z3208⟩⟩,⟨⟨Z1005,Z4394,Z1005,Z1005⟩,⟨(R (R Z1894 u33 33) u53 53),Z6030,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u48 Z2456 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3451,(R (R Z7557 u82 82) u119 119),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40152 ok40152)
