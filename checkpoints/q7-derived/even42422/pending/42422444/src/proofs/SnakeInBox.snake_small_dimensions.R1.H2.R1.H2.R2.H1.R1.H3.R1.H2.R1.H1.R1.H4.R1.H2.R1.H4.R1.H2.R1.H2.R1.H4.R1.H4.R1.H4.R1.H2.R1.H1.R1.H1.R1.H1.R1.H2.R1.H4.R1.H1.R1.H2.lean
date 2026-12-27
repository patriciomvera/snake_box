import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s30667 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9298113875234985246772) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 1157560357318737988) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 945838394650017814) (lf 1744981) (lf 1744981)) (node (lf 68177976049722) (lf 134150754353268) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 7674638256168252850316) (lf 9298239989218691383372) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 747672307484491784) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 135249460641902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522857) (lf 1044926380263669798) (lf 3522857) (lf 3522857))) (node (node (lf 10478164998020239958036) (lf 141296371974152) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1515681) (lf 945830695921139720) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 1098993765584617492) (lf 14967070927) (lf 14967070927)) (lf 9371765723749927010320)) (node (node (lf 57727112224777) (lf 891795198249058326) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 90169349603364) (lf 745551) (lf 745551)) (node (lf 62129856946281) (lf 9076743922658138800150) (lf 62129856946281) (lf 62129856946281)) (lf 9372026939125384740892))) (node (node (node (lf 39585103151113) (lf 9150512902146787754038) (lf 39585103151113) (lf 39585103151113)) (node (lf 4094074917) (lf 141301338030162) (lf 4094074917) (lf 4094074917)) (node (lf 121510330785989) (lf 135250266144886) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243728959) (lf 9002893903664964468772) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 47830836387863) (lf 8855419056655101018196) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 8559964864919107715080) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 90170288537620) (lf 16711885001) (lf 16711885001)) (node (lf 3522881) (lf 9076689904751377694788) (lf 3522881) (lf 3522881))) (node (node (lf 122606218043535) (lf 17248125036) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924391109) (lf 115458251522130) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 135248118464532) (lf 1827025) (lf 1827025)) (lf 7822230218754297856024)) (node (node (lf 128105521160357) (lf 107762945310788) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 1044942875085570116) (lf 1695823) (lf 1695823)) (node (lf 68177774944308) (lf 1044925283839049764) (lf 68177774944308) (lf 68177774944308)) (lf 7379535391378320605224))) (node (node (node (lf 86321394720901) (lf 8855364999165921312826) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655831) (lf 78074721927176) (lf 3825655831) (lf 3825655831)) (node (lf 52232641470535) (lf 91268995448870) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105597) (lf 1044925280886259748) (lf 2105597) (lf 2105597))) (node (node (lf 963857191877664914) (lf 9372063002007264231514) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091037) (lf 6125057697579801018376) (lf 16980091037) (lf 16980091037)) (node (lf 122060489244826) (lf 90167201529876) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440993) (lf 9002956972751445442630) (lf 3440993) (lf 3440993))) (node (node (lf 3489988645) (lf 141302814589032) (lf 3489988645) (lf 3489988645)) (node (lf 14362984647) (lf 9396142100) (lf 14362984647) (lf 14362984647)) (node (lf 62129453998121) (lf 8560027923010472411158) (lf 62129453998121) (lf 62129453998121)) (lf 9150666008041444212760)) (node (node (lf 59927477723173) (lf 891802894830452772) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965263) (lf 1098993767195508818) (lf 7583965263) (lf 7583965263)) (node (lf 69277286588470) (lf 945863684222763076) (lf 69277286588470) (lf 69277286588470)) (lf 9372062974519473537064))) (node (node (node (lf 113810124972175) (lf 9371873840927309676616) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974287311014) (lf 675618018558132232) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415255) (lf 1044950571801182290) (lf 135804250415255) (lf 135804250415255)) (node (lf 3424537) (lf 9002893904764476096550) (lf 3424537) (lf 3424537))) (node (node (lf 972878685320454280) (lf 1157507576733286408) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 9002758780282980319240) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1044942872669356052) (lf 16980353237) (lf 16980353237)) (node (lf 3539321) (lf 1108000964973805650) (lf 3539321) (lf 3539321))) (node (node (lf 100617059377319) (lf 127554154201108) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 90170289389604) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 7748515298953851863062) (lf 68727060930605) (lf 68727060930605)) (lf 7896026204447548293148)) (node (node (lf 11879702671) (lf 1157552658723962918) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 90169483231252) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 1098993768135032914) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9298140892434703007788)))) (node (node (node (node (lf 13221568645) (lf 9371927873127721943092) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 141300532609094) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045651) (lf 1098960781980893206) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727732019293) (lf 7748380198661611896868) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161207443) (lf 9372081008709192351820) (lf 14161207443) (lf 14161207443)) (node (lf 12416524441) (lf 1044909887320129544) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 84672461848596) (lf 5973385289) (lf 5973385289)) (node (lf 3506477) (lf 1044926381203193894) (lf 3506477) (lf 3506477))) (node (node (lf 990895282853224602) (lf 17248124948) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105505) (lf 9076842994153359736840) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 127550731649044) (lf 17114587351) (lf 17114587351)) (lf 9372026932528314974224)) (node (node (lf 97318121824421) (lf 1157552657650221078) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315529805) (lf 90169349718052) (lf 7315529805) (lf 7315529805)) (node (lf 111225898279995991998988336) (lf 1044917585110171670) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 8855256897381701435422))) (node (node (node (lf 92919001325701) (lf 9298122883533751631926) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987297813) (lf 1157560359734657128) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 891802895702868004) (lf 134705007206597) (lf 134705007206597)) (node (lf 115457138711704186634616894) (lf 8560181053094384680996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47281013456919) (lf 8855419057754612645974) (lf 47281013456919) (lf 47281013456919)) (node (lf 4094009373) (lf 675614719083724808) (lf 4094009373) (lf 4094009373)) (node (lf 6241869907) (lf 115459056353300) (lf 6241869907) (lf 6241869907)) (node (lf 3539273) (lf 945863681269973060) (lf 3539273) (lf 3539273))) (node (node (lf 270367) (lf 10805674106) (lf 270367) (lf 270367)) (node (lf 116561924366468) (lf 134149949194356) (lf 116561924366468) (lf 116561924366468)) (node (lf 1810641) (lf 891797398681600022) (lf 1810641) (lf 1810641)) (lf 8043600154838469885976)) (node (node (lf 8560118009301034123428) (lf 141302814687336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449862223) (lf 1107993269868871748) (lf 7449862223) (lf 7449862223)) (node (lf 136905641074869) (lf 1107975678622351396) (lf 136905641074869) (lf 136905641074869)) (lf 9371846801737359360040))) (node (node (node (lf 112710479126669) (lf 8043744288718243676218) (lf 112710479126669) (lf 112710479126669)) (node (lf 7986470967) (lf 738667313829806088) (lf 7986470967) (lf 7986470967)) (node (lf 47834326425623) (lf 91268995563558) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 90167336337444) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 9372081028500401651824) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 8560027915313891016712) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 90168141053972) (lf 8389369947) (lf 8389369947)) (node (lf 3539297) (lf 1044943973389238342) (lf 3539297) (lf 3539297))) (node (node (lf 99517145063557) (lf 141303754113142) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 84672462815254) (lf 57729259987013) (lf 57729259987013)) (node (lf 61579698176040) (lf 9076536757075279380502) (lf 61579698176040) (lf 61579698176040)) (lf 9372062965723380514840)) (node (node (lf 11879686309) (lf 141298250907684) (lf 11879686309) (lf 11879686309)) (node (lf 5436448785) (lf 127552744964200) (lf 5436448785) (lf 5436448785)) (node (lf 139654621749462) (lf 1098986071553638468) (lf 139654621749462) (lf 139654621749462)) (lf 7896026213243641315372))) (node (node (node (lf 113260302041231) (lf 9298239987019668127816) (lf 113260302041231) (lf 113260302041231)) (node (lf 1107989974220062870) (lf 882783601417551880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116164807) (lf 1108000966584483922) (lf 135804116164807) (lf 135804116164807)) (node (lf 3375389) (lf 8560181054193896308774) (lf 3375389) (lf 3375389))) (node (node (lf 120407060603027) (lf 738678858701897736) (lf 120407060603027) (lf 120407060603027)) (node (lf 466993) (lf 7748515291257270468616) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 1107993268392067092) (lf 16980353181) (lf 16980353181)) (lf 3473789)) (node (node (lf 12215189671) (lf 10805428244) (lf 12215189671) (lf 12215189671)) (node (lf 128106595147913) (lf 115459056828498) (lf 128106595147913) (lf 128106595147913)) (node (lf 68177238007852) (lf 9002893895968383074326) (lf 68177238007852) (lf 68177238007852)) (lf 7822338307344378200092)) (node (node (lf 12819226767) (lf 141298385141798) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 115458251046932) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775456441) (lf 127553684488296) (lf 136905775456441) (lf 136905775456441)) (lf 9372080991117006307372)))) (node (node (node (node (lf 882795696314450053) (lf 9297996782744185028662) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16174686377) (lf 1157560357452955718) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 91269801033766) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 9002758795676143108132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 9371909873022863589454) (lf 46731190542357) (lf 46731190542357)) (node (lf 8254890043) (lf 1107960283042840584) (lf 8254890043) (lf 8254890043)) (node (lf 8120901657) (lf 891795194289242132) (lf 8120901657) (lf 8120901657)) (node (lf 3424565) (lf 1098969576329035814) (lf 3424565) (lf 3424565))) (node (node (lf 1288081172622204950) (lf 90170759151652) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 46184589230149) (lf 9076897037348888281096) (lf 46184589230149) (lf 46184589230149)) (node (lf 17114587295) (lf 7382859796) (lf 17114587295) (lf 17114587295)) (lf 9371648634557661675544)) (node (node (lf 97318121824393) (lf 1157559254720086038) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285802504260) (lf 1044926382411153446) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 140753663492272) (lf 82471560265750) (lf 140753663492272) (lf 140753663492272)) (lf 8043708244528061857822))) (node (node (node (lf 110511187435657) (lf 9150666024534118629430) (lf 110511187435657) (lf 110511187435657)) (node (lf 103366442524836) (lf 141303753916524) (lf 103366442524836) (lf 103366442524836)) (node (lf 1098997070630109380) (lf 90169483837476) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153061708849987774) (lf 9076689887159191650340) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 118207768879251) (lf 9298239994716249522262) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 891797397742075912) (lf 12685107373) (lf 12685107373)) (node (lf 12765696389844770185298) (lf 134150754304020) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3359055) (lf 107760327688260) (lf 3359055) (lf 3359055))) (node (node (lf 1319071) (lf 88520753528854) (lf 1319071) (lf 1319071)) (node (lf 5235081287) (lf 10335911956) (lf 5235081287) (lf 5235081287)) (node (lf 2105561) (lf 84672462569494) (lf 2105561) (lf 2105561)) (lf 9298077831044803428376)) (node (node (lf 8560118009301034107016) (lf 17248239726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122059751022790) (lf 108861047275590) (lf 122059751022790) (lf 122059751022790)) (node (lf 138554908508340) (lf 945847191548346406) (lf 138554908508340) (lf 138554908508340)) (lf 9371873823335123632168))) (node (node (node (lf 112711552966797) (lf 8855419042361449857082) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 945832896689225736) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 107761669865540) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 90168141660196) (lf 3383707) (lf 3383707))) (node (node (lf 84628054252200188107210760) (lf 141303619682337) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 9076536749378697986056) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1044926379994693652) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1107994367904038982) (lf 3482023) (lf 3482023))) (node (node (lf 98967322140804) (lf 90168610816020) (lf 98967322140804) (lf 98967322140804)) (node (lf 57729259970569) (lf 891795198987255830) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 7748380190965030502422) (lf 132506789159081) (lf 132506789159081)) (lf 8855211860285916020764)) (node (node (lf 12684992653) (lf 882796795087323174) (lf 12684992653) (lf 12684992653)) (node (lf 4132435506966810918928) (lf 134149814780012) (lf 4132435506966810918928) (lf 4132435506966810918928)) (node (lf 1144050661371592886) (lf 1044943975536721990) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9150503889449974857772))) (node (node (node (lf 1225023082331373585) (lf 9298086866831360507980) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 3825639465) (lf 78074453262344) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1099005861957632104) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490077) (lf 9076689888258703278118) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 1157533965012746248) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 9076680864566774104072) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 108858899480596) (lf 6376087583) (lf 6376087583)) (lf 3506559)) (node (node (lf 31338833174565) (lf 10805526548) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 134150754500724) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574767) (lf 891795196839772182) (lf 69826572574767) (lf 69826572574767)) (lf 9371864809538799108124)) (node (node (lf 3288719401) (lf 91268123148326) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 134149948997652) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302006923448) (lf 10335666284) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9371927869829187059758)))) (node (node (node (node (lf 40134926082057) (lf 9298077847537477845046) (lf 40134926082057) (lf 40134926082057)) (node (lf 475188) (lf 1157552661676752978) (lf 475188) (lf 475188)) (node (lf 102762974726248130400632852) (lf 127553684750440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754468700348) (lf 7748515306650433257508) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 46182978224149) (lf 9371927887421373104206) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819325083) (lf 6124994647185017716744) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 82470754238484) (lf 14564384921) (lf 14564384921)) (node (lf 3375425) (lf 1098969576731738150) (lf 3375425) (lf 3375425))) (node (node (lf 87421577519247) (lf 141300398653508) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 90169484083236) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 134148204118036) (lf 729169) (lf 729169)) (lf 8855193843688383250456)) (node (node (lf 128104447402121) (lf 90170288537633) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362968211596) (lf 1107976777194455078) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727597867093) (lf 747687708432056356) (lf 68727597867093) (lf 68727597867093)) (lf 9372080983420424912926))) (node (node (node (lf 900803498022609028) (lf 8043699252721969889338) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134153036538020) (lf 17247977582) (lf 134153036538020) (lf 134153036538020)) (node (lf 48934106587207) (lf 882796795959738406) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056893) (lf 945846089083928612) (lf 1056893) (lf 1056893))) (node (node (lf 118208171532435) (lf 9150666044325327929434) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 84671523045384) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867162) (lf 882795691481792532) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3539287) (lf 1107993268660912196) (lf 3539287) (lf 3539287))) (node (node (lf 1351717) (lf 91268995620902) (lf 1351717) (lf 1351717)) (node (lf 117661570236615) (lf 108861046964244) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445732885817342951584) (lf 6125057705276382412822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 8043744270026546003992)) (node (node (lf 1532079) (lf 17248239738) (lf 1532079) (lf 1532079)) (node (lf 999913480378695822) (lf 108861047390278) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511223) (lf 1098969578879221798) (lf 69827109511223) (lf 69827109511223)) (lf 9150666016837537234984))) (node (node (node (lf 918828892453732493) (lf 9372026955618059157562) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642742935) (lf 1098955284020101128) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415315) (lf 107761669980228) (lf 135804250415315) (lf 135804250415315)) (node (lf 3457297) (lf 7748515307749944885286) (lf 3457297) (lf 3457297))) (node (node (lf 828750302635278472) (lf 78074453434376) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325179) (lf 7748380183268449107976) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1107976775717404692) (lf 14832853197) (lf 14832853197)) (node (lf 3424633) (lf 1044950569653698642) (lf 3424633) (lf 3424633))) (node (node (lf 29689901285415) (lf 141300398063636) (lf 29689901285415) (lf 29689901285415)) (node (lf 114912455614661) (lf 82472768225302) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033337000) (lf 9002758787979561713686) (lf 131957033337000) (lf 131957033337000)) (lf 7822230220953321111580)) (node (node (lf 1433647) (lf 945847186716147745) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1108019658147938420) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950943320) (lf 108861986914374) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 8043744281021662281772))) (node (node (node (lf 97316511015053) (lf 8855419052257054507084) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 78074453377032) (lf 8120639513) (lf 8120639513)) (node (lf 8191327264458147414166) (lf 134149948997740) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522847) (lf 945847188595556390) (lf 3522847) (lf 3522847))) (node (node (lf 981886983818403986) (lf 1157552656710696968) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548465) (lf 9076689871766028861448) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 108859839004692) (lf 8523604047) (lf 8523604047)) (lf 7527028265980833103888)) (node (node (lf 57727649128487) (lf 882787994900373526) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 882795696313892900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69276749652014) (lf 8560235088593331830806) (lf 69276749652014) (lf 69276749652014)) (lf 8855419025868775440412)) (node (node (lf 7583703085) (lf 1157552660737228868) (lf 7583703085) (lf 7583703085)) (node (lf 981902380739747986) (lf 738672811790598166) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727731871803) (lf 134150754304110) (lf 68727731871803) (lf 68727731871803)) (lf 7822338320538517733428))))) (node (node (node (node (node (lf 1196164) (lf 8855419039062914973748) (lf 1196164) (lf 1196164)) (node (lf 11879702697) (lf 141300398506052) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 1044917586452348950) (lf 48933972369477) (lf 48933972369477)) (node (lf 69277487677498) (lf 135250265981046) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 7674638256168252850312) (lf 9372026965513663807564) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 882780298318872584) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1108019658282156148) (lf 5973401685) (lf 5973401685)) (node (lf 3375405) (lf 1044926380397887526) (lf 3375405) (lf 3375405))) (node (node (lf 103914386186381) (lf 10805690508) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 9002956938666584981512) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 1108000964973576212) (lf 17114587355) (lf 17114587355)) (lf 9371864802941729341456)) (node (node (lf 57727649128457) (lf 1157533965952270358) (lf 57727649128457) (lf 57727649128457)) (node (lf 6040436812) (lf 90169349619748) (lf 6040436812) (lf 6040436812)) (node (lf 62129856946257) (lf 1044917584170647574) (lf 62129856946257) (lf 62129856946257)) (lf 9372080982320913285148))) (node (node (node (lf 84122371432581) (lf 9371873831031705026614) (lf 84122371432581) (lf 84122371432581)) (node (lf 3557072917) (lf 141302814310504) (lf 3557072917) (lf 3557072917)) (node (lf 134705007206611) (lf 10335928442) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243663455) (lf 9076680879959936892964) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 47832447000599) (lf 9298140914424935563348) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 675614718144200712) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 91269800181780) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 891820486546735172) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 17248125038) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954875284611965060) (lf 127552879427688) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105567) (lf 738675011350724630) (lf 2105567) (lf 2105567)) (lf 8043591147639215128600)) (node (node (lf 128104447385737) (lf 141300398768196) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 107761535647812) (lf 5436465223) (lf 5436465223)) (node (lf 65978550091828) (lf 90170289127460) (lf 65978550091828) (lf 65978550091828)) (lf 8855274917277769089064))) (node (node (node (lf 95117487743109) (lf 9298086856935755857978) (lf 95117487743109) (lf 95117487743109)) (node (lf 7986421815) (lf 76974940913672) (lf 7986421815) (lf 7986421815)) (node (lf 65427317907539) (lf 91268995465254) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105593) (lf 9003056033251550101540) (lf 2105593) (lf 2105593))) (node (node (lf 963870386017198226) (lf 9372081016405773746266) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341815) (lf 7231862342004387381256) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 90167335747604) (lf 1810525) (lf 1810525)) (node (lf 3473761) (lf 9076743949046417866822) (lf 3473761) (lf 3473761))) (node (node (lf 3490021413) (lf 17248141422) (lf 3490021413) (lf 3490021413)) (node (lf 1646665) (lf 134149814779924) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 738672809508896790) (lf 66527500509225) (lf 66527500509225)) (lf 9298239960631389061144)) (node (node (lf 1351112876781576228) (lf 945846092506480676) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5436465169) (lf 1108000966450266194) (lf 5436465169) (lf 5436465169)) (node (lf 65978684325942) (lf 1044942876025094212) (lf 65978684325942) (lf 65978684325942)) (lf 9372080988917983051816))) (node (node (node (lf 113811198713999) (lf 8855419050058031251528) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 84671925911560) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631495) (lf 115458251259986) (lf 122609976631495) (lf 122609976631495)) (node (lf 3473689) (lf 9076680881059448520742) (lf 3473689) (lf 3473689))) (node (node (lf 87421711769747) (lf 84671522414600) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325167) (lf 9076545756577952743432) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 107759387836436) (lf 14832803997) (lf 14832803997)) (lf 3375485)) (node (node (lf 100067236446375) (lf 141302814277652) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614601) (lf 91269801017382) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 8560172038198548529174) (lf 62129722466349) (lf 62129722466349)) (lf 9371765730346996776988)) (node (node (lf 97318524477583) (lf 91266713174049) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 91268994875412) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554793) (lf 1108000967389790290) (lf 136905775554793) (lf 136905775554793)) (lf 9371927868729675431980)))) (node (node (node (node (lf 11074117765) (lf 9372026952319524274228) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 141300532625478) (lf 11879686289) (lf 11879686289)) (node (lf 51132995624981) (lf 1107967981235650582) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732019261) (lf 8560036937906308562980) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 8043744299713359953998) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 74774038609928) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 738672804676943892) (lf 8120901717) (lf 8120901717)) (node (lf 3359023) (lf 91266847965222) (lf 3359023) (lf 3359023))) (node (node (lf 990895282853224588) (lf 88520753512470) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 1044909888528777224) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 1099005860212703252) (lf 14967038111) (lf 14967038111)) (lf 9372062961325334003728)) (node (node (lf 101716168335525) (lf 88520753250326) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241755205) (lf 882796795825520678) (lf 6241755205) (lf 6241755205)) (node (lf 111225898279995991730552880) (lf 82470754942998) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371765731446508404766))) (node (node (node (lf 110511187370117) (lf 9371909859828724056118) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593222676) (lf 141302814425192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 945846091231412260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310257855) (lf 891802893421166628) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47282624069655) (lf 9298140915524447191126) (lf 47282624069655) (lf 47282624069655)) (node (lf 8389107757) (lf 738675010411200520) (lf 8389107757) (lf 8389107757)) (node (lf 8255152219) (lf 127553684439060) (lf 8255152219) (lf 8255152219)) (node (lf 3391821) (lf 9076743947946906239044) (lf 3391821) (lf 3391821))) (node (node (lf 270365) (lf 17248125050) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 135249460822134) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 945840594210144278) (lf 2105565) (lf 2105565)) (lf 8855256894083166552088)) (node (node (lf 8560081976655523119240) (lf 10805788780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920488879407095878) (lf 107761535762500) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 138555110105300) (lf 90170289242148) (lf 138555110105300) (lf 138555110105300)) (lf 8855355982071061905448))) (node (node (node (lf 112711552868493) (lf 8855401027962940342330) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691307031) (lf 747674513084563464) (lf 3691307031) (lf 3691307031)) (node (lf 65426781003799) (lf 891820487888912452) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 1107975676206350372) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 9372081032898448162936) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 738665112927502344) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 882796790993436692) (lf 6241820749) (lf 6241820749)) (node (lf 3375473) (lf 108859034009670) (lf 3375473) (lf 3375473))) (node (node (lf 99517413499013) (lf 17248141434) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 738672811656380438) (lf 40136939708425) (lf 40136939708425)) (node (lf 65977744687144) (lf 738672810448420886) (lf 65977744687144) (lf 65977744687144)) (lf 9372080980121890029592)) (node (node (lf 11879686285) (lf 1157559255659610148) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 1108013061078171752) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749430) (lf 1107993270808395844) (lf 139654621749430) (lf 139654621749430)) (lf 9371765739143089799212))) (node (node (node (lf 113261375783055) (lf 9372026963314640552008) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825655861) (lf 891790800672309256) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 115458251374674) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391773) (lf 891803992932794406) (lf 3391773) (lf 3391773))) (node (node (lf 120409073885339) (lf 747686057956655112) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 8560172030501967134728) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298154428528259072156) (lf 107760327360532) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3506557)) (node (node (lf 12215238823) (lf 17247879188) (lf 12215238823) (lf 12215238823)) (node (lf 128107132035269) (lf 127553684734056) (lf 128107132035269) (lf 128107132035269)) (node (lf 61579966644268) (lf 9076680872263355498518) (lf 61579966644268) (lf 61579966644268)) (lf 7896125283639350624284)) (node (node (lf 105015105872015) (lf 1157559255793827878) (lf 105015105872015) (lf 105015105872015)) (node (lf 5772050515) (lf 127552879132692) (lf 5772050515) (lf 5772050515)) (node (lf 136905641238745) (lf 1099005862762938472) (lf 136905641238745) (lf 136905641238745)) (lf 8043699246124900122670)))) (node (node (node (node (lf 1122313) (lf 9371846809433940754486) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 108862456676422) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 107762475450436) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852675792886373586534460) (lf 9076545771971115532324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801155093) (lf 8855419053356566134862) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254906427) (lf 74774978134024) (lf 8254906427) (lf 8254906427)) (node (lf 14564384981) (lf 945838390622994452) (lf 14564384981) (lf 14564384981)) (node (lf 3359031) (lf 1107976775717994534) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613844549654) (lf 141298251169828) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 5100863557) (lf 9530605588) (lf 5100863557) (lf 5100863557)) (node (lf 778333) (lf 134148204101652) (lf 778333) (lf 778333)) (lf 8043492068447412797464)) (node (node (lf 128104984289447) (lf 1157560354231730198) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 91268861231142) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663295664) (lf 9076897045045469675542) (lf 140753663295664) (lf 140753663295664)) (lf 8855419026968287068190))) (node (node (node (lf 110512261177481) (lf 9372026953419035902006) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 17247977580) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 1098968478562287652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754602934462) (lf 891802894360690724) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 118208171548823) (lf 9372026971011221946454) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107357) (lf 945840593270620168) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 135250265948180) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391829) (lf 1098986069003452484) (lf 3391829) (lf 3391829))) (node (node (lf 1319069) (lf 10805788814) (lf 1319069) (lf 1319069)) (node (lf 5771952199) (lf 90169349013524) (lf 5771952199) (lf 5771952199)) (node (lf 1777825) (lf 1098962981541019670) (lf 1777825) (lf 1777825)) (lf 9371864807339775852568)) (node (node (lf 12550791341) (lf 135250266038390) (lf 12550791341) (lf 12550791341)) (node (lf 999913480378695822) (lf 108861047291974) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135043461982617780) (lf 1044926383350677542) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371909852132142661672))) (node (node (node (lf 774704907479523460) (lf 9150566947541339553850) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93696104730989123407757334) (lf 1044912088491556872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 107761669881924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375377) (lf 9076897052742051069988) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107194376) (lf 17247977505) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 738665113867026440) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 91266713174036) (lf 6241755165) (lf 6241755165)) (node (lf 3506545) (lf 108859839332422) (lf 3506545) (lf 3506545))) (node (node (lf 98967590576260) (lf 141298250317844) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729796874249) (lf 945838394515800086) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 8560036930209727168534) (lf 136904835670185) (lf 136904835670185)) (lf 9297933718055750565916)) (node (node (lf 97318390243469) (lf 891803990382395425) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 135249326424172) (lf 14027448525) (lf 14027448525)) (node (lf 139654554370230) (lf 108861986799686) (lf 139654554370230) (lf 139654554370230)) (lf 9371864818334892130348))) (node (node (node (lf 10035389090458612408328) (lf 8043735291414593568844) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3825639449) (lf 78074453278728) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 1108013061212389480) (lf 135804653068439) (lf 135804653068439)) (node (lf 3359007) (lf 891803993872318502) (lf 3359007) (lf 3359007))) (node (node (lf 837756402579759250) (lf 945844441561317384) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564833) (lf 882780301943144456) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 108859033698324) (lf 6376054863) (lf 6376054863)) (lf 9371630615761105649680)) (node (node (lf 22542605918217) (lf 17247977492) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 135250266128502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856700463) (lf 891795196973989910) (lf 62129856700463) (lf 62129856700463)) (lf 9371900838335818137628)) (node (node (lf 7583703087) (lf 141298385240102) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 135249460641812) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854496202495295672) (lf 134150754304108) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9372026949020989390894)))) (node (node (node (node (lf 21991843299337) (lf 9371864823832450269238) (lf 21991843299337) (lf 21991843299337)) (node (lf 475190) (lf 141301337915474) (lf 475190) (lf 475190)) (node (lf 102762974726248130400518164) (lf 10335928428) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 8560172045895129923620) (lf 2089087) (lf 2089087))) (node (node (lf 46182978256917) (lf 9298239990318203011150) (lf 46182978256917) (lf 46182978256917)) (node (lf 104466222637210) (lf 7231799291609604079624) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 1098960780235292692) (lf 14564368585) (lf 14564368585)) (node (lf 3408193) (lf 1107976775986495526) (lf 3408193) (lf 3408193))) (node (node (lf 122606218076311) (lf 115459526590546) (lf 122606218076311) (lf 122606218076311)) (node (lf 112713432342661) (lf 91268995711014) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194915959185433296928) (lf 135247849963540) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7527046284777389129752)) (node (node (lf 97318121808009) (lf 90170759266340) (lf 97318121808009) (lf 97318121808009)) (node (lf 120960239378572) (lf 91268861345830) (lf 120960239378572) (lf 120960239378572)) (node (lf 68727597867061) (lf 882795697253416996) (lf 68727597867061) (lf 68727597867061)) (lf 8855211866882985787432))) (node (node (node (lf 900812294115631236) (lf 9298077849736501100602) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1098981675520925860) (lf 1157560360539963508) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587159) (lf 891803995214495782) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056889) (lf 9002956954059747770404) (lf 1056889) (lf 1056889))) (node (node (lf 118209782145171) (lf 9298239996915272777818) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 1098962980601495560) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253867162) (lf 891802890870751252) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359067) (lf 8560235114981610897478) (lf 3359067) (lf 3359067))) (node (node (lf 29140078370853) (lf 141298385403942) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 115458116829204) (lf 117661570236615) (lf 117661570236615)) (node (lf 1908841) (lf 7231862349700968775702) (lf 1908841) (lf 1908841)) (lf 9371909843336049639448)) (node (node (lf 12483674284) (lf 747687708901818404) (lf 12483674284) (lf 12483674284)) (node (lf 122059683840142) (lf 1044950571666964562) (lf 122059683840142) (lf 122059683840142)) (node (lf 66528440148023) (lf 1107976778133979174) (lf 66528440148023) (lf 66528440148023)) (lf 9298239969427482083368))) (node (node (node (lf 918828892453707908) (lf 9372080998813587701818) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802505322663) (lf 1107962483274858504) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 1044943974731415622) (lf 119311441748119) (lf 119311441748119)) (node (lf 3490065) (lf 8560172046994641551398) (lf 3490065) (lf 3490065))) (node (node (lf 972865490711134344) (lf 141296774742024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819292335) (lf 8560036922513145774088) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 91267652698132) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 9076843034835289964626) (lf 3449251) (lf 3449251))) (node (node (lf 3087335463) (lf 141300532297748) (lf 3087335463) (lf 3087335463)) (node (lf 119310502125765) (lf 1098960781846675478) (lf 119310502125765) (lf 119310502125765)) (node (lf 136355079848104) (lf 9076545764274534137878) (lf 136355079848104) (lf 136355079848104)) (lf 9297969746852769595420)) (node (node (lf 1360121175547961382) (lf 945847192018108454) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027432137) (lf 135249326456950) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950943288) (lf 1044950572606488658) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 9371909854331165917228))) (node (node (node (lf 114908697059465) (lf 9298140910026889052236) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 675614712372822024) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 135249460641900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424553) (lf 9002956955159259398182) (lf 3424553) (lf 3424553))) (node (node (lf 981886983952621714) (lf 141296371859464) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1548449) (lf 891787501197901832) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1044950569250865172) (lf 6375989279) (lf 6375989279)) (lf 8855193839290336739344)) (node (node (lf 31338833174537) (lf 882794047717539862) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107553869) (lf 891802895568650276) (lf 6107553869) (lf 6107553869)) (node (lf 61580100878382) (lf 945838392368316438) (lf 61580100878382) (lf 61580100878382)) (lf 9298140883638609985564)) (node (node (lf 3288670225) (lf 141300398391364) (lf 3288670225) (lf 3288670225)) (node (lf 117661972979858) (lf 747680011045355542) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827243499579) (lf 135250265948270) (lf 69827243499579) (lf 69827243499579)) (lf 9371864822732938641460))))) (node (node (node (node (node (lf 9463472261) (lf 9150566944242804670516) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 1157540566243360838) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 82472902426646) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072701) (lf 7231871364596804927524) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252833928) (lf 9298276018015710412876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 891787497707831304) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 134149949046900) (lf 5973401673) (lf 5973401673)) (node (lf 3391789) (lf 9003056034351061729318) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 17248141452) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 9076743914961557405704) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 115456908869652) (lf 14967070879) (lf 14967070879)) (lf 9371900831738748370960)) (node (node (lf 89464347826477860678582280) (lf 945844442500841494) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 1098968478428069924) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 1044917584304865302) (lf 62129856913457) (lf 62129856913457)) (lf 8855193846986918133790))) (node (node (node (lf 92918464454789) (lf 9371900852629469298742) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852171301) (lf 141302814326888) (lf 7852171301) (lf 7852171301)) (node (lf 134704470319301) (lf 747687707626749988) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243663423) (lf 882795695105933348) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 47832447049751) (lf 9372026969911710318676) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 675614718278418440) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 107762474844180) (lf 16711884953) (lf 16711884953)) (node (lf 3424585) (lf 8560235113882099269700) (lf 3424585) (lf 3424585))) (node (node (lf 8191210140627843104910) (lf 141303619879028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112163609419908) (lf 9530605676) (lf 112163609419908) (lf 112163609419908)) (node (lf 1826977) (lf 747682210605482006) (lf 1826977) (lf 1826977)) (lf 7527091320773662916632)) (node (node (lf 128105521160329) (lf 115459526705234) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 107761535664196) (lf 7449747535) (lf 7449747535)) (node (lf 68177573347380) (lf 90170289143844) (lf 68177573347380) (lf 68177573347380)) (lf 9150422822457658785832))) (node (node (node (lf 112709673787525) (lf 9371873833230728282170) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228309031) (lf 675616919046504456) (lf 4228309031) (lf 4228309031)) (node (lf 52232641470487) (lf 1098969578073915430) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105585) (lf 9076843009546522525732) (lf 2105585) (lf 2105585))) (node (node (lf 963870386419859607) (lf 9298276037806919712880) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341791) (lf 7305649318299359805448) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 1098968476816801812) (lf 6241869909) (lf 6241869909)) (node (lf 3490145) (lf 1044943972583931974) (lf 3490145) (lf 3490145))) (node (node (lf 99517413531813) (lf 134149949104244) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 135249326424084) (lf 44535120453701) (lf 44535120453701)) (node (lf 65978214719560) (lf 738672809643114518) (lf 65978214719560) (lf 65978214719560)) (lf 9372026936926361485336)) (node (node (lf 1351139265865973805) (lf 1044925284308811812) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 5436448841) (lf 115458117156946) (lf 5436448841) (lf 5436448841)) (node (lf 69277219209270) (lf 107762475171908) (lf 69277219209270) (lf 69277219209270)) (lf 7822230229749414133804))) (node (node (node (lf 113811198828687) (lf 9150566955237920948296) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107986675685179542) (lf 738668413341433864) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804653068499) (lf 115458251276370) (lf 135804653068499) (lf 135804653068499)) (node (lf 3490073) (lf 882796794617561126) (lf 3490073) (lf 3490073))) (node (node (lf 102815008792731) (lf 88521021915144) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 747672313121783816) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 107759522054164) (lf 16980353229) (lf 16980353229)) (lf 3391869)) (node (node (lf 100067236446375) (lf 10805411860) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906183) (lf 107762475434052) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 882787997585014806) (lf 68726792233005) (lf 68726792233005)) (lf 9297996768450533867548)) (node (node (lf 12819226791) (lf 91268123033638) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 107761669537812) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 115459056681042) (lf 136905775554777) (lf 136905775554777)) (lf 9150666019036560490540)))) (node (node (node (node (lf 13221601413) (lf 9372080995515052818484) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 1157559257941311558) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 82472902541334) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 747687705345048612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 115459056910483) (lf 9150548944137946316878) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711622809) (lf 74774172827656) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 747680004065902612) (lf 5973385241) (lf 5973385241)) (node (lf 3457327) (lf 1107976775717978150) (lf 3457327) (lf 3457327))) (node (node (lf 1302559) (lf 10805788812) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1107960283043561480) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 1108013059601661972) (lf 17114587343) (lf 17114587343)) (lf 9372080975723843518480)) (node (node (lf 92919941079177) (lf 141297311383574) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315497029) (lf 891803995080278054) (lf 7315497029) (lf 7315497029)) (node (lf 111225898279994892218925104) (lf 1107967979624955926) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9298077834343338311710))) (node (node (node (lf 110512261111941) (lf 9298140897932261146678) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702591025317) (lf 17247879276) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679573217476) (lf 1044925283033743396) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140754603131102) (lf 891802893555384356) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 47282624118807) (lf 9371927891819419615318) (lf 47282624118807) (lf 47282624118807)) (node (lf 8389107741) (lf 747682209665957896) (lf 8389107741) (lf 8389107741)) (node (lf 6376087635) (lf 10335649812) (lf 6376087635) (lf 6376087635)) (node (lf 3457357) (lf 945863682075279428) (lf 3457357) (lf 3457357))) (node (node (lf 270361) (lf 10805690388) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 9530605690) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1044919786012475414) (lf 1810593) (lf 1810593)) (lf 9371765728147973521432)) (node (node (lf 8560118005452542083208) (lf 17248239724) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858267791) (lf 945864782794866758) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110105268) (lf 882796796765044774) (lf 138555110105268) (lf 138555110105268)) (lf 9298077839840896450600))) (node (node (node (lf 95118293049477) (lf 9298122885732774887482) (lf 95118293049477) (lf 95118293049477)) (node (lf 7986405415) (lf 882782501905924104) (lf 7986405415) (lf 7986405415)) (node (lf 52232641372183) (lf 945863683417456708) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 90168141643812) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 141300398063649) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228243487) (lf 738665113061720072) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 891803990382395412) (lf 8389369941) (lf 8389369941)) (node (lf 3408241) (lf 1107994367904022598) (lf 3408241) (lf 3408241))) (node (node (lf 98967590600869) (lf 10805788692) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259986953) (lf 747680010911137814) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 7231871356900223533078) (lf 136905372803273) (lf 136905372803273)) (lf 9371657643955939688476)) (node (node (lf 12684992677) (lf 141298251022372) (lf 12684992677) (lf 12684992677)) (node (lf 5436416017) (lf 127552745062504) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371592886) (lf 107762475286596) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371846803936382615596))) (node (node (node (lf 113261375897743) (lf 9372062992111659581512) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825655849) (lf 945833996200853512) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 127552879165544) (lf 135804116164759) (lf 135804116164759)) (node (lf 3440925) (lf 891803993067012134) (lf 3440925) (lf 3440925))) (node (node (lf 102815008776339) (lf 747672313591545864) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 882780301137838088) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 945864778902454292) (lf 6376087639) (lf 6376087639)) (lf 3359103)) (node (node (lf 1384489) (lf 141303619682324) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 10335912044) (lf 128107668906181) (lf 128107668906181)) (node (lf 68177036410924) (lf 882787998524538902) (lf 68177036410924) (lf 68177036410924)) (lf 8043699236229295472668)) (node (node (lf 855780697969049742) (lf 1157560355305472038) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6040485971) (lf 9530343444) (lf 6040485971) (lf 6040485971)) (node (lf 136905641238713) (lf 1108013062017695848) (lf 136905641238713) (lf 136905641238713)) (lf 9298077843139431333934)))) (node (node (node (node (lf 22541666230281) (lf 7896125297933001785398) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959873589) (lf 141300532723782) (lf 3959873589) (lf 3959873589)) (node (lf 51132995510293) (lf 108861987078214) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754468896956) (lf 747687706284572708) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 46732801187861) (lf 9150566958536455831630) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414197357364871227) (lf 693636815114125320) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384969) (lf 1044917583901540372) (lf 14564384969) (lf 14564384969)) (node (lf 3359035) (lf 91267653287974) (lf 3359035) (lf 3359035))) (node (node (lf 1288081174635479071) (lf 91270270779430) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 5637734469) (lf 82472902688790) (lf 5637734469) (lf 5637734469)) (node (lf 778329) (lf 135247849947156) (lf 778329) (lf 778329)) (lf 6641584554839210524696)) (node (node (lf 101716168335497) (lf 88520753365014) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793800333) (lf 91268861247526) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011328954544) (lf 1098960780638715926) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 9298239963929923944478))) (node (node (node (lf 110512261243017) (lf 9372062982216054931510) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036562613) (lf 141303619682414) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 1107975677817045028) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2105473) (lf 8560235096289913225252) (lf 2105473) (lf 2105473))) (node (node (lf 118209782161559) (lf 9372062999808240975958) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091067) (lf 1044919785072951304) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 10335764500) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359063) (lf 1107993268392411204) (lf 3359063) (lf 3359063))) (node (node (lf 1319065) (lf 90170759168036) (lf 1319065) (lf 1319065)) (node (lf 5772001351) (lf 91268860657684) (lf 5772001351) (lf 5772001351)) (node (lf 2105553) (lf 1107970180795777046) (lf 2105553) (lf 2105553)) (lf 9298086838244058185752)) (node (node (lf 1433773) (lf 141303754211446) (lf 1433773) (lf 1433773)) (node (lf 114363102445710) (lf 1098987170125742150) (lf 114363102445710) (lf 114363102445710)) (node (lf 2023543) (lf 91269800755238) (lf 2023543) (lf 2023543)) (lf 8855419032465845207080))) (node (node (node (lf 918820095555379332) (lf 9150666026733141884986) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107859607) (lf 76974941634568) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 1098986070748332100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3408145) (lf 1098968477220110372) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462601) (lf 141296640524296) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 7231871349203642138632) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 91266847391764) (lf 8389369885) (lf 8389369885)) (node (lf 3375481) (lf 1107994368172539974) (lf 3375481) (lf 3375481))) (node (node (lf 1368103) (lf 107756703195156) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 1044917586318131222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355549880520) (lf 747680008763654166) (lf 136355549880520) (lf 136355549880520)) (lf 9371720694350722990108)) (node (node (lf 103915460010125) (lf 891803994342080550) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 9396240492) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 1098987171065266246) (lf 2039929) (lf 2039929)) (lf 8043735273822407524396))) (node (node (node (lf 10035389090458612408328) (lf 9298113888429124780108) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639541) (lf 1098956383531728904) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 127552879280232) (lf 135804116066455) (lf 135804116066455)) (node (lf 3408159) (lf 8560235097389424853030) (lf 3408159) (lf 3408159))) (node (node (lf 981871590655615122) (lf 1157540562082611208) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2105535) (lf 7748524298456525225992) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 1098987168514752532) (lf 8523604055) (lf 8523604055)) (lf 9371648630159615164432)) (node (node (lf 57727112241189) (lf 88521022029846) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 10335912058) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438094895) (lf 9002902903167637831702) (lf 69826438094895) (lf 69826438094895)) (lf 8043744272225569259548)) (node (node (lf 3288703017) (lf 1157533969039278148) (lf 3288703017) (lf 3288703017)) (node (lf 120410819158163) (lf 9530458132) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827377979483) (lf 135250265948268) (lf 69827377979483) (lf 69827377979483)) (lf 9372080992216517935150)))) (node (node (node (node (lf 39584029343753) (lf 7896134305132256542774) (lf 39584029343753) (lf 39584029343753)) (node (lf 1482805) (lf 141301337931858) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 10335928430) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243729007) (lf 882795694166409252) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1237015) (lf 9372062995410194464846) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 7305586267904576503816) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1107967979624251412) (lf 16711885013) (lf 16711885013)) (node (lf 3440961) (lf 7748524331441874059332) (lf 3440961) (lf 3440961))) (node (node (lf 105014032031887) (lf 141301338177618) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111478853765) (lf 107761670127684) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827037) (lf 8188182548) (lf 1827037) (lf 1827037)) (lf 9371720692151699734552)) (node (node (lf 128104984289445) (lf 90170289299492) (lf 128104984289445) (lf 128104984289445)) (node (lf 120960037978252) (lf 891820487754694724) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528305913909) (lf 891802896508174372) (lf 66528305913909) (lf 66528305913909)) (lf 8855220874082240544808))) (node (node (node (lf 900812294652502148) (lf 9371864826031473524794) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 141303619731572) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 945847190743040038) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056881) (lf 9076743930354720194596) (lf 1056881) (lf 1056881))) (node (node (lf 118209782210711) (lf 9372026973210245202010) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1107970179856252936) (lf 12684992669) (lf 12684992669)) (node (lf 122060556427418) (lf 945846087204503572) (lf 122060556427418) (lf 122060556427418)) (node (lf 3375457) (lf 945864780647383110) (lf 3375457) (lf 3375457))) (node (node (lf 28590255439909) (lf 141300532887622) (lf 28590255439909) (lf 28590255439909)) (node (lf 13826064583) (lf 127552744914964) (lf 13826064583) (lf 13826064583)) (node (lf 66528037642313) (lf 7305649325995941199894) (lf 66528037642313) (lf 66528037642313)) (lf 8855419023669752184856)) (node (node (lf 1417261) (lf 1157532867380150308) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 115458117042258) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 91269800869926) (lf 69826975031351) (lf 69826975031351)) (lf 9372026945722454507560))) (node (node (node (lf 7527046286980976582788) (lf 9150503904843137646664) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968320663) (lf 76974941749256) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 108861181493318) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522833) (lf 882796793678037030) (lf 3522833) (lf 3522833))) (node (node (lf 972878685320454294) (lf 74769005445128) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 747672312182259720) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 891820483057057812) (lf 14832853149) (lf 14832853149)) (node (lf 3473785) (lf 1044950570459005010) (lf 3473785) (lf 3473785))) (node (node (lf 3624206375) (lf 115459526115348) (lf 3624206375) (lf 3624206375)) (node (lf 128106595147973) (lf 1107967981101432854) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621220008) (lf 747680009703178262) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9371756723147742019612)) (node (node (lf 1360147564766560303) (lf 945847189870624806) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 16174948557) (lf 82472901722132) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 115459056566354) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8855419034664868462636))) (node (node (node (lf 97316510998665) (lf 9371927886321861476428) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 84671522308104) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 9530458220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457321) (lf 9076743931454231822374) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 1157559253780561928) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 8560235080896750436360) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 115455969345556) (lf 8523603999) (lf 8523603999)) (lf 9371720687753653223440)) (node (node (lf 57728185999399) (lf 882787998994300950) (lf 57728185999399) (lf 57728185999399)) (node (lf 647245) (lf 945846091097194532) (lf 647245) (lf 647245)) (node (lf 69276682272814) (lf 945838392502534166) (lf 69276682272814) (lf 69276682272814)) (lf 9371927859933582409756)) (node (node (lf 7583703081) (lf 141300398407748) (lf 7583703081) (lf 7583703081)) (node (lf 119860996235410) (lf 882787999866716182) (lf 119860996235410) (lf 119860996235410)) (node (lf 69277555056730) (lf 10335764590) (lf 69277555056730) (lf 69277555056730)) (lf 7822347327737772490804))))) (node (node (node (node (node (lf 11074084997) (lf 9298140896832749518900) (lf 11074084997) (lf 11074084997)) (node (lf 16174686383) (lf 1157552660871446598) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 82472902443030) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727732084845) (lf 7305658340891777351716) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403111059) (lf 9372062994310682837068) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 945830694041583624) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 135249460674678) (lf 8120901719) (lf 8120901719)) (node (lf 3457325) (lf 9076843010646034153510) (lf 3457325) (lf 3457325))) (node (node (lf 121508719730843) (lf 9395511316) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105521) (lf 1044909887723470856) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 127550597431316) (lf 14967038159) (lf 14967038159)) (lf 9371909838938003128336)) (node (node (lf 89464347826477860678565896) (lf 1157540563022135318) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448837) (lf 1107975677682827300) (lf 5436448837) (lf 5436448837)) (node (lf 62129722695729) (lf 9076843001849941131286) (lf 62129722695729) (lf 62129722695729)) (lf 9371720695450234617886))) (node (node (node (lf 110510650499205) (lf 8855401025763917086774) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852171285) (lf 1157559260223012968) (lf 7852171285) (lf 7852171285)) (node (lf 134704738771141) (lf 882795696448110628) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975227999) (lf 7748524313849688014884) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 29688827412503) (lf 9372081013107238862932) (lf 29688827412503) (lf 29688827412503)) (node (lf 8389107765) (lf 9076473698983914684424) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 108861986488340) (lf 1794139) (lf 1794139)) (node (lf 3457353) (lf 945863681135755332) (lf 3457353) (lf 3457353))) (node (node (lf 8191210140627843072142) (lf 141303754096758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 116561655931012) (lf 9530605678) (lf 116561655931012) (lf 116561655931012)) (node (lf 1810649) (lf 882790199426842646) (lf 1810649) (lf 1810649)) (lf 7896026202248525037592)) (node (node (lf 6789194545579406164104) (lf 141301338292306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731143) (lf 1098986070614114372) (lf 7449731143) (lf 7449731143)) (node (lf 139104933028053) (lf 1098968479367594020) (lf 139104933028053) (lf 139104933028053)) (lf 8043681228427855724584))) (node (node (node (lf 95118293082253) (lf 8855392020763685584954) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228309015) (lf 84671791693832) (lf 4228309015) (lf 4228309015)) (node (lf 65426781003847) (lf 1107976777328672806) (lf 65426781003847) (lf 65426781003847)) (node (lf 3416479) (lf 1044925281691566116) (lf 3416479) (lf 3416479))) (node (node (lf 963870386419851410) (lf 9372063014101892137072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341883) (lf 7748371176069194350600) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 1107975676205760532) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 9076843028238220197958) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 141303619895412) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 9396240404) (lf 48933166964805) (lf 48933166964805)) (node (lf 65978214719528) (lf 9002749780780306956310) (lf 65978214719528) (lf 65978214719528)) (lf 9298275989428408090648)) (node (node (lf 11068532865974057410596) (lf 1157552658589745188) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7583965261) (lf 127552744947816) (lf 7583965261) (lf 7583965261)) (node (lf 136905775308983) (lf 107762475188292) (lf 136905775308983) (lf 136905775308983)) (lf 7527091331768779194412))) (node (node (node (lf 95668115996815) (lf 9150666034429723279432) (lf 95668115996815) (lf 95668115996815)) (node (lf 9076653869361651826838) (lf 747675612596191240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 1098993767329726546) (lf 122609976631447) (lf 122609976631447)) (node (lf 3522841) (lf 7748524314949199642662) (lf 3522841) (lf 3522841))) (node (node (lf 102814874558611) (lf 84671523201032) (lf 102814874558611) (lf 102814874558611)) (node (lf 499761) (lf 7305793433487435923464) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 1098986069003108372) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 11678318759) (lf 17247862804) (lf 11678318759) (lf 11678318759)) (node (lf 119310502125705) (lf 108861987061830) (lf 119310502125705) (lf 119310502125705)) (node (lf 68177238007884) (lf 882787997719232534) (lf 68177238007884) (lf 68177238007884)) (lf 9371846795140289593372)) (node (node (lf 11745419407) (lf 141298385125414) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 108861181181972) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 127553684471912) (lf 136905775456473) (lf 136905775456473)) (lf 9372026947921477763116)))) (node (node (node (node (lf 13221798021) (lf 8043618185729653817398) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 1107994370789785670) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 90170289405988) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 747687705479266340) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29139004497941) (lf 9298122896727891165262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1098953083653881864) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 882787994900283412) (lf 8120901705) (lf 8120901705)) (node (lf 3391797) (lf 91267653271590) (lf 3391797) (lf 3391797))) (node (node (lf 52231030431767) (lf 17248239756) (lf 52231030431767) (lf 52231030431767)) (node (lf 46734412161093) (lf 1107960283043577864) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 127551536955412) (lf 14966972575) (lf 14966972575)) (lf 8855139800492854706200)) (node (node (lf 128104447402149) (lf 141297311399958) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315628109) (lf 945847190608822310) (lf 7315628109) (lf 7315628109)) (node (lf 140753663492304) (lf 82471560249366) (lf 140753663492304) (lf 140753663492304)) (lf 9371864810638310735902))) (node (node (node (lf 92919001391241) (lf 9371927874227233570870) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702859460773) (lf 141303619682412) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716114) (lf 90169483821092) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140754603131070) (lf 9002902910864219226148) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 100615582834835) (lf 9150666042126304673878) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 882790198487318536) (lf 12685107381) (lf 12685107381)) (node (lf 8255135827) (lf 10335666196) (lf 8255135827) (lf 8255135827)) (node (lf 3490125) (lf 9076843027138708570180) (lf 3490125) (lf 3490125))) (node (node (lf 270353) (lf 17248141332) (lf 270353) (lf 270353)) (node (lf 47284235075655) (lf 82472767504404) (lf 47284235075655) (lf 47284235075655)) (node (lf 1777873) (lf 84672462553110) (lf 1777873) (lf 1777873)) (lf 8855355973274968883224)) (node (node (lf 8560118009301034123400) (lf 10805788782) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609439662223) (lf 1044943974597197894) (lf 122609439662223) (lf 122609439662223)) (node (lf 136355885252788) (lf 891803996019802150) (lf 136355885252788) (lf 136355885252788)) (lf 9371864816135868874792))) (node (node (node (lf 112710479093893) (lf 9371909862027747311674) (lf 112710479093893) (lf 112710479093893)) (node (lf 7986405399) (lf 891789701160681480) (lf 7986405399) (lf 7986405399)) (node (lf 65427317907479) (lf 1044942875219787844) (lf 65427317907479) (lf 65427317907479)) (node (lf 3547567) (lf 1107975676206366756) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107210772) (lf 17247862817) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 9002749773083725561864) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 945847186716147732) (lf 6241820701) (lf 6241820701)) (node (lf 3441009) (lf 108859839316038) (lf 3441009) (lf 3441009))) (node (node (lf 94569275629700) (lf 90162369667092) (lf 94569275629700) (lf 94569275629700)) (node (lf 57730333745221) (lf 882787999732498454) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803241) (lf 7305658333195195957270) (lf 136905372803241) (lf 136905372803241)) (lf 7527046286976412385308)) (node (node (lf 11611185293) (lf 882796790993436705) (lf 11611185293) (lf 11611185293)) (node (lf 7583965201) (lf 9396142188) (lf 7583965201) (lf 7583965201)) (node (lf 136356019486902) (lf 945864783734390854) (lf 136356019486902) (lf 136356019486902)) (lf 8043699245025388494892))) (node (node (node (lf 1187857) (lf 9372081006510169096264) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 1044913188003184648) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 127552879181928) (lf 135804653068487) (lf 135804653068487)) (node (lf 3473693) (lf 9002902911963730853926) (lf 3473693) (lf 3473693))) (node (node (lf 120407194820755) (lf 1157532865501102088) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 9002893888271801679880) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 1044943972181000212) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 26940786663461) (lf 141303753916436) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 10335912046) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574799) (lf 7748524306153106620438) (lf 69826572574799) (lf 69826572574799)) (lf 9298077833243826683932)) (node (node (lf 3288719405) (lf 91267652698145) (lf 3288719405) (lf 3288719405)) (node (lf 6040502355) (lf 9530359828) (lf 6040502355) (lf 6040502355)) (node (lf 9445854497302812229816) (lf 127553684586600) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043708253324154880046)))) (node (node (node (node (lf 40133852274697) (lf 8855355989767643299894) (lf 40133852274697) (lf 40133852274697)) (node (lf 442420) (lf 1044950573076250706) (lf 442420) (lf 442420)) (node (lf 64327135043605) (lf 115459056844882) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609204125884) (lf 7305793448880598712356) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 28589181566997) (lf 9298140911126400680014) (lf 28589181566997) (lf 28589181566997)) (node (lf 12685107355) (lf 6051207670890045292552) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 82470620020756) (lf 16711885015) (lf 16711885015)) (node (lf 3506491) (lf 9076897053841562697766) (lf 3506491) (lf 3506491))) (node (node (lf 10551960982613844549654) (lf 107762945196100) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 5637767237) (lf 10335928460) (lf 5637767237) (lf 5637767237)) (node (lf 761937) (lf 8188166164) (lf 761937) (lf 761937)) (lf 7527028270378879615000)) (node (node (lf 128105521160359) (lf 141297311498262) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960239378628) (lf 1098969577939697702) (lf 120960239378628) (lf 120960239378628)) (node (lf 2007157) (lf 1107967979893473302) (lf 2007157) (lf 2007157)) (lf 9372026940224896368670))) (node (node (node (lf 756688309946753156) (lf 9372080996614564446262) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134152768102564) (lf 141303753916526) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 90169483935780) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 945846088949710884) (lf 1056895) (lf 1056895))) (node (node (lf 100615985488019) (lf 9372081014206750490710) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 84671523029000) (lf 12685058221) (lf 12685058221)) (node (lf 122060556427474) (lf 747687700647411732) (lf 122060556427474) (lf 122060556427474)) (node (lf 3424599) (lf 107760327704644) (lf 3424599) (lf 3424599))) (node (node (lf 1319057) (lf 91268994875425) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 107761535320084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 84672462667798) (lf 1712289) (lf 1712289)) (lf 9298113859841822457880)) (node (node (lf 1532077) (lf 10805788794) (lf 1532077) (lf 1532077)) (node (lf 122059751022734) (lf 1107994369380499526) (lf 122059751022734) (lf 122059751022734)) (node (lf 69827109511255) (lf 91269800771622) (lf 69827109511255) (lf 69827109511255)) (lf 9150566937645734903848))) (node (node (node (lf 918828891648401540) (lf 9298239979323086733370) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 76974941650952) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1107993270003089476) (lf 119311441748167) (lf 119311441748167)) (node (lf 3440913) (lf 7305793449980110340134) (lf 3440913) (lf 3440913))) (node (node (lf 119307280507017) (lf 78074452647944) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 7305658325498614562824) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1098969576328445972) (lf 14832853205) (lf 14832853205)) (node (lf 3408249) (lf 1044950569519480914) (lf 3408249) (lf 3408249))) (node (node (lf 30239724216359) (lf 107760797122580) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 82472768208918) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355549880488) (lf 747680008897871894) (lf 136355549880488) (lf 136355549880488)) (lf 7527082315773431414812)) (node (node (lf 846773498580074636) (lf 1157533967026012198) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 135249326424174) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 1107994370320023622) (lf 66528440393833) (lf 66528440393833)) (lf 9371900847131911159852))) (node (node (node (lf 79724190736521) (lf 9298122895628379537484) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 1107963582786486280) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571270) (lf 9530359916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490079) (lf 945847188461338662) (lf 3490079) (lf 3490079))) (node (node (lf 981886983952629915) (lf 1044923633363648520) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 8560181037701221892104) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 1107994367903711252) (lf 6376054815) (lf 6376054815)) (lf 9371657637358869921808)) (node (node (lf 26940786663433) (lf 1157516373765963798) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 747687707492532260) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69276749652046) (lf 891795197779296278) (lf 69276749652046) (lf 69276749652046)) (lf 8855401011470265925660)) (node (node (lf 3288702993) (lf 1157540566109143108) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 84672462831638) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827377979451) (lf 10335764588) (lf 69827377979451) (lf 69827377979451)) (lf 9371765743541136310324)))) (node (node (node (node (lf 39585103085577) (lf 8855364996966898057270) (lf 39585103085577) (lf 39585103085577)) (node (lf 3825639461) (lf 1157560358258262098) (lf 3825639461) (lf 3825639461)) (node (lf 134704738771155) (lf 134150754517108) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243728991) (lf 882795694300626980) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 30238650343447) (lf 9372081009808703979598) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 7748308125674411048968) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 82471559544852) (lf 14564368537) (lf 14564368537)) (node (lf 3473729) (lf 891820485741428804) (lf 3473729) (lf 3473729))) (node (node (lf 122606218076303) (lf 141302814572648) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747289221) (lf 108861181755462) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 134148606820372) (lf 1827033) (lf 1827033)) (lf 7600869289869380583448)) (node (node (lf 101716168319113) (lf 91270270894118) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989720716) (lf 945863683283238980) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68177774944340) (lf 945846092036718628) (lf 68177774944340) (lf 68177774944340)) (lf 9371765736944066543656))) (node (node (node (lf 900812294652559497) (lf 8043708259921224646714) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655847) (lf 141303753949302) (lf 3825655847) (lf 3825655847)) (node (lf 48934106488855) (lf 1044926382545371174) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105599) (lf 945846089889234980) (lf 2105599) (lf 2105599))) (node (node (lf 819742003801809042) (lf 9298276025712291807322) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091053) (lf 84671523143688) (lf 16980091053) (lf 16980091053)) (node (lf 120960977617050) (lf 1044925280483049492) (lf 120960977617050) (lf 120960977617050)) (node (lf 3408225) (lf 945864780781600838) (lf 3408225) (lf 3408225))) (node (node (lf 2953117733) (lf 115459526606930) (lf 2953117733) (lf 2953117733)) (node (lf 14362935495) (lf 9396125716) (lf 14362935495) (lf 14362935495)) (node (lf 66528037642281) (lf 7748371183765775745046) (lf 66528037642281) (lf 66528037642281)) (lf 9298140881439586730008)) (node (node (lf 59926672416805) (lf 891802890870751265) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465225) (lf 115458117058642) (lf 5436465225) (lf 5436465225)) (node (lf 69277286588502) (lf 891820488694218820) (lf 69277286588502) (lf 69277286588502)) (lf 9298275998224501112872))) (node (node (node (lf 96217938927759) (lf 9371864833728054919240) (lf 96217938927759) (lf 96217938927759)) (node (lf 855785096552431766) (lf 78074452541448) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441649815) (lf 1098987170259959878) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408153) (lf 882796793812254758) (lf 3408153) (lf 3408153))) (node (node (lf 7969822190145161576584) (lf 141296371138568) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 747672312316477448) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 945863679390810132) (lf 14832804045) (lf 14832804045)) (node (lf 3506553) (lf 1108000964973789266) (lf 3506553) (lf 3506553))) (node (node (lf 3624255527) (lf 141301337702420) (lf 3624255527) (lf 3624255527)) (node (lf 110514274869385) (lf 82472768323606) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 7305793441184017317910) (lf 68727060930637) (lf 68727060930637)) (lf 7527091322972686172188)) (node (node (lf 11879702695) (lf 1044926383820439590) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 10335928340) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 115459056582738) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9150566939844758159404))) (node (node (node (lf 114908697043081) (lf 9150666036628746534988) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 738665108095533064) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 134149948997742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3506473) (lf 945847189400862758) (lf 3506473) (lf 3506473))) (node (node (lf 1279072875734892573) (lf 88519813840904) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1515697) (lf 945830695786921992) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 115456103563284) (lf 14967070935) (lf 14967070935)) (lf 7822230214356251344912)) (node (node (lf 57727112241161) (lf 891795194289332246) (lf 57727112241161) (lf 57727112241161)) (node (lf 745549) (lf 1044925282899525668) (lf 745549) (lf 745549)) (node (lf 1974385) (lf 9002956946363166375958) (lf 1974385) (lf 1974385)) (lf 9298239962830412316700)) (node (node (lf 7583703057) (lf 1157559257807093828) (lf 7583703057) (lf 7583703057)) (node (lf 119861130453138) (lf 891795199121473558) (lf 119861130453138) (lf 119861130453138)) (node (lf 69277555056698) (lf 1108019659087462516) (lf 69277555056698) (lf 69277555056698)) (lf 8855392017465150701620))))))
set_option maxRecDepth 524288 in
private def p30667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b8c35586470d7e146c02f84fb839e015a02fc63f0a6a0c24183808300c6017c27d4f798c7e106c7c5881a9eef19f400985310a6a0dd431f86451066190441b841b1036157c29583090606259c070842d0e5a032c4c6808908d6030a20dc67d0026191432185350a62106c7bb83190aae0de27bbc63f0c8a20cc20d879f0cfa004c32088370a620c241818f770ac23de43e54f778c8218fc41b8643106a20942cc8f7b145d20ae04380028837106c4158a2f1eee3dee32186410b553dde29a852b06320e5a415c63f0c8620d432088370a6214ac2cb8599104a0c6421a441b8cfa004c31f86451066190441b85350a6214ac2b08f870f963dd4380841b073e0de4028853b0ec620ac4128ee31f12208a771c67d002618fc32188350a620c2418184911eed208e320863f106e0ab426a812f0c8620d431a88229057190431f8837055a13540978643106a18d42cc848b1047178436b86470d6719ac07f441b8c7e19144198641106e15843e58f870cfa004c32188350c6a14c4295830906060bf41868319104a166424584cd104614ec2f086d70c8e1acc20d80e10e5a02447bd48238c8218fc41b8319104a190c41a85990c8a20cc33e80130ac21f2c1838303036205142d98a270b0228d233ec63f0c8620d432288330c8220dc29a8531060e0c0c33e853b0a7e1e7c41188fb06f206c42b0855f0f96206c0a283190fee16cc2cd88fc904718fc32288330c8620d433e853f0f3e14ec32088370c6a3e147c6803500661cb4380812d09220f3c7c0881b09a2157c03a86550cae196432d86470c92192c32686ab0cc21b0c369839101a2146c2c4830d0752208c771882b0b9a113c5184f8b8c7e19144198641106e157c4904f818c7e19144198643106a19f429f879f00661c0401a872d1f0a14d42958f81073e0c64320863f106e190c41a88250b321914419830705fa248449285610b661f2c0a281d69f0318fc3228833079e04b4320883700ea1954323866b0d0a1b3c3b180510f96158415581c48d9f190431f883709aa0ab407f467d8c7e19144198641106e14d429586cf0abe206c7c3867d1f020e5a7c3c63f0c8620d42988309060609e47c68f768cfb18fc3218835104a190441b85990cfa16ac47e467d8c7e190c41a88250916190441b85990c6a178436e864b0cfa1b6432486570c8a20cc367855f103615843e585350a560c1c17e8f851efa0e7c0eb836f0272289c0c385b3028a1e7a7bec04b0e0204bc7be46cf8c7e190c41a86451066190441b863511f6288c1b4836f1f0a3e1c36786490db23e347c588250b32122c2f04f8b8c7e190c41a88fb1f1a288c1b48a0906863e2c24383329f1b09dc13c879f006a1cb27c5c8fb14460da41b7863f0c8a20cc7c28f870d9e192436c8643106a18d4298852b0bc23e262cb84349f0f18fc32288330c6a14d429585230b1a0f1c1e083cf1036208c380839f00ee0ee27c2c1fd03fe1e7c01987009f0714c4184830301c13e0631f86451066190441b83191036157c47d836f14453dfe0ff8f7d879e01d27bdc76300a2042a372c2ad09aa178430986d70dce1b927bccf750e0200547bbc0e10e593dd629a8309060e012c042413d827a271a7b8cf710fed3dce2cd8f679ece272a7b8c1450475199e32786669edf0514118496f805a000a417ca2b0c7e14ac29184b7143212bc417478b92de175c4b144fb904613ec3c54f6d9e461b5a7b5c52b06120bf40854f6985fa0bd414d4f67844625b27b2ca15074e28e27b1c11901e93d8629a8531001a00141bc4f5f8496057a7aec46b06813d6e04580029eb308a40a14f578c7e143429c4f558c76121c276851a9ea7121c31d826f059216ec17585df1ea33cdc34e4f4987b63d227a7c0e700053d3609981089e67146c799841a8ddb09d431d829d0bf61bb27a5c3fb09713d2618c83749e8f126c21745958c8a0f842ca4919922e24641854f458c8a16527a1c4d709b20ca27a0c69b05d53cfe2c0857a87670f541d985388ddb18a437682ea9e7b05140d84f3b849e1c9a1d9c35b07653ce632786c89e6f192436c4f358a3619ac37386be83870bac0e1869b0dce1a12799c6bf1e631b9c35946c58c9a1b1428d4f2f89a215940e383910d121abe36386ae8ddb1a6437786ec8d1f1b9c3474f2d84560bac34786e70d353cae25085f09e530f9c04649138aa617ca488c209056e0514489891106153c9e09a80df0a620c2a792c5530b551a46080822b0cda1b6c34840d9826a0362222c49b07b60c641bc40df826a037a21dc4450876146a34ac6ef0d293c8e373866a9e431b9c36647a5839e014a35ac6ef0d691ac637786b08f470c1c17e800f001a075a3d0c6450c861e943d0853d0f453c7e23580c69e3b001c0a74f1b8c8a190c2aa8f1986860cc278bc009000520c632286430a82150c4184f1582da053a789c5750ae2207a788c44707dd3c3e113896a9e1b166c10c4f0b86ba1552784c24d1df93c1e0ba815c9e0b28dc1d38a109e0700340014f018c8618fc18182f50b92172c236825e9dff024c4b64efd8496264a77dc24d04353be6321864106060bf477bc2310b593bd611282189de7089c10c4ef180ee01aa777c5bb11393bb6321863f08d21722775c0050005224e44c857111253ba623583fe9dcf158c2b288ba9dcb00e403b839a9dc714d4298833706e5) (ReplayFast.packedGroup 6 0x1a9c4fa834d13f11b764f5830305ea264412f86dc8f53191431f87a90a7a221a3d4c6450c7e1ea44354eff860e0c0c79e468f8a7e1a3a77ec51b00e2192c3614ee38cc21b6c360464b8c9619624e5c6ef0ce5263606986e7020125ae0c6815091f7190c31f85c9086e0faa478c98d06060bd41318a31049e017a41ec5310a4611ec41e879e91df190c31f85ca91a3190c31f830305ea097c13084750b9120f632286430c7e20f23e9c6a706a21f4a411ca091436111c518478f8c8a190431f878f104623223fbca3106060bd43fb48878a861ef243ec38d14011ea629f87a88e931d242dd873a90bf11e42e4483d905e157c46388358b7622ca417c6430c8218fc46585bb116d208e2b187e88f1f191431f878e8fa70d2c50347af8c8a190c2ae863f118e1d143de886b0a86006447c479f9dfa27b23c7c55f0aca1f9a396c6450c8614d429883750aa908ae396822b1df11dc62cd8efe8e5b18fc32088890456190c443830305fa08cc7b987fa8e070dbc19246e98c8a190c0cc85568dbb092c02f44fb8c7e1914441864111120bf4183822b03ae1f4c2b089c9060613ec4b346918c9e1972347c01511f113ee11882230ff508ae115800b09f6053c0e7822a89f704e431f8643110e19044448645110618d427d885f079614f42c687d3028a1fec2cd86830aaa289a341c6430c8216b22c6c1f90ac20aac0e3858d0a273c8434244fb8c7e144c01984fb0e05144e31f8643110e1904444830305fa144c2cb859b046a1fea289c22b001604e4321863f110e1904444853106120c0c27d87030a261dc402d84d5055a05143fd82750d06023c396468382561a42289c535060e0c24041822b027218fc32088890c8a220c31a85310a560c0c17e80470fa607e42b082ab119e23ec0e386830d0e194432586730dd203844b381090c261ccc0658513131a044408c878e89f701bc115800b09f508ae09c86430c7e221c32088890c8a220c298852b06120c0c17e879f0a7a14fc42f87af104a1c0c36e812f104605143fd82a702161dc411580e10e66023c4b5858112cd08ae13a8013006a1ccc248808f01a608ac347865e904718fc32288830c8222243e9856112411b7631f8643110e1914441879f0a7a217c29f87af104a1904444852b06120bf42cd87fb028a05243e986dd1045209629a8309060e00cc042482382161dc240dc6430c8a155a3cfc91f0c7e190c322852b06120bf408587710aae18fc3cf87fb123e19044448645110614d41848307028a05240d187d3010a1b72409c6450c86063c2ab47f78fee279a3cfc6430c8208742d6879e8fef09843e5c24d00bd1e7e321863f110e1904444859b11a20a9c48f8645110614d418483070aae15540b681a3031e0d0c04289eb0e06056c0ae81ff06263d4c4ff833306ba28323b1c2170b760faa3aec08b085d1b9e33586e70cbd1cb607087328e0320f42fc887c8dcb0c0c17e823a8dbb03f40de856100ba2482367c6450c86155c01a85548d9b19143218a271396068c2ae46a791e223bc1a488f88d0317841ab86dd0da21a9a33ec09301221d72268c00b0005106e007813d801206c202fc63f0c8a20cc02f88130796190c41a853d0c8220dc20d87cb0ac218d40fc858d0d9a191c342813d145e166c3fb82ab06060bf40e381390475106e31f813d0c8a20cc321883500be204c29e8641106e0c0c17e84d10b361fdc20d881b0abe288c11d86450c8605142ae441b8c7e106c396812d0c8a20cc33e868100a2012c3b1870103fe3df432a86470cd61b3a340c67d0c7e190c41a8641106e13442cd87f708361cb413c86451066017c409853d091e0f2c29a852b060e0bf41cf81d7061a04e40a283570f3e1aa40fe81870c9e1a02268c63f0c8620d420d872d04f204f4322883300be204c29e848f0796190441b86350a6a14ac51785e10abe1b7440d864b0d4e19f41ab84d1061a0e7a33ec63f08361cb402f88130026005c7ba8700883704f433e841b0a6214ac1848303086a10bc06e87a30d570224001467d827a106c31f86451066190c41a805f102614f432088370a6214ac184830305fa1f2c2b08a23145e166c3fb84350476038400486498346053a09ec6450c86017c2aa813c89a318fc32288330c8620d402f88130a7a123c1e5863504f2178436c864909a204b432b8763008e1c040ff807489a318fc32288330c8620d402f88130a7a123c32088370c6a1b94411855f0e02012c40d413d8b2e18fc32288330c8620d402f88130a7a123c32088370a6a14ac51185610abe1f2c40d84d1073e012c02887010ec6208c13b82750f3e1fdc0a2813c89a318fc32288330c8620d402f88130a7a106c212882e883718fc321883500be190441b88250b32106c193800d1ef6249220dc63f104a14ac29a863f0c8220dc322883300be204c20d83971035106e2af830f13f5017e31f8643106a19144198641106e106c40d855f00be20942cc85ab145d0b9e207896680bf14d433e80130a62017c1bb853b1eee0c3431f86451066106c40d83c70c8220dc2af84d10c8620d431a830305fa0e4435586ad0c8e192c36686e90b1a0b9c0fc81fd0c261f2c3cf85970b363dc202fcf77063a0c3431f86451066190441b841b1036157c46783c709a219f40098643106a18d4183830306ba288c29f879f036206bc0b58f790722)) (q (ReplayFast.packedGroup 6 0x9e406880cf0026024404288a50e12005400b87bd10d6094c09c81450fce0b2c1bc81c308690b2e0fb830d063208ac1e48f2e84a718d4183830305fa08ec0d881c38b2e14ec2f041178a620c2418180dd017218fc3218645118e14d41848307022e1c240428651005e00c433a41178c7e190c32288c70202202c165811704ee0f343de41178c7e1914080880b022e22cc31f86450c6a1b5c32188c7090e14c4184830305fa03841298007038608ec2cb85e084a70c0c31f86430c8a231c243863505fa000c12982350b2e17721e6c309060614c407080130c7e191432a812b006a21ac1e680728597191431f830305fa07ec0fb87bd1ede1f9a08bc63f0c8a1a6c32088c9055a04ac32188c70c6a02cc05880b50f2e017c13782cb05d618fc32280b90c86231c29883090606038408b85150e1200bc32886758aba247a28ac6450c7e07ec3de80290005045e322863f006200d438481fb0f79040633a865f0c7e19140958643118e04043a286930a2a121c4598f3d016602d43cb805f0596045a359c53106120c0c05880dc8d2718fc3228643118e197c080874504ea1904464859b0dae18d42988309060617742f080e101ba070c12980028ca300bc01887a884a718fc3218645118e02c405788b30b76017a0e1c02b00521ea2080c2750256124404780ce8173190431f86451192190c4638f710e8a04b424882790386202c08087af02021a4c31f864501721e5c7b88745025a14ac18482fd02123d3c129800310b21b8c07482c50ca222f433984f10225094e320863f0c8a232432188c70386202c2cd82a70d2618d47a7800310b203a445e84c90bf21842080c6410c7e19144648643118e070c405859b0d2602e43cb8f710e8a09e4248863506060bd404e809f00be098c2da85dd0dae191c33581010f021acc001808b0b5a094a080c12d09aa023c08046b38a560c2417e81088d4f1e2c4b641c383861a4c18182fd0462073c0a741c7825a26320e1c6930c7e191405c87970d663dc43a285350a560c24183830305fa08c411a8139102606340a287e7038e070c02f809f02d61a1447786a7017e021c084805303ce020a353c63f0c86191446385310a46264c23d88348d0b190c32084250b55070e320863f0c8a232415580b90f2e1acc32188c71ee21d1413c812d0c6a05843f982cd03de070a0e3c6410c7e191446487e7055602e43cb86b30c86231c7b8874504f204b431a85350a620de443586a7067a221c0b087f3059a07bc175869b0c8e1a140e3878f1e6a08aa443c6410c7e191446482ab01721e5c3598643118e3dc43a28279092204b431a805f02d6027c16588870e1207dc00b82eb01a21a74330c6db0cc1221e29a8309060e018c04146938c7e19147b8874506060bf4005800d0d261dc611886828d27190431f86451192190c46385310a560c0c17e8f748173191431f86411192190c463830305fa0bd405c869304c602dc001800b0462202c2cd86831ecd1a4e31f86451ee21d1429a853106060bf434980031e06002c00282310ee23bb41ba886b0e5a1a9a3e9c88714191dc632186410a6214ac129842d0b651a4e31f864505ea148c18480b90d66097409185b50c86231c7b8874504f212440968641119218d433e808b0f02094c26a82ad0b2e03fc7b685dc817318fc32185cb0171094e320863f0c8a232432188c70a6214ac18182fd046a10bc3b840b980be18fc3218645118e3dc43a28279092204b432088c90a560c2418182fd0172000c00580050462202c2cd8253013a1a4c08487af8f02135404781010dce033a349c1190d2624ba36ec69d05d51a4e322863f0172000c17e8303001608c44058f710e8a023c3c080e5042a2162129c683132223f4065896c817318fc3218645118e14c4291830905ea094c2dd88b3017211ec045812284a718fc3228f710e8a14c42918253010e022c4c9847b1eed094e291830905ea094c091467d8a560c2417e80e30211094e04e86b302aa18fc3218645118e3dc43a28279092218d417e82f50cfa165c2ee86d50ca21a4c12982c305362162359c6450c7e190c46387af0dba000c04386b30f2e02dc05c89b48d67190431f864511920bf436e87af0006021c295830902121e041568f710e8a19f42cb809d0c86231c13c8491025a18d4183830305ea1acc323865f0d361b5c06885e10bba004c29d85b5035e09843de805f03061f4a359c6410c7e191446482fd0dba1ebc00180870a560c240848781055a13547b88745025a1aca33ec6410c7e19144648643118e14c4295830906060bf40448087046a10bc084880b114a19f42cd896c8dbb1ebc31f86451ee21d1418182fd1e12000c36e82350c8a190c320863f0a62148c18182f504be16ac02f80a311660fcc477847a8dbb191432186410c7e202c2d686410c7e19144648643118e166c36e4f77814622ca3d7c6451ee2190c1838303001600140d387af0aae3d827bac43504761dc6452877110153d467a882ea9e1325dc31f864306060bd412f805f0b963c227b9c12d01a601d433086db0cad3dc679e8f710c8a18fc32188c7016202bc04389b59166017c2e685bb13693dc60018f538a620c24181800501c13cf618483030a62037279ac5350a560e5a790cf3501fd27d636f86c70cc9221e47e834b13fd1f4e16582ea82030ab408046a78fa6) (ReplayFast.packedGroup 6 0x229a227c3b903da190431f889f01721fd42b9894288771b1c32d410183fe0f3c038402f805e0404320863f08761b3c3a5443b8202004c017853b0b2e190431f8643119602e431a812d04f212442f086d90db6195c21d8f7f0e1910ee3218101005e10ec32280330aad0dee321837a820300bc29d85970c8218fc32188cb0c6a0c2429a853106060bf4070874b0876113c04e84fb09721a0c1ba810109a6002c11844d38c7e19043a583090a6214ac17e882b02121e0c04888a70d5610b225cc6410c7e190c4658309060614c4070874b092209e42cb802f0a7618d42f0812d089e10ec36c86db0d821a1433886130632222405c83c70c8218fc31a83090a56148c17e882b02121e0c269851b0972230c25689a68c27190431f843b0ce218d42cb802f0a760c24181853101c21d2c32188cb089e027427d852b05fa229c19480910f060424043864c889f10ec29a8531089e184c1ba8671863a3dea309c44f06060bf4080800b0ee1113e21d86410c8614c4017852b0c260d7422785ab085a0fcc001444f8c7e190418483030a6203843a58643089d184e21d86410c7e0c24181853101c21d2c29a83750d0a184a32ac6430c7e1722309c5310a4611e42edc6430c7e113e2e486410c7e0c0c17a86128877190c017837b8c8a1552017c6410c7e190c46580b9061214c4295830305fa00bc084810b087603843a5837b10de14f44b188f9002e032c3868989008220aa1bdc6410c7e190c184853108760bf4295802f0216042429a837906ee3d8434280030cfa03a40438799118619542d585c906320cdc444837b113d10ee17e852b061200bc08581090b2e190431f8643119602e431a85310a460c0c009800500063d3c045867d01d2021c42d87991186037432a82c5025213c43a585b504f212442ee85ab0daa10b4377830d0ce619e4089886f01420d7c34d42e98d1e1f0a017c63f0c8219d44068643119602e418485350a620c1c181802f087603841bc874b10de14f44b182e911f2006406587c3131206c40448149000510ee017863f0c8219d44068643119602e429a8531087614f429f886f0f860dcc016803302020c0c17e8f6f00a510ee01782e9123e0014001808b13510ba6320863f0a6214ac2168671114d00be31f86410f0604ac2cb8643119602e431a830d087621bc1e5853d091e113c009867906ae0ba413b82790d4a1f0c3a586db005e195c03a870c889f02e4320863f0c86232c29e8963061214d429883070606038447c874b002e032c3868989010a176c781443b8c7e190433a880d0f06190c46580b9061214d42988303087603841bb874b02020034227805b1dfe1f0c29f896311f2032c4c480030bb7021c4d4444f8c86190418c85aa8877190431f8643119610ec13b82790f8600d43a5443b86be004c34285970c8218fc32188cb017218d429885230bb61d2c248843b0a7e1f0c019870d03fe0f3c34985dd0b6a11dc45b844f11120c64453809112be1a044ad444f8256134c03a865d0cb21a8c36886c90cc6146c22780d08d2702e41e781ff02561a4a21dc6410c7e190c46585db0e9612441af80130d0a04ac2cb80b90c6a14c429189631432178404886d90dbe229c36d86c706321b04332888901a20f1c269809d08761a6e23c88b68bb70d7c00986850256165c320863f0c86232c05c8635006200d438687c303fe0f3c29f8a19140e1a042ed86938db21b6c32b80748d03190431f85310a4616d42238477116d19e61e5853d091e1a0233ac6430c8208742d6461384c6184a338c96313f2103c50c46138c2620da32ac6410c7e190c46585310a460c0c17a847b04c622dc02f85bb014a264a328c46b01811936321864106060bf4001831f001e08c42d941018a5614d4080839b04a5191e004835f0649094e129822a8c27190431f882f0c2622da27dc12d04f2124406789f50bc10e7e36386708203243c32286430a6a14c4295852306120c0c080864711a2017c47787f70c9e000c043808b0c9a03743cf847b09f60e7c34181450caa19ac2ab86508cd70d7c01e46518c7e14d41848307010a19ac32887068cd7190c31f85bb01461f04385801511c11956321863f0e91194605c86430c7e22d434787b28c9f052c341464d810e022c41e46478202190c32085ad028a06d40b346138146264a28ac0891dd10f36327867887930d7c01d4101860e0bf40eb40ff93c2093451440b98c8a18fc295830905fa02e407f810b0f0103fe05c863f0c8a0c1c18182fd05ea040404e80ff1e4e1d1446a80cb1211094e3c7892081ff04ac320863f0c8a232426a82ad04a603fa165c1e702cd094e320863f0c8a232426a82ad00260b2c3a28643118e124413c81c704a6165c04781171015094e338864d0dd619ac32386d70c7e19140098253114a0b2c3a28641119213541568643118e124413c81c7011e202c05c86350a6a14ac183830305fa0bd42f085dd0c260e6c115878f03ae05143de8543062a249448c84250ec62472129c63f0c86191446386411192040404e82ad09aa14c4184830304a6122c095827901222632165c101013a3cf2129c0dd0e89040608086470cd6190431f864511920ab426a81c3825603fa08bc30305fa08d2080c6410c7e191446482ad025602e432188c70c6a14d4298852b06120c1c32f86d70202202c08b87450922))) (q (q (ReplayFast.packedGroup 6 0x1742958435114e190c465830305fa113c4b6405d80ba00bc320863f0c86232c18485350a6214ac183830305fa0024006800f0216021411d80e10f061c34406874b011e25b446f859d002e229c18e886e80bb000c0a2805d005e190431f864311960c24298830305fa034c4b6836f01c21d2c08b8516828b0174320863f061214c418180d306de03843a58117114e024425c8782822f00bc298852b085e0fcc04485da81a70dec02ec02f0c8218fc32188cb017214d4298830305fa01740a288a70916045c29e853f10de1f0c1bb8033006a004c0fe870d0e9604bc1e7807304f21964368866301a6024c17441178c7e19040a288a70c86232c0178a270b3a045c406414586aa017401786410c7e190c46580b90a6a14c4295853d0a7e21bc3e1837706320c74019801303fa2224001870d078e04bc039865d0d461b2421783f307ea22dc46184c71ea9017605c86410c7e190c465814510de14f401785310a560174007832700061d7405c86410c7e190c465886f0a7a26a20a2c35f054a003c001802f0c8218fc18485310a560c0c17e8187010e022c06e8253046a10bc0a2874a830f00bc320863f061214c4295830305fa03841298109046a061c3a544fb801e000a1aac02f144e190431f830305fa258c11a822710190a96320863f0c86232c05c8307060606c43e1853f00b901d61af81b0806319143218f0a802b00540188075054a0da41ae81c7805e190431f83090a6214ac18182fd0476038427d8435101a1d2c0e3896c854b01d400a8031005e190431f8643119602e4298852b060e0c0c17e823b00ba203429f87c303620d7c01a82a5086a1d2c0e3c093114d01d600a86410c7e190c46580b910de14f41bd805d805e289c4e386410c7e0c0c17e8670802b04e4018802f0c8218fc32188cb017219141848535060e0c0c17e80150e1a020c040800700ea21bc29e86cd038e155402e41c7864a012c11a815280eb00bc320863f0c86232c05c835f06d200cc02e87c30a7e289a00ac015002602e41e781ff025e00c419586410c7e190c46580750cba1a8c35481c710de14f42478354838f00c4017835f06d2251c02ec6410c7e190c465802f0a6214ac21a88a700ba104432689f713f2175c7768a0080bb25b44ac86a7081a3bb44af4015806200bc320863f0c86232c298852b06060bf400a800b038e21bc02e896d04a60d7421a8517914e113e2ce82e9846a2032129c02f12da190431f8643119614c4295830305fa1a9c11a880d0b3a229c776842e80bb190431f81c710de0c24181853101c21d2c0378031005e190c46580b90a5612e43c18091114e10d41ae805d05d1071e31f864106120c0c29880e10e9600bc32188cb0172005c1ab88fd0c9a237a00ac63f0c820c24181853101c21d2c09c802f0a560bf408589090f06024404788a7101a10d418686410c7e190c46580b906060bd446a8357002a21bc3e183191222094a018c6410c7e0c2429a8531060600c428b80e10e9624240e38519089e0dda28cc63f0c82190c46580b910de14f44a0844f9026113a28bc6410c7e145c3c18535060e0c2401880830e1a190c46580b90a620c0c070874b0a32184c186835710de196c00a87c300ba24ba32dc03111b50d5e24883cf03fe04bc29e801700ea0d5c32e86a30d51184e31f864106120c0c29880e10e9600bc29a852b06ea10d443788a7002e024446f4519805e190431f85350a620034005837509f61f4c43745178c8218fc28b8003001a013c02686750fd1145e320863f0a2e21bc29a8307061200c4041870d000200bc320863f061214c4295852306060bf407081090e9620ac04580e9002e10bc23c88c311ea229c1f488b68a2f00c4298853506ea003449784b9805e190431f83090a6214ac18182fd01c204243a5800301163d1c11a8145914e024c40640318c8218fc32188cb01720c2429a85310a56148c17e82f5002600c429d853d0a7e21bc3e181fd06e600d4019802d0e961c34096827909220f3c03a8f730cb21b4433180d1013a049c3cc80a1116e11e4482805d1eb6042202ec02f0c8218fc18182fd0f06024404788a7101a0c6411d814500b90a9601786410c7e0c0c17e896d0476254c112880c838f00bc320863f061214ac18182fd021608ec0c3c783011e2032018c61303fa25041b785170c7e1904018870d025e004c0c386c70cb601ca0c3c63f0c82184c4a081fd0026190c465867f089e05540cc87c304ee0612018c61312820dbc0fe8013005e190431f864311960c2429a8307010200cc01887c30e9609dc09684910972146445386750fd2011c3c18091038e034c1528665101a1b1c372867f0272061a33ac63f0c82222401780b90ac628bc4fd864d12cd146601785310a5610d225cc6410c7e190c4658491005e14c4295804b00921fa43c182a90972071e04884cf038d145e009802f0c8218fc32188cb01720c2429a85310a560c1c28c8517079e0f1c3868889010200cc018804b00921f0c3a587e90f0609dc15481c7012212e2338c963047608a440641fd8172190431f81fd03fe1f0c019870c8c27184c4a0464d805e190431f85310a560c3420b84b88c27190c322855d0332113e29a8523060e0bd422744fb805e190431f8643119614c4295830305fa08ec21a880d0b3a229a269ca2f139208a44b344b9886a) (ReplayFast.packedGroup 6 0x145e298852308ee14ac25b853507620c0c17a85168a3316f44a445178d52098428b89f3147e09342ba451785ea0c0c13083a70a62148c23b86e50a2e19fc3398f6881ff176c28c80ff13ae190c31f85350a461e0c1d885c908da1b6449e45db8a3224f407f851913ae190c31f85310a461c1c3c1825d10bd1466321863f0a32172421b869b0bb51b6618485350a460c1c18182f503ce1dc40b3806b0246022c00180250362002c04245db8a321b6429a852307623c04321863f0b9608f410d8943051e26c404585da8ee3079c03646d98a3203fc321863f0a62148c2e585c9086e11e412e86d793d21a6e1d383348a33146407f85350a460ec44f9894b05fa0bd436b829b0f61174600483768b7b16f4321863f0d35146629187a70a6a0ec436c851901fe1dc43d883a70a2e1c2c2e847b186060bd40f3870700da176c3d7c0b704c51ea621b83348f4f1b6407f85190a6a148c1d8877105fa0bd414d86d7074e022c2e8c9410ba218744a445d18c8618fc29a85310172227429f853d0f62174443047718c8618fc29a853113c227b430e83a7017222742eb853d13d6218434283728db303fc4f489b10a6a148c1d889430daf0c0c17a87070eba098a2edc3090a6a0c1c0f3806b0376059c0018043004a021228cc5350a6214ac29184770bb60ec425b86d70ee2208c28c8581037202e430e86d88ebb079c32946d78a6a148c1d886d68bb714ac29184b70a6211dc3228641143a1d7451685db095e06dc45488ab0ac21f62383c1e702d51b5e1d386e48aeb017c51c86450a6a148c1d885748c9b187430145d192de0dda07fc15501fe3c042e886430c7e14d429183b10c9a172c2e4823d017a057c0ec806d1295193607f81551e02190c31f864d140a12bc353c5c90cb310dc1f7464d81fe0554780864d0cb214662958523096e14d41d883a70a2f145c2a685188cb30e9c14786430c7e0cd421b86a68c9b03fc0aa8f010c8618fc50e84af0b9210dc36b45198c8218fc28c40ff82aa191429a852306060bd41d8826101fe28e451f864d049a15d6789815e81ff1e0c29a8523076203fc0aa86450c8215d4326861d0d1e28a451883a70b02226c32c81550372194c33c464d817219342c087f68aeb055417a830304c21e0c512879f02ba20c419984370d0619cc33c40ff82aa191429a852b0a460c0c17a82611ed20ec425e80ff147228fc5158a331eca09342c0881e81ff14d429183b102aa0bd418182610a9e03fc3cf85750b0202e4384861d1e0a1c1a3cfc24d146d1e662c087b48f07282c5088a07142a1e0c3cbc61d01711e3e11389728ba3190c31f85310a460c0c17a825f08f217423c5c45106691aae35589f28b7b190c31f85bd1dde017a2dec5b70b7a20823c1ca0b0b0228223c0c5d70b851a6e34d88908ebb1d7451b4771940e28a42238a188d9b190c36687638f6e14f43d3475d9416111c50e474b861214c418180dd007d198e08c866300d11d2625789a68e1714ac29184bd011612da33cc6791295153e2a7854d0e151c36321863f0c3a16ec460470b8c82017c2a785f710591c263228641017222ec2fb88508e0f191432080b90bea226a381c00f029d1b96320863f111e22442fa888a8bb7190431f85db0a9a213c2fa884c8db3191431f8a37143e0e9c25788930fdd176e320863f0bb6212236bc3ef14391b3e7a98f6a8d9b191432188631172150c3da46ab8496265a354c2f5060609843208a3913d228dc50e824d088e017c41485f507dd1a96332815f13d11a3e17a830304c2199451b86a513d919d617a830304c2282c50a8a110cea275a341ca3708a2263a33fc67f0d1e284233fc6830cfd1a9e33885cc8d4b19140af8f1300bd1a6e40e85b911191a4e3228643115e16e4413468f940a112c4c14683888e11444c34681885a16aa332c66512ee093c3cf459d8c8a190c320859c8cff287c22489928cbb190c31f80b90f5219742a0886c8cf30bd41818261128624ec4a486758c3a1f2a339c0870232031a338c23d04351996126879e8cc70c242988303017e008c070465d8c8618fc3d487c08cb718742be46598bee2102329c11900d9193618182f504c203fc02f46139476287c3428a008bb722ac2fb88ac8b3b23143dd854310d115d64f3824d1461153e320805f101e17d4408454d8bf617e400a45198a2e22642fb88968a2f190431f883f108a17d442144b98c8208ac41d85f51071113e1c689a2872315d42b980b886f702e42b987f086ab21ec43c85610f9d0ba615e810a854b082c04042538af214fc2e041fd858218620e3c3db09b214e20c3c3e30101042e099810a828b0024381405d816a09fc02e41178a3a14841cd4109892a141c1ea853881d315342a7803a81a70c3c1e2839080e709e4248851b1dc6033a02ec49901b9005631f8641002a045a017c1d7037500560a280150c8218fc05c83090a560bf4017801300ee000c38680d3025e07fc1e780730f06194c0848f4f0cfa03a4377885b0f32230c33982c509e20452017c02f06060bf431f86410a6201742958435114e190c465844f0c7e190418483030a6203843a5802f00ba14ac21a88a7028a0bf447e896d0122032c3c18991105604220a2c05d000a002c0e341179ed61e0c069c05d005e190431f85310a560c0c17e8435114e034c04a82e881a7190431f802f0a62)) (q (ReplayFast.packedGroup 6 0x16042b5492f81160ff248fc3430ab12476036806912370814042491386f2148423d4911831e22440b4815104f6243e16d8262920b04740f5806c91fb100447cc4a707f921b611e8168841b068c1b4886d029e0cf4106883c91eb09340ae48e184a2057246fc43711b710041fd48d5837a054c10e83850aca234619484010b4923260de8f14918f0be417f82349187093c10d48bd856e080418548b7886e16fa45ac91d12360c2a0acc24d02b122ce1268216915f175c2d048ad881a335a455c38d1715229e24f80dc914b08342c9489f849a22760ae816d107e054244dc10d0159209622588249133111c199489789be0e6a449c3d7067922460c78166911f0d44350488d850606ba445c437068106860d08887845a0542152c3df054921be20b86ac90db068c1b4855890d70fac430c343086e0cfa42fc5d50b55216e21b869a90230dbc408458b8576162a3cfc2810bdd09a61fe83f7000210dc3cf426584d20bbc132443d86920c4a1a3c347087a0cca42cc5bb0a9521460bf815c909f1094194484d801a002452b484390860ff2424c425108b0fec421c0010651210603c805284ab065c12a8168907f087410b483d87ae164a41bc343064120d62c085489063064c0b3482f88220faa416c24f0fdd209612880ac904700241af832690430d6419e481f86ba0cf240ec3d90761206e0b9813e9023002419345738ae615aa407c25102bd1a5e253837a8cef19dc34b47f786ba0cfa3fac38508020ca23f9c00d064e0c9424984df0a711fc624b85ee8fdf089410b47e986861f9e20083268fb3170c2a1815c8fa708740a947cb869a0cca3e1c5d70b451f063c183248f7b046403347b784fa098a3d9c22d031605423d8c227042d1ebe1ef80828f4f06240b347a5872a0ca23cfc3270f070d0c199472d843a16ba386c34b06651bbe206841119711bb6710840f19891ba61c686e5881e0c5a36dc181027d1b6621b86d787420d02368c33d0d970d0c18946c9857e162a363c223042d1b0e1a183a106791b0620783ea8d7f06f40a946bd8c0a15fc2b346bb8d1a0baa35bc00f06511ab61c683168d53003c0a946a586be00e2351c00b10551a861c683128d3f088c669469d858e1bb2039c12d00e5163631c858c8d271a4c05c466b801219aa1e4c0090791034e26580d28d33190c48945e18c7617822efc63b0bbd176631d85d88c5318dc31445dd8c761772038c12f00e1033e09680ce81a304b406846118c7218422c4c63d0b1119de36386768d1f1b44356468d8da21a32343c6d10d0d1a2e36d86b68d071bbc35d451b8d92146a33fc6c30a3519ee360851a8cf31afc28d46758d7a146a175c69f05d504460948110822704a4089411582520452174c04d05d1198e3218f2a83fb19040fe42a5826e0a920c3c137030d19560078326820304bc0804633800e25aa318c49b1e9118be00587a4810b04dc0424083826e020a040c1370101049e0988126824704c409145938c8a164a2c8c6450b21163e322858e81c304d407040db826a036a06ec13501b917ce32185f28be3190c2f845ef8c8617ba092c131024918b631f86328c3318fc31846178c7e18ba30ac63f0c5916f632086188b17190430b45758c82185202ec13500b9153e1a18544830b0614175869d0db619ea28cc2eb0a363ce435045178d320baa1ddc2eb0d461a821dcc11900d10ed603b805686f7021c08c80fa865f01dc0334309888e0cd20f9c3bb0a420ed207fc32f06f607cc07f865508da190c31f85cb0c8a14d429183b10772155c374851702c20c2449e43b9865e190c0f9863f0b9608f407f864513ae155c0b6815c865f190c0f9863f06f6172c07f865508da10dc32285350a460ec419785570dd2145c0b083090d36250a184c3090a6a148c18382f50ee201ac09180850723022c781432f8c8607cc31f85cb047a03fc32a84370c8a155c0b6815d0dad07ce1bd80ff03e60cbc5058a151422187400a85170d0a28343038a08865f0dec32180ff0c8a15540f98517077202241c8843706860cba1c8c3fb063a000a197c391074e0cba1dcc30305ea098c1dc45178dd21cb21c8c39112850ee6291853507220ee4298847f12860e9c28c439183e60dec29a852b0a460c0c17a81e70e0e098c04485170762194c25e41f38cea19e42958523072212f438582f50606098429a83b101fe14ec29881f287230bd418182610a6a148c1d8837b0a62145c1c8808908fe153a28bc64301fe19142ab855506f614d429883fd12de000c18e837483e7145c23f8575146e28e417a830304c227a43cf805f0c4218d433985bd0d4a1a0c1d1869303e6162c0ee86cb0bb71bbc345457585ea0c0c13086730a9f1a3c1d385bc87230bd4181826113d228e43cf854f051e0e4228bc66300050e4677d8a3686f70dec28b8a15140a12bc321863f0d4d0dee1c88517142a282c508861d140a18fc29a852b0a460ec425b84af127a22640f3837a8723145c4eb8a151416284430e85310a4611dc502863f0a6a14ac1d884b7095e22b444c870d072215d40b681588aeb206c07f45178a2e250c1d38f1b01fd145e29a85230762190c07f86450aae155431f85310a2e17242e58479017a02ec4b7806900060dd400688248a2f14d429183b10c8603fc32285570aaa0c0c17a85170dd2079c38387710e5a01ac41287af1e05) (ReplayFast.packedGroup 6 0x191432083548e970c1c18182fd05ea24641c689208e33190c31f85310a460c0c17a808b010e11ec12f85ca876b00141da46fb8b360502378c6430c8222142b087d08da7022447846cd881a0c52359c6450c86190444087ad0a7e2212335c35f0cd61acc19f467d83b201b233cc0b90abe0052314c21d080216ca173c2e713f5188622583ee8a8328dc7768a1c898f19f478143c981fe03ae0758343079208f426386ab02d61b3419e44c7847a0cfc19e84750da61e221e4c217043a190c320878f0b5a28f21a9c44b147d0b1e0e7800b029d07e611e87068167093c2e140b181d602cc16380ff03f214ec2a18307060627cc05881af000e05744dc882b0d5506a61c28647055102c6469853d017213bc1a186350a8213240d48901000e0cfc01e85310606000c05880dc8353123c2a183530d8a056c0ae86f1059e18a2059c2c701fe14f405c81f909de14ec2a1848f01d60d0c3228635060e0c0c0d485410992188419e80b31f061c64096890106a6005c28d86fb079a018c030879d0f0a0b3c08a40b381fe0d0c19f82c70a760c1c18181a903f2129c33c803f00760f2436780010e96131c05980f5135919e607f862101d614d429580770736191c2638a328c43188407f44c7858e14ec18383030352150c29e86450a6a14ac1cb84c70f5518861a185350a460edc19e42c78cf203fc1a1833d067e14f405c81f909de14ec24780eb0c6a0c1c18186cd02ce05ac0d8823d0eee000c05d89a90b6a3bb451088d3120212a41a9821b0d8a0b1c3104777801624aa33cc0ff068603ac33c8777000a24aa3bbc535067a148c1db803900ee24aa314c5b90c5119e61a180ff067a19e4369c16b0d9b14d429181e7076d19e61a180ff00ba0cfa310c6f10c511676003818d00790f2e003896a83f303ac519853d068614ec0fc859d0ace0e144d884c683f3150c29e83430a7607e41c285650796131e07582a9871a280a0fcc343098d03ae1a181f901720aa42fa80eb098f0e0c1d0833d01fd113e190800d073504f61cd81139e060e5a075c13d055207e405c85f70c8a190c2b280eb10aa06dc3f240eb8a760d0c0fc8385055204f42b28543079602e4075862313fa0e3409e40eb827a14ec1a181f9070a0aa42b285430796113c263848f078a182431a867901d63c8c08944c7871a23321e5c645064a1e8c4d8879a822707e409e80b9055217d4304860b0226181c1c680b90c8a190c320863f13fe16ac0e189a30b921ddc2db887c822719140e1877881d704f41548609091e18d41e2867513961b142a18565070a181c0fc80b90bea0d0c29d86450a6214ac29183cb01d612dc36687091362039443e87930c4216dc08988a9013a11ea075c2a9027a15940fc80b90bea1914295808b098e03ac3ee82e90005131e2a18385027a0aa430381f9017217d42fb83430a76191432186410f421c244d8887d0b6e212c4d185ab108e0c3c4ff43cb8dbe14ac29185b50bba09d41e589d7096d0f2e322830305fa1b343ee8f6f10050aa609e81f90172191432186410c6a14ac29188c5091e0f2c25b88bb0a9a13bc3a488570ace15a41e284c705521dfc07286d30f290aa609582a91e411b4e31a812905a219d44e581148d4f0f3428d43cb83f2187c29d83430b3a275c1e5461f8c8a190417e82f501161c2c14d88bb0a9a215a1e5c0b9060e0c0c1e581b10006002c49143cb81723bac491413d83f21914320861f027a22ec2578a1b0796278405c413d8c82190c32281f90c3e23141a1859d017204f451885d70b6e28bc45889a30b5504f62958523096e0d0c29d86430c7e3bb450485c90692268c09e89fa8c3f07e405c86430c7e17d407f8a2d0c3a28c477686a7143507e61a1853d03f2187c2c085610abe03fc3698a37067a0e841c185f5116e0cfa369c0ff0a56148c77684b701fe3bb4321863f143a12bc3ef88c1036e214a30fc0ff145a0cfc21b85bf14623bb44138a1a8b7f18742df41f98a7a0d0c29d86430c8214d429585230a8226d40fc85810ac622141cb813d0c3e12dc45f86af895e287230fc4010a6a14ac3208643110a0e5c342859f146907e629e89c703f20f2e4eb8a3083f314ec1a1853d0a82271c4da81f90c86190431f88cb079614d4295861f0c3a162436986af110a0e5c09e86850802167c51746af8d5e233c31a80d30b3e28bc34289fb069e0e2c36249b58c86190431f88cb136a271c4eb8a3113c3187451649d79dda03fa4e3c6430c8214ac2918a1b096e12bc45f49b58a7616042b68385071a27f44d8c32508370c1c181841a8f7f05d40ad45418686190c320859d0a8214f43df49a986060bd413149a781ba00e24b5c18d029d20261148140900b190c320863f100a201c4b58808934714ac29183f1096d264e000852b05fa3d3c7a648538c86190445f85f710a5264608580f4931f06f409f492784c605a2491c9230c3a249a4c6c3a11de1009e0138084931303cc020806691f716ac20088fa904f12bc1f7413d860e0c0c32a813d064d1e264f9824d147d1cae413872b01421e224c3c24b0435260e50f861d144125de515861d145125b61d0838292d717dc7864967831a059a4adc34906612566293851f093e12647a5495389ae12f24a4c00f0649250e1b2833f092e15524a0c2070b2504961708124927b00d414480e08673126c24983389277)))) (q (q (q (ReplayFast.packedGroup 6 0x1ffa028c09d0a460bd409181270a6214ac18182fd0002022c02a8235085e01dc4b9872101962402024c6450a6214ac18182fd009601440458049046a10bc08087fe80a314d42958112809314c4295830305fa022c11a842f0dfd005604e852305ea005479e8049024e048c02882ad00bd014629a852b0456184c1cd8397061a003405c80150ac207ec31f8635021e01443888003014204b424880ef01160f3c1ab81010efa027c3488a21095a146a087c63f098e1d5202fc5350a5608ac309839b072e003400a80b903f603fc07e84d5038619bc1cf864b0dd6040430885970b32017c025806111160d5202fc63f0a6214ac3828f5b085d012629a852b0456184c1cd80b9002a158431f804900be1c4438e82ad09aa070c025866f0de6192c08040a18eaa012c37a409f89aa13343b383190ee5017e02485350a5608ac309839b017200542b0863f00be1e1c3a6804b055a135437b81c30202192c337405f892209e409685350a5608ac309839b0172005404e8635013e028402f8355009608cc0ff83cf0202195c3258f37021e17742da89a8821f183c30682eb021e19fa119c49104f2005407f863f0dea0ab426a81c3135219b42da8eed1e6e1774119859907d50d5629a852b0456184c1cb839b001a02e400a856103f618fc29887550fb60ab426a81c3073e1bac30885970b321f5c00183f3085d012629a852b0456184c1cb830d073602e400a856101fe190c320863f00a201243c3871d0dfa02841ab87db0f9a0cdc18c85ab00d21f5c2cc8946846707ec510422b946607ee07f85350a5607ec01883970a820d54119822b0c3a28c47768a1b04ef12bc245423381fe07ec018835513f6191432185550686155c0b686410a56148c3a58233097a12dc7ad800b13920c540a08401043a16cc269423386fe03fc0fd803106aa27ec32286430aaa15041a1855702da0c0c17e8277102627242438a311dda286c1738233145d121e32186410c7e187400a88c10df60c540a08629145d09de07f81fb00621d2c1aa89fb070e150432286430aaa0da42ab853b0c7e0c1c18181a7027209dc518861d017200542c681cf0fc509de1aa80ff1dda286c173827686ab150429a852b01fe07ec01883970c8a190c2aa8369060e0c0c2ab85230c26187425c81a706aa21f43a58eed096e1e4c25781cf0c110d562a085350a5603fc0fd8031072e184c30e86450c8615541a18523090e0d5425b8eed0c15121e25c85410a6a14ac07f81fb00620e5c30986250c46191432185550c8218d418382f5095617d444088850ae2160c2b787ed10e207b403283370f1a21dc0948115090e1a9a25cc5410a6a14ac07f81fb00620e5c309861d0c8a190c2aa8343102612e435089bc8c2719e411546098c8a190430487cf0fc2157c3ee44b98c2607ec40985410a6a14ac07f8031072e0c0c17e861f06aa0e3443e8eed0f260b9c4ff82338466089440243558c8a08ac1aa84b910f206cc2b887ea8c2703fc0fd80310c8a190c2aa8343095e184c77686a113ed184e07f81fb0062191432185550686184a30fc52b01fe07ec01886450c8615541a18523096e3bb4309c87d0c170c4c5004609837a19143208ee706a915361a186a08a8328b407f81fb00621914321855506861a844fe43d18e96205c40c85610f8d09de09c8a1b095e14ac29184b701fe07ec01889fb0a6a0e5c322853b0c8214c4517842b081a21cc45188a1070e1d2c2c681cf0fa907ee1e88a2d01fe07ec77683d1146209dc30e86d31242000c005865c87a303fc0fd8eed04ee0f241f386430c820f442a0861314760e342d584010621150613b85410b021e5a2a0c3d103f609dc2a0838d0a9a27f22a0c5410a9b1a1451a454187920c4c4fe43d18c0e005407f81fb1dda09dc1e885810c3a187c2b3887d1e06248a1e8c0ff03f609dc1f385411e1e22ba13bc0ff03f63bb45118a2907a2289c303827700290f4607f81fb1dda28a451185350a561a141cb89f9071a08ac13bc61d144907ee07f852b0a4612dc0fd8a23143212bc13b83d112ee19e424543d192c6288c320830305fa0b9c51382350c0e089c4034277944a07ee0fd8a2d07a207ec13b448b8f1e0e0a1e8c3c90f2a14ac29184b70a6a0c1c181800d000a002c3b1865d072e06c425785f50f261aca13bc6af04ee2872173c6430c8223ea13bc0ff07da10041f7843706820e841c18385071a0ca44fe41fb87921e5432286410a620c0c0fd84af0a9a1d2450d85810172257c2fa885710d23d844158f4f01ba1dfc10c808f0e8507ee2958523096e07ec50d858101721c244c1828f0ce223ba0fdc3c90f2a14ac29184b70ec603fc32286430c8218d4173858101721c2445c88bb0c3a188c312860b0c0e18241f6848b000615244c9827707de1de42ee843702561b7c37083410d8a0eec1d0838903f60f42173c3c90f2a14ac29184b70ec603fc1f683ef086e0d041d08383070a100419482e68f2b1e543cd83ed08023dec492841112111e6e183830305fa0bd445a4795860e0c0c17e82f5095e22d23c9ca1b071a27da3c7c3a10cb20d023b1c6450c860c1c1818f61000a002c4328863036214fc3b14789800a3d6a3c2c24b042d013e29a852b009e0e6a32ec307060600147b081b10cb90aa61548a328de31bc443f47778ac21f1225cc641045621ec2fb84b886ab) (ReplayFast.packedGroup 6 0xd7c3238327067e0cf41ca83d30926141c03041fb80ee00141da8055057a3d320e3c5c70f3d06a624b85f08297022423683fa827b0a2c34c4113857e16f2087c4a5051a0382084c2130109040625280dc81ff11d41a040ef89b2137c1fe40eb80b60154105808281c7065c12b8168802b005445e40b1802a1fca04fc015038d024600a810880eb00541d94061802a14e2028c0150615013e11c82f7046d013615c8234808f1524464856a806305b40a8401583f600544cb803101c620ac4dc4031802a07ec4cb892b00621a8c048852b05fa073c077403181fe07ec02782a9006208ac51581a912020c1c18189cd0362013436d86450c82011a027c1fb00a202c4027806080a301d402781fb013d013e0fd80ff01d602441928343006228ac115804f037a01440a740ef9e9a016a027c22b0ad607ec07f822b0062013a075c22b03f603fc01886470c8a19041838303139a06c402687ab0f5a158409f409183f624ac07581fb001a280c0488313016307ec3228643068602c42aa8a2a812307ec0068a03012203ae0fd81130551038e29a852b073602e60068396808f15942b187ba802b011c00a809d045607ec07f86450c86190429883030352037c480897301961d042af8746808f00540fd85350a56011c1cb8a0301231b2c03ac1fb01fe1914321855510ba03ac515404783f603fc0188a2b002a08ac32286430a6a14ac023839b012221fa023c0ff03f600c451583c9008e08ac163805182da20d451c4047802a011c02885350a560e5c006800301fe00c40fd807502da19ac026407581fe00c40fd8a2b0792005411586450c860c1c1818a390b021ee403a886680a307ec07f86450c8601442aa8031013f0d0c030c313140501460fd822b002a1914321887f009f0244515404d945624040c089cc808f08ac32286430a6a14ac18382fd0736075c3784015802a011c026804f0c861904298852b0d01013e321864106060bf40078ef6809b011c00a81fb0c8214d4298852b06060bf451e8a21009a0e5c2158a030552103443a859b046a1fe2026c1fb0225011e17a8303013a03fc7768263002a08ac32286410a6a14ac0238665009a1a1477c83970016193c1e8404d81fe3bb404e80470cca07ec4b987b11479011e17a8303013a03fc7768263002a05a402386430c8216b40a48ef8808f03fc00a82f506060274776826302d2011c0fd8973147a0aa45018049882e0c5a023c031083500560fd80151eb626e200ac0150006011c02481fb0e16288402680f712e60a3c1738ef3147901360fd89b8802b027418182f504c60274291853108f601440248015045607ec3208a21147e112c2dc88290d26157c2b088150f92012c0308972808f14ac17e8f4d0092027411581fb0c8a14c418182f5009a000c07380dd008e06f42b0894b0376079c12f86ab0e321caa023c1fb013a01244b98f6b009e011c030c1fb1296073c03389cd03ce1aac363404f83f60274001808b1442039c321863f06060bd44a581bb03ce1c6412f86ab0b920d4c3e4404d802a07ec00186410a6214ac18182fd011625cc510804d05ce28f411a842f044e1044400404d9442027432085310a460c0c17a847b147e098c22585b91051012604e852305ea048c024804d01c6000c0fd86410a560bf402786cf00c20aa4398810b12e6032c002890080c314ac17e800d021501360268049013a07ec298830301ba25cc04f80cb1202002402680ff03f625cc04e852305ea049c02485310606037404f80cb12020d7c29a852b1dca0182050c0770071027e07f803103f628ac11586450c821d0c048c581147101860fd89730a620c0c04e80dd01fe0134024852305ea048c32086470006240407780cb0e620dfc39f404d809a14d42958397009202740fd86410a620c0c1548a0301ba25cc3988091062d013602481fb0c8214d4295804d072e0aa43b7404d80921914320877f013a148c17a8123002a08ac0fd80ff06060bf4018804d01de03b4045877b0eca027c4698a2b144213bc2da82e70b0e1a7411a875a809b1914320877f0456000c05c87a30ede158c3a94049845607ec3228049054e0aac15680610142000c02680b902021e8c3a7855f0ea104060fd82a90e9e1d5c0a58ef8809300540fd804900c2000c05c80a1009a165c0fd8101021e044e006892a821f07ec298852b0552280c3b684ef09921844371868309620f9c4b9842d081e1da2080c1fb01fe190c320852b0a4612dc7768685147e0aa42d585b713461daa026c003017208ac0fd86450a560bf4367810b1e060014026897305522404065872f0ac21c6a05cc5350a5604f2050c1fb147a166c2cc81fb013625ca030c09d0a460bd4091830305fa038c0458a21013e0b9c11a8060813f288404e85310a460c0c17a826308f628fc127844b0ec10186298852b085e28f42cc859b0eb1012604e853106060374024805080bf112c1f5405183f624aa024c4d501fa00540fd81c30cd219bc1cf86b10c961bac30885970b32166c04e852305ea049c11580ff0656191429a852b06060bf40248051072e00340298061067a0c6411a87770ffd014632285310a560c0c17e805b00b200340058061086a08ec3fe87ff09f20f042b783aa8093027429182f5024608ac0fd86450a6214ac18182fd00920144001800d001610d411d87f90abe)) (q (ReplayFast.packedGroup 6 0x32404c47c5992a021c65547bb9932021c65747b982ea20d238cc40d0e311ede0f3867a8f5f021c6d247ad82ce05ac13e81b08f5705d440447a784ba173a3d2c22701311e5e36d879706250bde1a582f68f4701dc00080a10df31be401d47a18a3a14a41d8479d8452105c04c40dd81ba00da3cdc0770f361414034479b80ee3bc403482e102451e5e2b185488f2b112419940dd81b20374251803a8f27124c21644e780a6015c2738f4c8f1f14044a9478d88d60cfa3c3c17502e629ba3bfc0530f5e016a3bec2870be51dee099813700a51dae15c82b70ed60be415c82b70106014a3bcc19300a11cde30387368c03181c300477786920c523b9c46f076d1dbe17882ff0326249a3b6c2e30b951dae02d83df00a51da616980508ecf05ac3db816685ab0b4c16a47658bae02ca3b1c52903aa183a3b0c16b040606c216ac2d502d51d6e05180988eb3147428f84348eaf30741d38c148eab09fc06e475187f61d441ff4753844a31fa3a8c4d708691d3e22b8365067d1b86171862c879b0f34370474d8c36172a3a5c14102da21b410b4749833200f23a3c34b06291d0e22383ea88bf0d9422f833e8e8317542d14711871a0e0a385c7110e16319a388c40d0e211cfe06480208e6307640ad472f86d20cfa395c31706fe0fb2390c2250f0910ce23a833e886310cc29384308e3b05d438dc22502811c661128565862e16942b281428ac30e342b047178baa173a25dc4bb0be91c4620b8be88e1710342078bf08e13003c46a470583ee07120c3c18d030d01ce31d80728ddf0f4c3774701800a20aa2efc1e502cd0f3e0ef87a68143001405041ff8922177a0d6c3cf03fd06ae0d682ff03551a7616e869c8c330b9430c459d854e167209ec4a10279071e24b81c682130f940844101851a0402089c4e502250ba627182e883fb13a40fe46ff886e0ffa37ec3510629160e0b4816b031606242c146fb800600e404386f98512037237bc2bf0deb13842de46f3845e0532378c22504462fc2377c3d506491bb621283fb0dd7000419344c185e20bfc12f44bf8982147425f46e388220fb236fc451066519ee12e816a8bbf09e42ef465f9e62197a2c4c46907fd07fe0ff85888c8718742e245f5826204cc07b89b7026204cc07b86430cf6149417d852d05e616f436f862d0bea21ec2fd88888dbf1494179883b0c5a17d2334c2950d2a19a22fac7010bea17dc41c46d38bc61552367c5e30aad1b16200868b843a16c2321c52d0a6e0e5c099839b001a04dc02981bd026203dc317899b0c86050a33dc9ab026e04cc1c2890d071a016431781d71341114e33d868b08a5075e09b813305f60c140eb800d00a91ace0cc8169007a156c13f81008d631bbc37645b98d2616e2357c34906651aae24f80e08d3b02f428581228417082c0424699884e10a40304693867e0f541a04691856e08c2191c00906451a1626c839a8173016402984d901711a0e1af833e8d0300047b146198a22186233cc04b00cd19de0f481e100a119be00687a48cdb16ac14385b081cf0004073805a8cd70d6c1934665881e0fb232ec2c5052a19dc08a40178a5a149400b83e7096d195e1ae85588ca3000402a464f8686192e0b6855a8c87088c4a64017802e04c40998933127e022c079828f120604dc099862f126a191449640178a4a04dc0988537002e19061d88068802f190c180813702620bec18282f300ce08ec0ec8017122a22d43208f5f1215005e1808137026204cc18281350c5e016402a81b30002001400680f311ca069c4d0899f133626ac0b9838d0df21c5c00b83128c8b088c10c4643826e04c403483a1070a129c1c14641826204d404486508c7f178c2d646358c0e15b2168c4fd05a20452314c5e30ab5189618a80930281188e31685ca81030f6404045878506161a30fc0f309ba042a240c369067911f6240851f08f9185e24d8493067d075628e8529076d074e0e981d500a1184e1d683af0a8201841ad833e8c2307ac03382dd02d5150619b85411292137c32a460f867a0d0424a837884b309640b5460d88920faa305c3dd128118261eb858e8b3b0634003889102a20f2c0cfc16905b609ec00a4187800e067c1428037030e16722dcc379067d16de27285bc8b37136c2de430b85be0c2c30b41498292059a2ccc34b066116360c5814d0b0f09ec0b4458383ca01422b8c18f050205a22b7c1b3112102061028063010115862068316893b128424e86548a8302442838655092601821a9c4ff06a514e60058f5a8a6b181c2d24531895e0fb2295c57f0ab1148e003820c8a37139c08544f989c6042a277c1530506053a0cfc007033e0542269c351062513360e7800b058e0a0c0a944c9800e063425c44c789be018225cc14f056e0542258c47501850e760c7816887330e74294839889570734317800b0572054a243c5cb0ba6125c2f9442b8a1a18b220dc3d3076d0f461a583128793140c31643c1869a0ece06580208757128c49e439f84fa059a1abc3fb12a60ffa1aac19902cd0d4e24a809e8617095c028430785ba02f4285812686070b7428781f3076e049c1ea80bd067d0bf613e816a85ef105c18a42f5831e156a173c27f02d10aae14c8050854f04dc09a8007054d0aa60038002854f063401b423b826e04c411cc1e700cd08de224833484670f842c7422b801a) (ReplayFast.packedGroup 6 0x32d242fc0a1041a1ba41c681550002122c257885e917322ec000836711711cce0e78152841b0834050838d091612bc66446cb8bc6172233cc24b042e086c14e848b095e12b432e80ad07d21caa13cc40f10d5083637480a1841a02843658279000220a442e88fb10c60274486420d81421b2c47d89091051028610680a1069d083633c80a10d9609e4000820d10ae1ccc043890d1aa119e605086cb04f2083442b8001071a14f43568313082e0d0c41d833f1196021c4c2867916a5232e21b8de51196378c1268642841b21d4050c0a10d9609e410647378bc6054c155c5af0dee16b2106c909041a0aaa399c9a5033e36c2106c001041a0274186808d121a276c56c80cb187a2e3c16381cf099a06740a980d91cfe19dc11782bb086239ec20b87368557376c50b8e7518c22eec1e781e7039e133448a82ab03751ace1b085928cf30b1c0e784cd033a054c117867780a219dc185c299037502863658e390d96367c4e182791c6a0274000838d014238243598ac7019630ac5be81e705961c1c0cb81931c7e036448a805106160a6408e825b037619e471e861d0e65245614b81d10375028636582791c6a02741258c2b16fa028456380cb0156243e43086a081431cbc1b480a08d670da4359490d831e067c0b48151029e12e41798537060208d445286cf04c508062648967031a0f2c0b4815104020b6c2c380508d971b2c0458279000232844a6885d033e218c365808b10523284484c0010cf51b2e365834f0d962424000808b1b4a26bc0cf867b1b6d24263658279011637a2480c4370c851b9e11385348d97022413c8001071a1b9c36588e51222022404580011202349444f8d349203022c000867b1b76093c10b821d02a6073c5b146cb8116215c365843708d20fcc6f6824f01661ec410b85d50e5a37aa373c38d011621d444086e7049e1ec410b8da7043a1ab41898401068616bc19f8dab11df175421b85be910311a4365419f9122063c0a8819f029d00562c380148d1722440c781b5029d104e2e785c911020d0213cc2790d16104c477856b031a223c54344138d16104a47dc8551b3d1a2e13c868b11de022c00088cd111e063453e48f182ce161c48748ef800220a433d886290bf336c33d8c9e8d1709e40458ca08ad70004466453d982e021c60042798a7a15ac13c800110be1a2c466485f83ce0b2c4b3816d071a223c3568b010802105c2c08b030ace151c35fc60510bd1a2e0c6888f14d909e613c80011cf20e3435685811276100420b8567037a1a2c73d4279800219ec1a7838d0d5a160413c893b0802159c41d81bd0d1718140a785ab02da17542a3467b849622722b5c53d0827367c1c68087111e0c4c5638343067e30ac5be80a1882602821d5c5b10b560a1c0d44065875619ec03280ff0a1e049229ec8e50d16022c1c686cb086e0fcc1a7838d000237ec12780b30f62085c2ea821d062616bc29e8da70d7e15aa365c6cb067d2396234854d067d235625085b8919b05444518168911334d41258dba8d171604444868b119a022404588d5047a093c1268d25111e05a40c68a9491ab000410b821d02a606f4469c38d127523362c08889011614ec000838d0d5a159c2b583130802105c30281bd068637fc27788cd067d1a2e04586e710ea0e34356824f0ace100420b82170c0a1a2c6d348cf837a06ea444c469111123360d485aa919711d4234808c8dcf38f40458da889ab135404380891b9d1356694808b1add10ae1138e2e80cb03fc1d580650cf50b8e171842a869f0d3c04380891bbd0d3e698808b1af909e611384171de6026c04c834f0dfa168c2d282a109aa09e406886e7038523260ba87fc8757097423a843302d20eac06248c5855e08d245cc0770f4601541b188b89183032c04c48bf83021ff245ec46906810ebe1d783ad00c122ee23783af0681104e24c87a2869f0d3c20983149173041403046fb8df600ea444c33f11120d0245bc343116321e43d1436788ba0d9c19f48a98bae112c05948a3847a20fa435c86b062922860b68834911710042c088350a8e050418785d5043a159c2d9c6050b6522261a183a10a8a15dc2ea861b0b9122162e7888185be10aa43fc24f0c8521f61b2887b88ba0cfa43cc5270a5e0e5c0fd4877850217ca439c44910e521d643a808b0112348a43acd9f010e34fa439c23707020fba438cd3b010e366a436c08b010e3582403c8071b0520164028c8c90d320ec0448d3290cf021c6e448659b820224693463d8c7a18ec2a34863999e022c651485d9956022c67d485790ae022c0448d2c90af376c0438d78825704ac096809683ff07fc4fa80d090ab022c65e485399fa022c65648399072022c0448d2e9053212c41480891911212e0458828908f021c6d8483b9afe021c6f048399af6021c6ee48299926021c65448199676022459748158a1e048a3d4c3a10f51204e206860c900f021c6f347db881e1f6a402c0871945200e5ad808716e12006597808716611ffe1118b428fdb100425387ec8acb105c11485648ffb088c0a047f982e605023f9c27b04611fb621b83f68fd717542a547e582ea05023f1c27b0b9d1f860ba87d6873f0e7c0b547df80ee00da3eec07700a51f6e2068d0a8faf092c0ae47d59936021c65847d184ae05aa3e7c21d02811f3604e8f288f9332b40438c968f8f))) (q (q (ReplayFast.packedGroup 6 0x36740438d3c924f353c0438dae921b05440a9818b03a51f2612d81eb02d504a6094812d014d18e61ee88a08bff18dc31c85fe827704ec48687c90f7612bc492c38d074e0e0a486c8730275177e2ef80509213156c450c2110b2504ee49f8573013a000409d8cbb19e22424666820119e6243454288a119dd242649f89090ae7329c0438c90827724fc09d8ccd127e15cc49f8cf119e6158467a86ad0802249c4928cee924f04e4493457399ee093c225864319e504ee49f824b19e233cc10b815d02be04ec257838d0ae60e0a4c7c5e30b55260e000852f07ca269a4b5c4490d350c261d3830892d30664165493f87ce09e248fc61d0bf92246225883883f714a40fd4083841e020a445c5090c2920e61288642891712bc3324279911620e413c824b0d8e20e44488279911620e4050848b04f2088c33c899a84f320e405082791cee222c13c80a112d238da41cc0a104f220e2488c16d123d22460508279000219ec71b488b8142214c13cc279131e22444c184f111152246488848b014222444b5893f132e088c4cdc217049e3a324cbc0a11c1925ae448896a80e701cc0104891927e2244050848b122219e47258e491c9a264e127844b0c85224649f80a10916260c45c8890931f122c0508d14930724440508cc092ef15fc2bd48919a2a344c02fc05f049e112c448493d927a327a488c911121224fa4b9c0cb0155244613c891112d7028466949619bea021c6c649479b0e021c6f6491184f2122c49f809d12220284683848b127e04e405089471a2a18841a8837f062524460008910919b063c0a7488b81421f22245c8cd12c2222c24580a11c6e088c4b587851ced25ae24580a1119a258433c8e36919b25844b580a111160004466496b92c2222c24580a112d302740008201121a2bfc76b83510ad625960b683b292c309e424548cd8cf639da245c48b0142214a3b5c76b046922e6112874a89172334445809d011a02740508a8b12ca345c257848b070a2cfc45c8bec928f02840008cc11516080433d8cd2919b23340508d170142222c4b38cd3013a02344b284af12c2341c59f894717d9259e125896382e605724a3c0e3128d2586050800103020d442458385003e1b6c59f806f037a015a466c0a11982222c05088cd1212334a4afc16d058d2336445809d014200040468965121a341c1a883cf119a05b40c5801f167e2fb403781cf095619da35ac6b508a9252e20683ec927f028413c87c889770bcc29682fb053612ea032c08700c9222e05087c904f220e2444cf510bb91afe35f8566895b142431640e9931e06ea050c0e90112022c25680a10446252c444888b09c2085a445cd25116634d2444c8e501d113861278888885b092c1278e7c882b178c46585ad09c210b20f4c76b046103a649f80e9129612b404e80a1044604ac3fe8143042e08640b6826d037a07040df823d0496093c123828f171e277461e8e7d1e8206ec45d8f2303d218b42e581010fbe2b640658099012e10540e147df80021f7a41dc2cb0a7b05b43fe40e9927e0e3405084ad044600044a5834f12be1ab410b853d082e093441d87fd02860864189888b02da05cc0de828f0686215c0dd833d0f9a156c2ac806301d22c124afc8471aa1252e0508679095924fe37484ac9103355c0438db68cf3088c3a544ad8cf212b449f8825071a257c40288811295257e127831310c2190a4a5c4ad071a19e405080011296218c125821717d21ab410e822508021f840ae831310ba05b40b9834311962a1c01d80771781252e25688250cf20274050808d12962174356874b124a25361128d00929725740718be91676251e0f382cb0e0e24540c9825b00a124fe682808b1969209667f808b195d2016681808b196519e641484ad8cf20284256880509e3112c1268efb042e088441283ef0b8a13c42fd865c9123085c05984010175201633c84ad049a02841c688910d5a0fa418985c3068605742ea816d02ea156c3e244ad8cf216d41f380a1071a224449184ad0e3221ac1f4831306860cf419f8507127e201468f493f849e230c10b80ad04421972402c4011a3a20143a58925043a1f142d785eb08f624f60438cb492670d942f585548cf319e46908923895e224233cc6791245222e0ba888a925722141a04679871a2244257867906260d0c2198c9e924f038c3964923912212bc66d86ad112212bc68e80a1081a248c68f88851a1e24961c6893b111604ec3a54923871a1b42490c21d1196347a448c38d091522163e685e3066e217e44285c88fb708740a147cd8bc61b4c2ad821110791cb62f185af0b560aec11842778d1a0772106ccb3010e327205dc5d50e59028642f80a1041a09dc3e683e70dd200043ed87c5033e22440c785370a4a14cc11d894102d2155c1db83410176171c23d47db800208044478a7b010e29f23e6c0a110be083413b86e9100909de37482770fb61f34395840d079e00044b48d190f662fbc4918b408fb7000410083cf013a1f34490872b0fb61ecc492896117d62cf4491c1e7039e248a492c38d091612bc4478a928fb710340008201151e22843ed4923922a19da13bc38d04ee336a450c00106a222844664201854e0802023c581008d2486000890c9233352c0438daa91f7301c0438c1c9197178c2d740eb820a03aa42fc0a10dd20e3442f808704ee) (ReplayFast.packedGroup 6 0x2b541a48ad68eeb05d454047699a9e356c2238d508e930df419847399b4e089c65046b18d62386471d841719791c4e1118cb08d4b088c1128d0a8d33089468f4677850a0362328c3410d26140403041318182031c24f81308a23046406042e59eba1454235845f0a02150434984b300c100b612e847500590b8e28882e50c5900b61a0833f02d605a4001802d0ca216e42a982e30b99194628f84a10dc217320efc1cb03be06ea274c5810af106560c8819500a10b0627482c11e9919063098acf044e29fa309c22504462a3a2fac3d30b070dac192454187f61e3c1ff4537884a005a058c325072602c201dc36900750c461a48310802f0fec00b89a0802b005c00a44c7802e131a299c017138d14b600b89a48a4b005c3b442e1802e0b8225dc01712190ebe00b8676872f005c1d74353802e1a62182c0170b050c0600b861283a7005c0e942fb802e0d4a179c0170a8108ae00b822a8163005c058409f802e027a048c0170121075e00b8f5680eb005c03a4061802e0182028c01700a102be3e68749015e27aa0d9c04b041504de08f891c826b04643398133818204c613f80e0814b0d7c3c640a3896a0ffa047c343064d005e047890b026204cc00b80f5000204dc052890b026204cc00b81b701ed023e320890b026204cc00b80f7026e023c0dc8066811f075c04780a3026a0e5c09b86a5121604c4099801701ee12ec292830105f614dc18282f3076e240c0e781b3103e08c40d889e702d61944496871483af005c4858131026603d40008137014b014c48140a3826a0e5c09b86a5121604c409984a701ea075c05180a5019612bc4b840a5826a0e5c09b86a5095e23fa051c90b0116075c052895c811f023c00b85f5051e028c10d40a5819623ca051c1d7026204d405280a30e25023e047890b0116005c49a433786ba0c82047c90b072e12ec2998525060204dc098813305f614b418282f3096e17d404784790e7224d4034806700020cdc0d98053064e1004494853111691ce639c8135072e04dc292852d096e0c040998903001a18bc3bd8691125a1c8a39cc135072e04dc25d85250a66023c23c86a503ae23a406583ef11e5023e292852d096e17d41478133026a1ce43ba88e9011e0862474c3ef12b919464dd88f711d205d4475431f80020c7a1fac00107ea0ca2324c0070c910e5e29b852d072e245c4858301026204cc17d830505e6005c07a8651011604ec45a4917921604c4099801701ea194448b490b8a4a0bec29682f3053627120ebc1d7097624c44c5897a83af12ec4988385026e04cc48589fb03ad242e25d8931070a04dc0998059121524c625d8931097604dc098899512ea25b403449758976129c2578975130a022c49a498b871a262a500c3430ca927ee317890a93bf0e144a449c5897a17d24ddc9c51376277a4e2c17302fe271225dc0170bea0bec25d808905e60a6c49ac131026603d218fc31f07f924b64968223126912ee25d808713f527fe1ae83268977149425d49fd80320262328c137026619424fdc525026204cc29684b701e926ee0c0817f137519062928137026214dc32049f9841206ba4fbc49d027a0d743be89b893eb137c217447b8a0e11ea4f9c34d0a950b864f9816b05c20142040c081007d27ce0b4820302d527b60c881e302cd15d62ba859b059a16f224cc499093e0fea4f5c49f0ea927a6107808493cf059c12f49e1857a06ea4edc1cf0375066e0e4819b029d108e15c810a859b108c1fe4115859a04524ebc17f11c11da613d87688fb3111c12687d91131273612e816893930dac2ac49c789ae140c03049c39b9a12bc6e049bd9b5612bc6cf41258606143c092816a8b270f5c16585930326163a4dcc00f02a126de6d884af1b7926d626d84bc93630f5c4a049af89b212f24d6cda30c0e369a4d5c8ad1cb239842088cca915b26ac4568cce9357105c2078e7a9353083c40ac067102a01aa312c29d0c490f961f28f448c4b09c428b40218c4a00822f8c5b10b56128414385f0934f10941fd479389ae0fc43c949a589ae124c27f80609343268419349a3895e17f23f9c5ad0b9e0ae43f949a186520d4c1fe499f82da05024c4c507076d131e19383250926131a449c36111261552452c8a50ab11f3e0b987ce93070f844c1490d80162432436c001131121964368864830f0bfc0c346a580121a924cdc00500ee00ea0bdc17b02ee3cb24bbc40f194d20fe41f8152927b00943d6492182ea04fa488c3690ab51de61f088a484770b2c11d87c9032e1de2409c28f0375125e240872f06d20664283855b092e11ea3e6c19902d11d6e1548ae28d7f068c00381508bbf12041b487cc899325dc198891102b50a9e26482a7031a0f2c0e485de843f160435f8544833f283c718819f1d8d04ee09d821f127a1b56207872a8d831a5414a44f19bb2021c6bb421f8eb61124360875b089204ec10f8cc90d5e343c000867b0d16336a10fc75b089204ec2788cdb10261abc1f58d1f0e96343c2008403043a087c4658d20843f093c22482170166087c2f080ad0b8a1b544e582d089e304ec3ad844904963c1c68783eb09e2085c200840d1242348249fc5d50ab51d6e49f813b19f2103c000875b1c66266c33d8e728eb724fc09d8cf9081e088c1f5875b042d266e50980010402067c57d86fd1d9104ee245813a932f)) (q (ReplayFast.packedGroup 6 0x2bf40ba8ac69e8f080c0d746f5856a1bd2048c425109202441904f45801a016a78fc36b0641075e1ea81d689bf019c28783b087f302242338121026104ce0448f1e818f04cc063425b8116137c1ed831906b6096c1fc4f3d811204c226fc4d909be0fe279cc0091eb5021610783df008a009404242bb822616f415d86a89e6b3194635861d18d13cc621283f6918b1aa427788c4942f0f6c1b944938926285a276cf250755084610884ed107a0cf2797c3ab09ca136c77148eb801a10944278f2711d60c9a796c39312913cae0308f27884219ba790c35d016110be294852f085e3c6e1ac832107a6208222ec46f08b93c561ae8908947f0ca417d8326942b022423f420586ba0aca034cee3142a0aca013c82b0ca601a410280268fd30fac3f488988cff28fc33f8f150302396a352cd4d153605fc6b146138d4a184a78ac1730cfd00be16d82d305e20bb401749758312062c02844bb8312062c25d8861845e014202ac07700a91e064ba88610f011f6e3ed88ca8adb0e342b647418e8217224fac32713ea0c92789c7950fd21832787c46b0a823d72786c02b09460de2784ce65095e3962274c61d09d111c62388501068127ce0c089f29e0b057c1d081d90ca53c061e483fe9dff10dc3394efd889202b2152c1d103d9012e02582a488f3125423c49a985e226a22e0c5d70b813be61d3878a883f107c22c83f69def0d6c22b833e9ddf0a2406c46c382d205ac0b681d90d8521ee208853483ef07dc77e42e786b621ea144c28905cd1b0e79f86c3106935fe0b5839f0f5a0bc413148699a02022c658460990d2021c0458d7e846708cc304833c9ddb05d469d4717886e1c5a774c1d910290b5e16b80668c73095c18245558ab618e42aa490992121552773c38d0d5a0c4c20083430d79157647a824d02da17042ea855c8793178c36585cf05be0f22382c2250d81045e26c811709790f862b1870486eb178c367855b07c20dd24d2c0090d060d7c45389a50679229e377882086230d2418888df06651b060c0814089c3002445344538906114a246c4e10d8109ce24682729dcb021c09a41378a4204da270c09d09c100b6032802c9dc71094421420180120802288c0870a213b1e28089ae8337001c0cd4e4d800e08026c0c2b50b35271626c89c482f705cc0bd4d7b8bc616ac15d88ca8a13173c28485ca81070f8c01980829a2f11243574d07800211ea2fac3250bea1b4c2f1852112110bf617e8332998b092c6d94cc1844630c217ec0ab003205720d8c1b105fa06aa65fc4d90a0212dc04589ae99370f5c1db4c97849a093c6ab445d88ba0182279c40f0e8507fe125824d03fd13161258b5c88a7131422943e584260f92242c4f309091da63b48c971ce2112473e4c9788961144733478f849a3602360cd25049a34d235ac6c10a2d10ae2158223044a33d2215c42b19751216242832d077e19d635a86748c6f18dc513878e95f719541184a3f8cfe2bac0ba8ad48d7b263c35e86d2947b286412dc4b500c1095e12d825700a11ffe3ff8227044a2cca51dc343106928e62c08566940b01dc0e78a04946f01dc40a4a3584f2000a519c24b10a128c60d989e907c60c92517c28901b128b60fe85ac94570d3436f4a29801e19ea499c35d0aaa24cc2f387f08a8b17542a2447b86ba11ea4efc34313bd289e0b9818119a128961138e3a8ef71dec64d8d69081e35fa3bdc4191926105c6b046a583021a9232fcd47044e322a20cc411081a323a139c09304e6106432f80ce8eeb147c29384b68d1f06043bd467f9586386c0bf8e048c6f2a243ba8a7e89132bac09d8afc859f18dc16786dc81a7132c244867f0d1e034a511c2250b4125364a68cbc8fff1ffc5c24a21801e1a2a50fc5210a5e11e2058c00d01612876280850500d9286e2f186d30ab608440d344ad884a0ff216cc5cf0b960b642564a1987fe0ff42318a178842018250ac3db073527fe00789fe94270d640304a1187aa0f8c03445f5864e1b4c1ee835288f70cfc19e85f513490c7e19f847b06790b9604482e485671094190831f064d042e340837b0566042a507c7eb0b9d283626f8060941707ac12c4a0989fe12f2503c24f042d281625584e68f53194c3d4867294070004500c46913f70ffc4f5c3fb06821a4c28084d70c2e01824f3c2d90c59271e23487508a4b0abc29249c58a020f4c03049bb894217ba359c55b0d66155a4d2c507098d191e004872f1022191c240849309be141c2fa806093430d74234833e815f0dbc0048811015e000a4cac0a10005262e00786a9029e08740b688c1076626162008a0092f703ec07a82b30a3525d62eb854a914f00f4453865492e3093442842f3867a0cfc1e982f292bb019c474806c926b0e345ab48f381ea23cc07c4931871a10f2496c3a7066124a61a4835115e924762008740922f0a240d3490d8a020eda485c223044e369a481c421108523fe0b987fc91ef34a46ce8dd10fc236ba3f8cf0b0cae0a2c3f887f68ba30ca42e883208bc3125403044ed842213b22cac2750bc11546000832489db15442ca445387d213b422948f385ae049a340c681105523ae1ed806083670f7c0d94055800a0ed415e8054851b129414685ee802b003c0b381691372053c16d801491d30f644f441ed85f20bb40f681ba916b11bc1a0478f996e05fc65f477b82ea) (q (ReplayFast.packedGroup 6 0x19643fb4ec79ed22afa696c35f1f3520961a38ab0851b3e9c4084179893e00841468179049a05740ba8cab0f6237aa3d5cd2d1a661eac64441798042127c14681790042127c1468a09049a3c1c363885c851b2094146836f1d8d0a367638009049a05740b6855b051a00f27d9c7fd194d2096412842510223ec453e8fa9849a1b1a4d7c42505661bb419084ff135d3da60b9817c9d8f3ec455d8a7d049a1ec23ccc401002d08161ae8425040a207c7638320893f00846d5849f07ce12fc7b484af1f5236844d28aab035605fc6d182330f3236927b4cf691f5336747c6c3091b493da668389d79e062d823afcda70dc6328224fc0211ed209343af8d9f1b420c34212864b14123674000808910ea1bac24f884f13ae303c79883db1d8e2aac3cd8684941310944d384ad1e5e28227b4cdab004209343af824d1b3e10946d28f69001a2d827b4cd9f002e11ec43a8d9d133b1144321464b9ed23daa010c0211b9637346cd8dad0c963e346e1899d02ea3e6c1a185491b8e16046e24f8d9b9a372c7d88aaf1e6e26761a38dbe8c9700846e58dad1b3637043258dbf1b5a372c6cd824d12c62abc6e38ef910ca3e0a48fc61d074e247c2bb855f0705192e3258dc302ea238428a8d268c9709344b18aaf0e5e0da421b846b0b86349c2ea864b11c10086010899d1f193e66257838d0e220c4c1968826933b00841f3899d136e1994651499d804226747cc8b749f4f10042984f99895e19947aac347194d26764ce80211eaa3e6425786651f360d0c189838d19593e6e787833e9f3337bc6fb838d09a61a327aacb75095e199479b8fb114f93cde3978f0f886e209a5bacdf70dd232d24cecf8700410d1e2238826804300846f18347133a375a598c3490e9210f24cecda91bea0e341e88abd133a378c0448805091a1b1a4ceceeb16e525b60ba86d18ffa32ca1a3cdf501420e34356840112da0ff20b8c3a10da100860b88d991b620d1c6d989991b5e0d2436f8d2516c602247758aad1946060401049999b6a223c5b18fa515590d1e0b88db11b3236d41c683471b5e0f44556899d13321b1c431499d891a02244ccceeb16c50d1e6da8dbd068e1ab420080a107f610dc3218db6868f0b94246417182e208f41a38d9f12c62acc0ae816d1bba0e341898c170686266c5b44347868e2cc4132496d894e25b4368468d9bee2afc7d28b748b2b36741a4892d1b490d1e7cc8f971b461a841a18f9a82e316540b88d9f02f3205c6ed417182f21a34598824d068e3c1c0b8468d8d1a205e0ba88f48d1b379c1268963156a26540028b6a82fb1ff465a41799b4236ac6d18f55049a36846d1888f15560e344ce89991e1e028469188c3101e238410b829d052605f40bc82eb0d1a368c6d081dd1dd616041cc8233102d1d7e7cf8da68b2b1d7c2ca8825849a1b1c65445958ebe3e9c29d8b3102e20d1e12682cf842e088c65388291df220920b8cfb1049a3e4c7d1834702be05742288721118605c40b785c5016604a410b829d059e3cdc2ca4b3181123ec41268fa9042e088c001800516613ec60b988f49f5f0d2c3504fab9576159453e4fa79e1e09344b18fad1f563e9a7d6c0a10d8e214a7d5cfa90e5e3bac21b8b7510fe2dba7d4c217044629f27d3cd2f01423e8a787c0891e1d3e9600289949f472d247758a948ebf367c3af8fa19b3a3e5c43a8ef91b493e5e7cb8b608ebf09346d18c0f01420e3465086ad0626085c200834307fa02547b3833d1d8e13743af4f9f8f6232827cec8751f2d3e6e3c682649f3302241324f979b3a368c1c68eeb07a22aaa7cacdf30e4234ba7c9cab11dd62d9a7c8cf071bcd1036206872a9f1f37842b28ca88d8b18143624f679ece0cfa7c6c72b081e32ca7c5c41719453e263748ca69f0f368c3748ca093d70d0c4cd451588d6145404489ea9f0b1ff46524f839dd62d927c0c065000522661a6889885e70bcc4a4473f939a0974061816d0e7d172e2e585090dc205aa32bc5e30fee195c44980e308de064c7bf83531af51fa622387e88caf207c0b389b10cad3dfe12b80510eda05aa103c6cf0bc6081c3594f7d82ce05a40ec823d0cb61b64321425382da059c0b481d9047a094a468c6cf0bc61de42ad46358c6a181c1c288d09eef00241af8f769ef7002401e80d713e93de60008f77867e229c23784c6943708943fc46238bc6286c2ad82ef04fa14243114f7586ba10ca4c2c743130a22627b9c44b04a225ca7b8c5e305b124fe0b6893e894b11d425885b9094a173a7b7c87d08293db60e480509ec7178c7b186ca92b302241ff8f0112b20dc43a849f387fe21dc2e948499e621bb442486cb0a06027a4acc03d12b21d4205dc9f301761b02327c3330c9e05727b5cf3110923bdc4e283409ed311a42318457084a3cbc78d80609ecf2a7419e433b872e0cea7b2c5270a3e12f420f4f638b9e0b7c0d0825e9ec3059c4a086ce9eaf09743e64f5592623672506cd9b0012127e6cd8a3f04d1126e0bf846d0fae348a01cc49f093600e2133c3d314190646028819304cd01f603e8191006d1be637c80388bc313fc2f04cc199822fba30fc61f01f52a7622b83968c2b092c54e450d8a1a1852444c63b044a08844444f538a0e01824efc93b13be20d21b1c36300c13d3648683fe90ef140c4a945c98b9221dc2e94f4b88d602240634f4995b2) (ReplayFast.packedGroup 6 0x10041c288368b1f37446f78de9093712bc1d383ed070610043a4442787aa00840eb83e7022226940d584bf084e126c0ba86651f0614c425784011e36163c3da87e11a621604697449b955636946d1817f14760574219824b1a45109e6d08ab502e605743fe8b6b198a1f1478144098dd6109c3d14323870a100419141d7822234b40eb811107aa0084204849b0b6e17643688f168907052c2368089090516de6ce8da71b5616dc6d3830d135a1d7c20087390b491d7e50683fa8937126c3af85d98f2202242ec47918bb2052c2368483884210741ff848309791d7e55a88ff1955126e6d08d9d155605fc24d834d02ba08f450746d19bd6217442b8cc50f6117660ba85d88b6f16dc43a45d982ba092c3d544098042075c08883d5084a052c47b89af06861024004884f00060e142ec8f31094e045c65f879b0eae0e0a2ecc437066510267b289af08120ddc00083db109d10264d784ad0812269a0ebc11107aa17644b6811107aa00842348a030c963bdc19f83410b92075c2108f4307ed0e8e32584690b120e8c1fd45d99b3e14543258d231b4e16de1258f9e8907140c2e4440988ca11641bb83cd8a5212f21d1c877083a1722088c5b707aa008408885d90da20f34257828d0a62100441384830ebe089477a86e308121fbc1488293047e329c22083a30e930e1419083430e910e8e2578383074605040b9816f11ce238c28c475f9baa216422488ff0faa3c0c5b843cd8da20f346ec46d19eea210c1258fb50fde38022ecc5e10da2268c1e6ccb51bfa088c3fe83a70fb6085a088c5b700420f541f384bf137a1d7c29d85b50b2e178c2f08d9d1b4a25ac1d38335086e10e422086cb10be0b8c44a87910bb20f3408848599c020a3455d48439f6a34da3a0cdf112d634ba368c9a31bb116de1ea80210da216dc3a08de10e4234ac6548de1101223fc0b68ab30fd70dbc7bd47418fd6373c2f0c64706ba188a2dbc6d109b617843a08229101216dc0b6817315620dbc408891d0ab51d0611287210b6e32222f0ccb10e2623fc10b8859049618222dbc14b08da02243a044db884a26bc6bd898f06da0dac2db88491086136c2f0485990b22aea3f5cddf074e0cc41a18b69001a17d2368cdab1b3e32843688da7121626b410b824b0b4a348c3f3c40102951b462128d7b131e16dc2cd884287ab27cc1ea8d9b1b8605d47c2466588663da41a187ea87ab00843f389f31f0e1b4425783d50cca1f94413843702ea057411e85d30c36085430146659ba23e646f343d5895e19941ea8cab0fc232221eac4af027603fc21983a107aa1c440018f0d096208f47c846d19bde05d43eb8d3716ea1b446fb4b7588660d0c3508df693e71f9c1f3802113e6270c7c48b751b913e264d18dcc9c07178c7b44b758dc632924f9c7e700422dd44f984af0cca380a5bacb75134714c44138401086e263c36586050c36268a7c1cabf12ce34da7b4c0ff08ea217a701c94b196127ce2068e00904b25ac69147e780421f9c6cd8dc1104a370c0ba815d047a092c6938865029611b44f948259b82366c4128aaf1f0621941258dff8d8e3292412c17312c6050412582251a4e05e46e447e78fce2094696cd9f12db376c0ba88b78ffa32a2458cab31f4a2da2412c7e70042165441288e51162022447b838d12620f441898c1916d622dc55a48b1916225661c6893116d60f447758ab49163374444cc88f1f2520966f38b311ba614543f08d2e8b2b36846d188e50b291f9e01087e71b3e37747738f8e8fcf00843f3882511320e344ac86ad08020f441898ee702960d0c4b68ab11162159439088289163307c4588b7095632a543908aba92db1ab4200814b1f461c8442c8faa92b31ab42008ee7029637543908d289133374c44c8f951be611b411281410ff22db40b68ab7000a256244ccdf1074e1a6c2cc8331086e2db455b8343183621e40bc87a31e0121667758b70904b11a43978541156e05cc40bc7fd19591f9e6d185411f2e21d41258ca1042e3b9c485454188d202842a088bc8e8310041ff88770e811f6e0ab84c88da324c47c4448d869224b2223c7db04df1004356417988da02247804021804205e4137848d1b62111c6de449f8dc6328a223cdbb088e36646d98d2d155a06045b1800d1b6a36cc6db853114761f9a246c1791b7609bc6d98d99004236f424f8daf091a36e42eb8a230c0e36d2246c48d1b75127e3258db9093e2694556449f9b6606044048ca284df05e46dd802104de36c46de8fb5088f0d1c6d7426f82f236640108dbb088e36bc2468db9105a3494044826e891b26bc1a183330dbe10dc6928089134d111e0bc802106ba08146dc8ca30f1a12343d8426f9e062d8a0bcc02102f236a4137896d1bd909be701826f1bc612bc2238abd1022124620083ec888f05cc368426f8a76111c6ff82250ff22af440884011966168c3d881ff84de026424881fe888f10944088cb311fe2af20bcc021093e111c0bc47d986863e6a223c447102e21643ec8899104a00245584ec78446329a558c7e91f65226625781751e2237423eccdd90fb237ba42cc173156222647d94817934a216440b8ab490b305cc7b48ab112c63e6c413834310b12ac63fe8caa888f3b1c7db8827088e3ee41468ab09f7305cc1a38fb29f6f37642238f69157e204420083ea9d8f191c7638fb5895e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf441ab83d487a3008401680bf02fa303c1abc49f06ae19e41e88cb286af12fc6d4417d817e00b4010817d065f0f54607417d85961c1c0f3827d02fa075e6bf826305ba0cbc017417d81123c5c1ab41259dee3d7405281251e9502fe010817d017e0f520becc0f017f02fc0168021059605b40be84eb1b52375c6f18dfb12d61ff40eb44eb897e1ff41e8cca91eaa32d20bec0210e0e08f4165819703ce02fc01680af07ce0d5c131802f1e0605f440286c71b5105f61f3823d02da0f443fe817d10510d5e0448f0312ba048634e812106ad0f461f38d9d1b4a0e9c3c5887513ad02fe0168021015e1fdc1ae8d0708f6207c21b800d0a0e10c41db812507a214bc78d8893010a0c7c20085d5021e02fc11e85c307d6378a012c9a9102a1eb4012803300ee01ec1928897064d12fe6ce8f8d1b3d127e16581e7134a1eb417882f904120a6c0dd448d97ee21cc60b443185961c1c1d689e90d3a08e21eac67917bd0f463f887f7103e0f5c4c443978bc6172a114c3d50d850816224882683af08347818b7282fb329c65a899d195d048e2258826810b0814325402d8042075c0be8085005a36fc0918d2712d6371a091c25d0e0e304a016cd9b005a304c5b287c911760b2c0f3812302da26a40368a37028206c411288851b9102160be81d700420214114813b072e1f24165870703ce097440a80030e8200941c683d11f322afa1cbc431072e3072218cc1b0e323b9c60f4397874e256c60c42538e0e09744128da4810b075c246802103ae05f409d83e7097e02141294211880235ea042c02d0f9222ec16580030e0e079c09182111352095c40a806d0b1e250c012808511d2010c1cb8885008206ec21882b509d508a67c381d683c7078c418417d82fa08a2246cdd912ee14c20bec1d707ce00840be8dcb1386373460981e70596371c074c16d01d105f60eb80210a7a094c165816d03ce05f425780e90ffa32ba074c64d051e03a2241c19906aa0da424089b10ab10b9636c882684a7306c3748bde8453075c7c38d9a83af075c0108d9f182e0b2c0b688b683af075c0108d9b093e1d2a0ebc02103ae08a42ca82530906123449882e4890725642db425384a60b94472853e84a728046e888991ba508a60eb80210452094c172874b044a3b9c38942e58cf2214a129cda31b4a15041c68d9d074e0e0c34d87ed0d5908a60108a01045214fc2db838d04a60e343ab8383059f23f4356425383ce0b2c1aa816d0ffa0f4453e422994023e5a0ebc1d7045237046ed8ddd1262223c4588dce8453075c1148dcb1bda094c6eb89311be9094e6e580211bea0284610858f0e0e1a744fd422983ae08a46e18d9b1b9a00846e3861d04a63e12114c1d70042150c11484830bb2022417282cf1262093c69445d98b6e223c4988f928b6f306c165816d102d120e6e88de7091a2562114c02103ae150c11485b7014202242418fac8b6f008428a85b71836223c58b8003000a298a2dbc1e70b1e1c1c1cf82dd04c508a66f380a1071a0c4c1a18c1916d61e340f382288b1f08e40f382cb041e24f400145439b42368c6d585431b3a0d2436f8f9d16c1150e05085151a4627ec21b887f1b49123633c885c85cb379c6e9848d1be108a60b38eeb13521eb20ebc02103ae08a46f18dc11b9e37946ee838d07a216dc559422983ae08a401082e51b9636fc6e68dc7074e196c0ec816702da3e12172c1d7045200841728dd71842079c6fd8355074e166455e42e585ca14fc2a1838d07a2150c2db8ab90b1e3be454a45b783320d5416581d90eae196c60e458f81121ab42008ab911f2247a2a1cdf1074e196c2cc81d906aa2ada29fcec70e950b966fb8dd9071a0f4455f89691845075e01082e51bc637046f28ddd071a377c1898343182e0cfc0eb870685cb008411482e50a7b3084165853d19650e8e0cc891085cb08a41d182e51a4e093c6ff449f844632921d1c02104520b941d18c1d059614f465743a3893e3eb44fd84370c8634dc1d18cb4893f08f43838483014227ec21b8c2310fe2fda241c24f1a5d0e8e4b9868c845308a46cd41d7886e075a114cdab1b3e36a47d08da90042368c05089fb086e303c3838da503af08f432141ab80c20d847b34021804204446de81a50356075c1d182291b790e8e6d984af16c600346da8db707da1004193832906860e1410f41d79b7a075c114cdb9095e127a0ebc9a31b7906ae0d281111b7a36640108db103ae36cc2c78db9035636bc6da8607194608a440485a10a8614fc198837d0acd06ae0888021034a36646d881d70b1e120c6928db91b6611a41d1868310c6013c55681ab1dee08a40c080cb01b61c522c7c1111b3200840d281d70c9626bc6d78343125a36da0ebcdbd09b626846dc8daf194608a46da86071b6e0e9c2d28b63011f1004198800d011d06960888021034a075c6d685b71b5e163c3bb45b7933236b20ebcdb11b5a16dc0eb8dae8b6f36b44728db4834b04440d28dad1b6a1ab42c7c40f194506960888db31b5a00846d88db50a8236bc0d28db91f161ab20d2c5e31b6e05e41d38599155a1a6c198843706863c04369855b121206944c1442788d224aa1eac23d042d075e4988db48223075c08883d50042109c2c785b702ea1ff46578cb5195a05742c08827047a1c5c2a345b787ce36746d589bd1b4a0e9c2988383125a) (ReplayFast.packedGroup 6 0xba405980750c9639340668a69071629c2066c0cd111e2c7429c8c12819b2c9429c8c1a80eb03346428c8700ea303412787b117e903360668c8318f6181c6408581147215a41c6870918ad033603a80cd0606093c168838b0402175c30385c10b3e187420084be840331541008a7487170284001800b000e2902168c88f05a10c0e6048c070d86187411e85c085a3093c10b821d05a217043c0861d02da26e462942d198aa307c1c88b28819b301463c8c77049e18742e040b38db202cc066864b05a229e462c8c7d01423bac59642d185a229dc3258c5718f602847758b2a85a3192c1688bfd14c230140508eeb16290b4612782170042022c4fd843710fe3302066c0cd186e22e464240cd81660e2c18182d1019a05ac1cf826300421e24017430394ca22e453a40b38db202cc0098d7f0606192c61381810ffa2f92181c303071730d445c8c8286070c0c61b870519090c0e06682d197f222e460440cd83b20c0c1d08341086e1d9443f8c7e81671b641a880b30d423012059c35101661a8463d40b386a2093c09480210626022c1c3838b13f610dc05580ad0166171406684fd05a218ec3534303849e196c10b875318610ba6052809105d201d46398c03049e0c0c627864b18e21ec45f5430398ea31b448785ee80eb39347ae846b0d2601d40d2c5b90a3e0eda052c3031406029404881a51872192c4d28b1b039e13343b586a8860702940488c470d4630444618b1b01160a3c16389db099a3bac7a341a5812230fc6088b1b01163bac620888f14cd029604882e9014a11a40d28c39184a1a0c3258656834b02941868a0101160692052c30305d20f5c044846b1872309405289a70caf299c3828c4486070f5c044846b18820a0646d86ac8123024432b8523073a1a2c50182810e9e3d741818f4a85030e740c7816705b61dbc13182810d65195e04886570d472c6c5fd86a318211a76007847a8caf02442918a671636002c0e782c702a6067410e877f01fa2f8c065809687a304e41e8419184fa06422f0c4251e5d0fde10189a884a7094c43a42bb8cae178212dc4e5057501f6002807c83c3022c12d4125824a357470a80211eb6280c74d824f042e088c66d412585d20084045812503570b344fd8457035504967ad8a03024a34e47098e11049e1ec465b41259eb6280c04581251aae356c6ac82251dea0a3c0a18141037a05b40dd81e113f623bc35941259eb6280c04581250672115c0d584b307ee3bac4168b9887ef004408283f701f10ce604589fa824b3d6c5018e97049e0ce410b407588d60d0419f807502490ba636c809105d211a463a8437180617be639887f18dd0ba61a08693121a008404583fe81230ba42f789a1012117be3fb82e88b7f326c40f44838fe23c5441e82ff0bdd0ba636c82e88673088c66b42e985d20084045833907af2fec6128c47049e085c1118be285d30ba41b0c9a10d750ba6010874f01162804001851513f610dc23184830d3a224c2ea82e9186e30d42df8c3085d3022c50085150ede000c3a789fb08c6120c34e836111260cf436983d708360f642f6855905d205b41f886ee8147022c001869d08c6028a377c141027e08740de85b103fa016400842e98116000c1fe88f300220ba4081805105aa07940dd469d80c21a7400846df9b0a190c6c34339884e0ce212dca3d0966286203ac46b014a3bdc12d8f4b0a1e01d236cc46b0d263d740448f4c8da717bc3cf819702d10b3604584b3059901d603a84b312051b463fb881f084a118c78d83b68d771fdc048c81f08c6075420d83b707ae02443f8469d8116147408284b311e500ae41584750866144401584a31dc90dce1d6882083f7285c0fd8372818711b40a580c308021f1a346ceeb150916562ca8b3c8ccb293c7818ae68c9b2c047758bbe8bb32c247758bca89bf1bbc26f43eb88921e5424683ea8b9b010c03545b7881e1bf22caceeb15111626002807701b9150e2a08d0719d91506676827919bd077635d81dc891b0d0c24644c5849a1312264c3a7099114fe0b688d08357118c0d5437582da0dd2271c68109c6042a013c119004d00e600284150072232a29ec16d13d513ae006847a89b70dbc00485f4897f29cc4118c52891b10043754131886e04c41fd433988d216244e383fb0a5e243419c4431886e27ea1fbc28f1de9034e1e280d287ab1ff467d403b800a1204397803b0a0e01fe03f83b687a305540b98f4886af0d340bf8834865f186c2a3831d8baa1732129c13b10e107e60438f1683e70d0c10f41d799721b8c710403980ee00e2084c351106902fe232875907ed02be1a6892c805b0e141a18550804b02247814021804200b405f80af065e1f24165870703ce097401240d98fb220d2057c04f004200b405f80d903ae02bc2468c14815f0b2c0b681f3015e04240a082251a6637844b58df882131c6c6ea40af83ce1f2440a823b015e35ec04680031e060c7408486d283e7367c1298d9c81b302bc32b87f708f6207c217800d08ba10c40ea404f83ae00b401080af017e268426d804f03f20d5c07180d903e61d5c5fb8a6317be1bc4065871e86af0b2c383816d047a1ff43f78cb083f3369c6508227042e07e460741d7804202fc12e870703ae0e5c45c8c1e83af008405f825d0e0e303a0bec2cb0e0e079c13e81d6817f05f405f802d0042)) (q (ReplayFast.packedGroup 6 0x86c147815f03b20b8402740db86d2092c03a815d02da013c4cd81ab017d02ce0568045016635246c381750ffa3272059c045015a02cc125835e8167092c0aa80b302ba086c10b828f02be076431b82e1044636a2059c0130042022c77585d90fc22e1a056c04500ea02b419d8e8d01661a7473180a109a22e62059ce870166398c0078f5b1b7502ce050888f0eb502b605980ad010a0562059c07503ce1c1c100839f04c60b5430880b3037502b60228075036a3a1c70980ad03c22b8c060c8bf19b102b67438e8d1cc602845cc888f1dd62b8a022c045010a02b4060815504ca0494291874f01b6093410b821d058a09cc5ab8b4f165e21bc5ad42738732165c0d58d27126a01d41f38725062e0c4c139834309863d9a092c0c1015a01141268217024a00840d587fe824b093410b8021011606ac775865f12c61902060c0ad00ea011404280c10676353419c8d548183011403a80850a76030411e8707024908060f38707073e00bc13140ad808a021410080ad049e01d477d815d051e05b440781d903760a7401082e180ea022c7ad89fb002210dc44d886c853b12041b483ad1149080603a804504020cec042824f042e0874162824f053a2cd43d88b96858b002c399429d83560b846d68b6300162652100c24f0183011410d8085008a03040acc53b02490306147807503ce1c1c1cf81bb04c600bc30880b3808602967ad8020808b01d40da8045014a03041268075016607840078f5b042e087435489b9019a073c0b68a3105de3ba40ac40b3849a057c0ec815d02da086c10b828f043a06ec0a881bd039a0004003857513f61a9421b80b30b8617142ea85ad08c617dc2b640c1814a01141268075036a03040f0864b02ba18dc3d882170c26351a060c045014a0302094c1d9119d0306126821b051e05740af81d9037606f406081291b06362405084310dbd04a64908d4311a63512060ceed1ac5029602280a5015b093433d8efb042e000414e812913f610dc05680c0814b029416240ad8b8a190c05686270cb902960228efb051e01d440781d90376093418681b5014a0804010808b1eb60b344fd8011153a1732052c15d02da029403a42c5808a093403a81b5058a0d7e03a81b503c2192c100c21702ba18dc30987b104010b16126807502ba05b433f880f03b2029605280bf0042022c1668362814b3bac002807701160d7c06e404580ea06d405280751aae357430e8d531aaa160427481d90aee0e84036806b0c320f940228d39191a0b146ac864b1a9a0ce605084d116990b163038227115d01166ab85810c3a0b146a680a100062d341c6804511050b160f08a99117e32320dac33b02f90296052824f00ea0b1419d824f05c2028415484d113f606d421b8ae50c862b7a170ce8b1d1e190c21b83391b690b1603a821702fa0b84162838d06260d0c01082cd1ecd0b1634f8e0c836b2e444478b92814b093c03a80a5058a07840078f5b0676085c10e86a9137203340da81cf14620d7e1778814858b093c11981f10676099472d82c51cbe39742c088328677079c16587071c9a0e7c13182d505ba276c4ae40a5849e01d40be82e10b2e192c05286c719950b86140821683c301d41af8f171046108420e83f30675021603a874f06e6078404280750e9e120a140c28104460b82241c3730906207a162ce5f0c3a39920f8c88b0a1a0d02060c24b1df6170c0ae82170c7602b40af82c503e203022cfc3f7111913f60de898a88c736543d88c9e8357022c0d5807486c70d8c4fd445782da28ea1b1c46308ae01d41b18f66807f018c01f44bf85de18b206fc28901bd11ae0a884b90bd208d21ebc00b039e1f4a0d2c1a506810e464dd8556871719e45f2436184961b1a181c3591e59069634981a485d30a3c4ed42e1844e3842140ccb7044a335a0eec127060e0bb417040a3851e086a03ac1dd014601d40aa82e908d2145458a8bf70116073c775830313423dac14082c686070ba423481dd0a2a2fdc04583fb080230143568bfc85d3077405180750db2302c58a800b039e0b46126883e85031aa4463888c83bb01d405181dd140619ea0eec07503ba028a138c00b039e20fa0eec24b0cf6000400589fb164e2cb44808b2a819b05444fc815281830a7413881dc81470334051807505a203046138c35186230dc1268c2f0142190c21b828085a31b4432540c180ea145406081750ffa1f845ee4111849a2402060c0750a2a04446038c0d1806302c30e824d0b8a258c060411180ea05541258963042e0444111808b14be3bac58942019ca62b3c4b88e42818310dc3978a608147028c060851500ea300c604871d17f104ce61786a1184d0306066807502aa03040518200818311ac044845f0d263d7439783b70a1e04cc060879f04fe098417889170d6508066058c09049a1ec45ee40a38146033603a81550222022c50040a380ea092c051807502aa04440458eeb017f1ffc10b40a380ea028c12580bf02ba1e1c616897114c9028e03a824b06c201d405f874f00ea02740aa81110116028c4fd8893086e17542e140bf990629dc50d8c348167363c3218d8a814b38143258e10812305ac0b3823d02da1e0203ac0a5012201d4500808b0042280404584690d260cfc72680b30c963d941bc40b388d21a4c19f88bd08d2104c1db890d13ee02fa03ac0a50122) (ReplayFast.packedGroup 6 0x8404a82cb0e0e0dcc2c989e91e2a24cc11c81c70bc6046418f40958fee207c283835d008a2fa420d85bf076e088c1908f0b085e16a42f185a703e23cd44068c630ff6157c405406f808a025472c8279004230f40ca8099006a04cc43e81ab1aa22e3c66780cb008a39dc3ce8e7b0bc624ac2238893121210dc0de845d068602a4082801d021a03d403780b8835711d47724133808a09e466782230432085c147823d01020dec339811909fe028625b84dd01e50266022803501320f4405081ab07aa01144b1824b117e20a409941ab8132028402280210356078463089630056092c6bc41e1808a02640508035035601144b1823d049622fc41484a5192506ae4b1824d1dbe3b6c4478eaa8143011401a83d10ffa2a1a04cc045013239d4022803503562b6204cc0a1046600d40228021012a078417380450596079c45d883b06e61eb459d813300c208240ef839501cd02560108035012a0262119c035008a08cc56c81ab1ce908ce01a8045036a29b40f0cc61117e2fa20dac199036906ae45f8cce83330b2c0f382590f5a0be4104820f037608e408c829a814300d40504195808a00d40508ad882b325740b341339e062cea04ac045014202540088a34820304644ae40b5852e06ea04ac045146a025433c804517d233fc16581e702da0e7c48a810919f6064c02883af00861842050c04514da20ec5434099808a396405a8e18812b19e467e407f808a09e202ac41102b1013e0fc80208077100404c4035934a011401d8279055201fc01d804f00aa00d2049c6d51991015602282791dd6015436a8b3d1e6e2d1a02ac05502aa1b543f08b13168e2cbc413802b086e00ba03fc045007609e41548045007609e4775803500fe01145be804504f2004c5dd8b3b0c9a0da424082230ffa0e8410b816d02ae14ac2bd407f808a00ec13c8eeb006a01145be88c91675013e01d8021008a09e4154403b807600d402780070a4601fc00180871ac6092c1388ba080ff001c03f867b012501fe00380450e020b1c0b6807f012a209c21b8271067e092c1a18d65106a359a04ac67b1ad901fe33d8d60809f00ec01a80a1009e01fc04a8ba11e6e2eaa03fc3670e020014775810100fe386a080ceeb000a1c041b3807f19c20d846b1407f8e5e0da4240846f0df61e8c03f409586ce0114752872f06d211d46268095173d013e01a804f16f22ea4126821704462cda027c03b0142011401a8701009e055470c8cdf01021b1a027c04f1c363abc7d48ce0809f1cbc1b48f37086e3ae40278d6c814300ec01a80a1033201143808eeb032a389469d85311f36092c0ae84010d620d0c10b816d026608743ef81010b5d06665bc81750ffa2cda0cac1750fc21ff464740a1808a38640ba87fd19bd024e4158b4e8077024c0108b651b8601146e081cf1b9a371478e816d01b2371a01ac03b006a011413c8eeb014221ac2078b348143011413c8eeb171d024e2918020807700d401d83670126396c397836908ea30e45c580958f463baa049ce5d1cca011472c8e5f0b02209c7cd843706861514209403b806a36b473180451cb200ec70280070006021c6a6844b104e399201dce63008a396401d8e5b0e5e10dc78483ee8077332c11180451cb2399410b8e5d1cbe209c7cd85810b76153a01ac195006a00ec022827901263bac72680548127066402282791dd619e459e804504f222e433c8eeb16862d0459f838d0d5a08a43628a38807700ec726804504f23bac02acb3309162e2201dc04504f23bac33c8b4516822d1c7be896f1f3500d60ca8e4d004200ec01a819906ce393402a8e1b1c3e38941198e1d19721b0c2c08229095e14c43aa80950126209c387873d086e137432840558332015403ecce10446313c4cf82ca80ab01540f04035810e00d202ac1ab0e0212bc413843706820e841c183850826040403e82510f920154050425197ca31446298223045106ae67582231d6e08a4758403b832a00ec726802103562de40f0c679166d06ae7268eeb035621c4711844b049e387c3218e2483571c040da838a83331cbc3e685c70745065602281951c9a09e47758b7d032a011413c8eeb0cf22cea0cace4d008a386402280b482b3089c3e140358866273412e8035096100fe0228e38807700fc01d413d80a203560f28258807f1cbc1b48481007e1f3205ac67919bd0206216878f1aa100ee022872f06d2120424b87cd03320d5405a803b0101008e08c882b0a2219cc06a802304c20b6c03341258042117c772402f8a2219cc13f802f04c1036e70a8e890d822b92056c8bf1995029611e8672808b1454022407591562e4a022c075008a11a419f8a03117a22ec42f84a1014a036c056813d08d5036e0528075008a11a419f88bd10be12845018f5b084e192c2dc80b316ca26545b640a5808a280c05240ad8b9212fc2f940a184ae06540b4405d96fe05fc524403f83320d5402e803e810b05fc0ad404f84a2238449f85c2808b0114056804f010a05546c68075024a02846b5869d001e036c7ad8b72814302842688b5c824b078400389951ad5036e29c800b039e053c2cf81528167001c5024085810a092c1388b73168a06ac3d88bd8810b092c138808502ba2f2c0bf8a5a810b001c33d404f815a01140598085009e35246c68d6b1a6a06ac6c985651939013e06d824b010a))) (q (q (ReplayFast.packedGroup 6 0x3b9206bc0d708c2144212cc31d0b4107a60f4896b04a33be471e420d9e0608020f4c1e91c460c2470c41e9804208340f48250841b083469f425183560c241d38335186a10dc781802e83d306ac0f4820d861235220f4c32b1e0607841848c3483c3079c013875d0232019c50e881c838f0d240cb41a58696065e19988df0629065669d878b1c4505a627183fc828b3bac5c34133874e1662092c23d1dfd04161ef89c5077103ae1b5849281d3114441c40df88da0ffa06dc41d1e06009c1f88ee4804f021c271811912f6042c19085290f42009a068c5eb1211033e12e83968183104437340ad80120dbc0a284db0aaa179c4fa40998be6121c28f86e080fb256c198834d158501c648d83b880cb01c401080bd006a0b9c056809900ca22ec1b9806110762cf40f382cb072a04143d682091e89019605e803505ce01f4032803f17d6300c59182230196003445380a918ea018425788b50a021c8c2c381e8813302f401a80ad0132060445f8bef16263c0c7bc8343106a2fb2056c2e7006a02b445d837300c219e4521866f117210a454740ad8cf2297a054c00d072a03aa032c06504ba12c203ec0df051209743b089cc80e302a40388251015901c605480bd007e01f445c8679006a1cac3a58401043a08840388d0b17d61c1c2d785c70bca16e2038c071111e065203ec0a9007e01f40c0867919ca338c41a87d919d502a601f8035038e00d401f80c1006a02a433c88b90e961cac547821d08022a342d88a8b0c0a0e3451c40c182662b6a05ec0c1017a033c01f8d070fee3c0c21b882717b503060398fb100e6093406780bd006a341c3fb847b1e0610dc52e8643109902f605e8073019e00d4060817301a21ff468640d19e0e1ff4125820d000600345a240c1961205d43fe8a90817b01cc1268963007e01cc12680cf006a02f40108f07160e294c448800d10562a8205ecb0b11922a4a039c073017a0304067847b001a2e6205ec0cf018211ec00687f700e600d405e847b001a2caa060c0d100e6036c0608e8681b719e40398035036a2fca068c073006a2b8c33c8a9080e7033c03987f7086e00fc068882708f600345cd40d18cf2033c039847b001a065c589407381d2034401f803500e6088c3fe82170042060411e824f01b630fc6a98eff104d01ce07480d1007e336c41384430896289c6688827086e14c42578f9b06820d0c1d0854b0a920e0c26583c700e503a633c80cf007e00d401081b517ea2c4c257800d105618845ee40d1807e00d407482230ffa04ac10b8219028605b411e824f048609240fa829f02d223b45728f410dba14c479186610816101406881c3012d03a601f803515022a4c52f88b90e9614c416581b51f362a3c10e840104c1033e074803f065604940d281e10daa348439584030daa05cc257896302b60914125823f0ff2206c4138221042a07bc30185ff09ea115435c86670776033c097801a83c300d436a8a90834b09344b1824d007e1b1c01a8a931f360d0c189838d151504960748125006a2bc40b987fd19d1049607481a51f6203a4126803f006a2bcc5348aed1122190c54d843702490696074803502aa19fc47a40e983c203a40d2803f006a21ac010840f19b2336c5f188271f3610dc22583651dca32320f0c0e91cc6069401f80351cca00844138f9b187210dc22583651dca35320cbc0350596079c100895d02320082074c1a501d200fc45c8679006a1d2c010886b043a10040cb81e116562c9c59482591659065e13982cb03ce05b40cb819304f3245409f81bd075d09ce5fa8f9b06861a845f642618aa616ba12cc61d1efa12bc7cd85fd0aa616ca050c37b023211c40504233886e3b92074c03f0cf233946758ce917ca12bc7be81e701d1078616581e7020208020d2c1a503c208cc128c03f04a21b5466842518b6e3354038c3510d42060426986db0d8215241c382a30b0a0714344843b00e2007a119c1e1034a02b60568e5a83c300d40d2803f038f2b540d6c6d5150106960d68679006a06d40d28beb111e2fb20d2c03f0cf200d40da81a5086e209c01a8a92835b00d40da803f034a10dc4138c58832b06041a886db09a6007c2a483e10a2606b2099c679151102a633c8a82807f01bc022803f0266011403781951c7a00d456380a91c6a05fc0ae824b1a7e00840158c2a832b011401a806f158e02a401f8133032906ae7818b7c832b09344288e34815300fc022806f015204ce3fb881f0a0e3c845be40bd8596079c3838201017a257205cc297132102a6022806f1c1201bc02280351856026616581e70e0e06c411e8209012b204c10d403f807e01bc0228035158e386404a8cbd1c6e3b9c4378e3a807f01140378e19007e38e471f8e3d049a190c21b833f0a9a38da04ace3506a21a8471b403f808a01bc70c8e09004200fc04a8c2b03ce1c1c71b823d1c7e026471e823b122a2df204cc90f0c85025603780451c3200fc7048035158e38d461582cb02da042471b406f80de026404a80a902e601140ad896303b208f43fc881b0ffa08940de81bb05b2178c68040a982e601144b1824d0ffa340a04ac06f008a00d45368095160a026443e806f006a01140108a870446085c12581ab153d02560228035049a085c1118a8680df01bc04c8095008a11ec0068b8e812b026423d800d0fee207c1ae8035008a) (ReplayFast.packedGroup 6 0x5c713804303b2057a02dc1951852079c021c00904c226345bd403980b600fc01c80f50146016c01c8043012600fc02e8827086e02fc075841311aa3e6a05fcee50a22128c19f405d80b600fc01c8043012602fc257805d01d604f465c8c8b12a2253c4a589870496057410b8291052605ea05fce05017e1ab4706413d807e04f40b4824b02ba05b40a288850bc6081c367806b04261aca0b4ce050dd23832075c0eb02d2322c4488cc682d304f44c98e230dd2392a09ecd3b0dd2350a02ec03f010e046422f8f0f018d010e02e803f0126010c051cc2717c2103c3568c2e808700fc0f38707122a08f40738043014503d653f8ac30dd22b2a051c0a30f59010e0f3839f122a0b2c383823b0ede06441d78611008628d469d89931c45039e1658199032604f2049c03f0126389202ec011146a2de201cc05b00ba0034415803901ce30dc532803f184a2f845fc80f5049630d43d88c330576214461640e7801a20ac01f847b01ce072c0b48ac1152e224456841cb801a3e9c06b416981d605a46a48a331c8905a6448824d10a23502075cd391326384a073ce1515a609444288e468073003441588a70072039c054803f01ea30d422e86d704c1039e006847b1e06079c0da87ad01ae3de40ef81cb088a039a01cc00d114e332461b800d08f61c1c0da823d1176035c1a9803880bb2c640758b89007e3ed40b4802b16ee01743eb8b4a82d32ddc02e88f5170d03ae5248b1902d21c1c1658373047a27a411c810d166603ac5a5405b802e32ec713805b032b385c20786ad1c55016e00b8ac51c6606547038b7b001a20ac69e8891049638c43d88e2f00b62144714405b801a17d42f181ab0632085c10e863f145a1bdc02d41ab8cde263c6bd85bc832b30a40f38b7b1e0624544cb89931c621f243e8870700a208f4051c0a303bd05a608c81e0828b1ac41f640f593262fe205cc0b901f503ae06580a681af0c9c335866f1176284a05fccb7081e3812038c4dd096d01060388652802f005c016804101163692020c017017e387c5c18eeb159a0d2c3508e488053010408c802903c102fe0d58017805a005c011c08b0041005e0118017005a30bc03ec92500f7129c37f869a80531d7408c81690a0208e403d83b0804701f41d38017005a008c0148eeb12b61a6c5a58b7716fe10dc228824b017e3c040a24029874e005c186802d12b6166434d802115962b0453f8a9715921144437824b15a203d45674023874e0c3400180eb1dd600844ad869b066210dc1a180230a22052c06f80d70052135c21a862916fd03ae1d3859915960b3c388407d8006079c00b807d01d63bac01082010e0e27b412b829703760af407c84a7124a2e02075c1e7074e0c34008895b0b321a6c0108a971592114448a823b15a101f600181e7065601f477580210eba04643d08239021601ec50e83b080fb005c186802d065600440208020804f114443f40178042009c00b8c27005a022c0138017074e2de47758ac301b634ec0758e05049601f470d80f51c421ec465c40f581160cac07a845906ea0572075c1e7122a08ec10640db81163bac236814b02323cf200bc021005a036c00b8b1881b700b4045832b04aa3c5c06d8195002f022c0068537074e005c20e80b10d360cc421b834307fe172419283930a6502c6006808b002e107405883ff096a3cac1c985828163119407580b0832b2ddc5a58a49049602fc045825d134d036e0458f1703ce3c0c38387d11666292411e80af0f622dfc5c284250e59009e1d38027032a036c613420d815e386a0f0c1e702b1036e6cd8119005a02245bc8eeb0d3610dc2888499018d010608c882b0ee208e41ec8041076212d43404027805a009c010808b04e5009e010802d06560784013808b074e036c3c58f03170d036e6a48c8b1a72093434d87b1086e269c6a3402783c23ce40458f030232009c06d802f096a12cc22d8061020a284419041e18116083478181e084ab3ce404580db0295094670a824b1a9500e63d88e54805b00e471c802d1c921ba46614039805a0954128813b074e30ac14d8d3f12b638d413f8e09049600841d3813b061a21543d88e3b0b32085c5be8ac7043a00e213fc1e706aa09fa14dc30d013a094a128c02d04aa04ec186825104a50a2628f85070a1e031a12ac255005a0e9c2cc8ac71dd62df213fc599158d095601683a70e561a6c1f48331061e0e0a016c02d1c7209fc01687af04a909fe6a28449104e394212ac02d1c3e06ae7818b82805b06ac0168e1912d6094a016c02d035504f612a813c805b0a2413f8251004230ac1d3829b005a24b212ec43704b900b601683828537215471b8e3f0d3610dc14d8e0904961ec471d829d0bc61b2c42f82e30cfa057a14dce370e0e08f414d829d9c6a160410d85f906fe159a14dc1e710aa08ec14b82170376087451282bf0c7d0a261f5827f90ea000448c81d7874e09820d5c1d7035625ac70c41ab92d606aa12ec24b05f907a60f3823b052e278407c41d783d2097470c83a703ae386c03e8eeb16f1075e1d38e25095e0cd421b802101ea075a12ec1e904ba09ce7818b1884c312bc1c187f507d9097612e8d3f00423c5c54b83a7066a10dc0578d411a86352c07a8c8b1a8e197c43d40f58d960f242f182e301ea07f43f9425d9e2e3c0c1d380210656009c19a84370eea)) (q (ReplayFast.packedGroup 6 0x8f4125824d169e0d760618ba88693003c7ad41b3839e0b1c0fb816d06a9016e0d9805a85ef003c05f835d13e907fe11384170f62168c18a82f7069207fa1b2c3310a7a056a1b1c08909a1099e00582668423084411d435f82da277a145cdf50dd2372a066c00f0d5226e4066828b05550d5639889da867b287c23c84c686772ea45a780e917390ce624e877c823b04740334337881e14c45dc43259e8612da18fc4f90a360ca218ec1a311a2192218cc82b16a50bf66538d290186375a177c13b09a90ba615e837685cf12bc37142d985b22ef411b8bb085c32dbc4158b5885b32db44158b56859f096c31885aa857b147c24a84bd1e610a760078536853711b4780404180820f7c1dc42999e0a1662149c15b03b20ba410c427f8bf60fba13cc07f000509d67d78ed684e707240a78203037509b66048d1718e1099e0e9814e84bb19ec5a84259849609c212ac23d1139084e10987ee84a307643d4423b83460dbc2704215858e073c0ce83ae842708f4303860107de17f410a84370c360962108c1a30fd508360a8814f043a06f431a40d18a5e034206bc00d01ad01d61868074840f00447a44201808a10ba0fbc00f118907a6022831e81cf021c07341058a5e0412054c529015102f609c80bc80df04e40374187830e01ca0f1c0111c1100ee09c803a812b02540394029805201ca008c01100e5030e04480c2839709d444441b1825e07da02cc26700b106ae01c8e0e83330a5c1524191884a06aa0c2c04501d7005c0754177807235120b4c70d15f904ce7708edb015e2c12093c3810669038e282812680e701cc00b803b8076038c33c80210f122c4a071c0e3007601cc0bb81330cf205a47ab8bef12d62f720b4cbeb12622fb2099c67917de0c245f940e3871600ec0718f390041038e0bb80730076008443981f90cf22f72067c3430be900ee071802100e6033c099818502d2022c62983a70d360cc40c8843704461ff41fd8019007506165348a7911ae23640aa8a5f044619143fe821702860a4c14881f504da06144988a70826706640d88c4d026631920d8c873036206d61a5859906fa0c4a0d8cc5317fa02bc184869b189e315c21b85e30f4d06665368a6914f2122c52f419197ca04cc5f740cf81c60084067808b134e10dc039869b0cf22fba067c0730042038c0cc80cf18ca2c8463583a7015e00341988c6110560d0c2fa8c01004e31a2067c873032202bc184867917e62fac0678bdc833329b453c8a73074e09840068a40832b178c2d58d7b0ae905a604581a481c7038c0108073117229d40458c7f074e16640b440e380e6008445c80e2832323ec7818b2681c729d46338c7f074e038c2cc8c5481c7064404380e2832706940cb834914dd06464398c0882d33154071cf03165101ce0b380730cf22f9a050c54102763372039c0a100e605a405e80e30bc62214449833d1ec20d0c0c9831504223dfa0b4c8b90cf22fc2039c0a1007e01cc0b480bd03033c3c495416982d222e462a407382aa31640b482bb00e505f60c083510f2d05ee006853682ef19e45f44169808a1fdc40f842f1311059e01c8c30828b00e46614095812a005a02dc001008a0ca42a8841d07c60dda014c011004600a400881e706aa016c0104121874e196a073c11901e500a600880450e0e05f42c780290241016e00181e7073e1c1c022802900b6039a07ac8671ad10046008803f01e901967a78840805b00e471c4011804200b40a2801102ce04ec0ac81e702aa019411d891510762cda0b3c02d006a0514008813b02b2021c165816d03ce0e7c0da820103c609e20acc0391c3d05160168011134a341c0f382cb093e1eb41078209047203b40dd413d80723942016c02d002204ec09e8e171076337209ec0110276005c09e883b19c904f600b813b12d60084043883b191d00b60168011027a0514010883b19e60b2c678816d02b233bc298848d1069056625780871922188467b81e70476245459c4145907633e209ec02d002204f441d82050002075c3dd413d8042021c09e883b12d6347209ec83b193d039e073811902b10456280813681cf05ac3b382dd02b1004601081e701ea059c01a8011036208240dd828f0ce205aa050c15500c9004607a80030142039c45d81e7006a08ec0f48915096e004426c84d7066d039e0f3839f02d6080402dc2630532016a050c0f5006a039c0108297014103d6016809583ce1c1c165823d02da04fc0de8094805b00b4075403780a60ae4273400580ee001401b40eb807238b206fc3910ab1031e3c983c8817f14bc2f3836d1211029e3ff8140814714742938477018d024e04480de808710443d24039802e00e402280431b3901760048536808700e40458043002e01147758b7a8087005c01c80451852005c01c80450086381c7198d9d008a005c5628cbb138226fc5bd805d1a7a092c065898702ba085c1498177014e25cc0af862509ee272c08a405d8116011408c80db1c62093409886428087005c01c80451852005c01c80450086367402280171c2e079c562808b1eb600a40088d3d122a38ac02d828f118638c411d81671c5205b4084405b83ce245443681df023a0e7c0284043802e00e40228d9d002e01140458f0316f500e60108039006a00e400b8e33002e389c65d8195002e32ec713805b1c0e07e469e824b1852) (ReplayFast.packedGroup 6 0x14ac73440278612009c4e889cf1996088c3fe82170432050c0fa824304920a7c28b85db1cca076c0904027874e3be42cc807d019e35446ae8a990f12009a03ec0ff00fa39dc56c89250e0226da03ec0891dd601f456e40ff971e01d4044807a819f3be45a64027804e3492062c0850279028e08c80a30216045425b40b989fe018423f81051e3d024e0a5846d01260fe479e811912a502160e18085167e02e40628085008a2cdc59d8923168d031605c8035010a1a740078b3d1486214433d889f047a2cbc0628b448173021459f80cf010a2ce4042836703660da4003889f063a2d12042c0b9010a06cc087800b033a068417682f1039e0b1407f82d104b20404128828b10560ebc605410184f20402087c0b9010a06cc0878111081e1ba42988bd4822301145de8bc5071a1a845df83170686100435e833f02222f0a087c0b9010a06cc01a869d008a2d9458e8bab173e12bc5d2810f000204c45d4824d1122190c5a7843708be04d2098c045173e1964495410f808a2e7c0d9882b169e092c448883f02ba14fc5d44101808a3aac7018d6081ff0c0c4ff85a91e29033645d8254810b021405c80350261021605c8035019a0cac02280ff010a2eec5e38b6b0dd220ac0078ba0810b043c042897117a502164288085049a07645958b73111e194c3de810117520f641058702821f031411e885081ff0d2452a8a470dd209a441540c581fe11d442f85d3021e0b8c06240cd817200d4022832b019a1314149885117962eec7b98b54819b02e41958045006a06cc149815505322c8c5b58bbb179a2d545e388bb095e092c06586e902ba2e840b6800f019a0c940a784b9110e19dc0e481b7063e1ca402882dd01ed0a66022817f05320a6c3eb8b56853705fc428824b16be03645ac429994662d4a149c34914aa2914374867b04d3003c526425d8016073c16282c7045e223410784e680a73d3c029425586a6035a128c19d0bc60bc412882c503a6276a128c2db0ed9074e2928f70833b002c0d081d304ce054c0ce886083f701dc26f8ef08173070c05c419b8a6e213c2128f2701160e4c1748326826f066c26681cf075e02ca098c1b300160b140aa82c7111a09cc107862f045e073c7a784e6824b0a64092870c818f002c1b18f5b00ee21e40fd86f8817302e4063813117621ba45d640c78172031c09881b317722ec45d986ad08022d9c773808b176e04441fd4131819e02e45ce40c7819e02e45ce8baf066e2eb45b3808b0552293c4478bb0817302e436a80b9019e2e94063813106122ea2098cb6503662c742f18ba5074e25ac19a8b4f086e021c1e486cb10be0aa41bd813713cd031e5b28ba110e61a6c0578b4f163a10dc5268673000e095205cc0cf01722ef45d18bcf074e2db404582a90b32295205cc1b30172031c5df83a70b32256c5288bbb000e19240d188d10525031e0d980c712623ebc5b58a47000e3b9c44f8b72818f0e34045807b1f5e0aa452b40b9819e2e7c5d28b65163a022c5d582a9149a0d5c5d080b906761a6c08c8130817306cc166808b0536065478080c7169e10dc05c824b113501ee1d3807b0705033e128825d019e0f9c0078bcf074e0b6212ec0cf001e06cc5de853701162db2067c0cf04a3003c12e882b16cd033e134800f036609440d080cf130a0ab411d84db03f22dca156c985001e0ab45eb83a716e620ac11b8b5c855b003c0d981a10bea178c1b58737059e08bc19487c106a610dc28486cb047a18ac7b6883e819f003c17e8bbf074e003c0d98ef90662033c5e1425184a20d5415682e117920e9c5b581f906310b86007867b113a08f4170869b074e160421b8f3f0aee055c1974355801e0a4c4c2867b16ba20ac5b94293913e2f0a128c00f052609445b58bc9074e20ac18cc23716a90946007867b113a08f417083a7015e3cfc5238a4104a22912149cbbf17760d5c5284269801e06cc4278425064e0f6c3428268850f002c14941b3850e06ca17bc1cf058e0c0c35488a1118e0bdc44641b386da06cc18c83551686158459b43558366003c33d837486330c6402281b316750c6618c8287858a1334163823502da0abc1aa421183461afc1b78211050e156a18cc31903662d0a1b3cb3712622cf218cc31906ce06cc2068b3686cf0d9c0d98b3886cf0c641b3800703663c4c1bac80100050c6618c836686db06cc59f4319800e06cc33d831886d30da459f436783660d9c59c81b306da0da40d9840d19c50db60d98b41074e003c1308b4686cf06cc1b38b3f03662ce41b4ca431f5e2cda1b3c00f036628a418cc81900050bde02282f70fe10a4e16284cd0ed506ce0d981c387ae257c14941b38632070c0d98bc10daa2e9a0e1c3190366070a1a4cbad006a29420e1c1c3177a21bc5cf43198632003c33d880300050c660d981c3055b003c51482fc8387104429882270dc61ec477984a9048a026c2d282ad0cd2070a17ec31916d109c63cc8534836706cc1b3800b07ce19ec304800283670d9c1a481b3044e002c02282710f6219ec11e824d05f909c600583e704e2000c12581ff10c90d9e1b3834916e10d9e1a48367008a0da40ff8b6486cf0d240078227042e19ec11e824d16e6030c5a443498a7201141b38bb5069201141b38369976221bc5ce436786920d9c0458ba717a20aa47d78a5886cf0d2411381ff0f62)))) (q (q (q (ReplayFast.packedGroup 6 0xef40d8411598ce2ca409d8eea8223320c06d8c6718aa1c2c3a140db98aa04440b38c7901b631fa088cc55010a31147268a75034a022c60f41019822044458d8199022a059c6208c45044a31240888c45020230e458d800d1822022c1384115899a08d41624111820230440458c3902f62c6a080cc110116040425383fd08020412080c0451876310c4928c4081e30114179801081cb002c3d984bb04cd001e0c682a7000e05440c3827b03ce058a06ec02701d5012e02580dc81af056401c8d071c81033e0ba81731615031604280cf057602f406240cf8c8e03140678a930d321fe2067c0cf0c8e341c7818a5c819f23fc06240a38522088410c4079810e3c0c051404782ea011a02cc6c90b161aa2023c17315ed00ee0238d5500763572023cd4d1a9e35540228d510dd2323201dcd4f0076354c0138d39001e016420086b70caa0e141a180471aad01666a780450a62354201dcd071e062d32013c027016200ec09c809500b204e4008804510762ce202cc139012a0044022803b059605b402c842b0281016600887b703ce1f24067839f0e0e016412b87ad03a21cb40dd86f503a618fa02cc2cb03ce1edc03c83f70412077c11c806b011603c408f80e507fa107c02c40cf8f1228da058c027004a02c4745803519aa3a5411180451cf204e43748e5f019e0aec43d8e90819f2b7c45f8e828163009c01280cf006a04e405880d701b30aec10087f70ee6207a06bca6717c622fc61f40b1827200fc05884eb1f6a2e6a058c37302720364088810101ae0334200828101621b0429a8e8882233a0445f8cd282032e4445f8b3481b30dcc09c803f15022b7457280c10162033452540cf804a009c09c803f019e0364080810a821f00ac010410b8a623992082c6ad1881040609c886b007d036602284011356232c39685e305060bfc35940cf8272009401f8035019e036456e810519a5036606c817d035903663748cd0819f04e472e8e5b0cfe036473240b182720a0474286c115c1023e15581ba804b00940478e6d1aae3a5401380cf1cbe04040588e83172a36dc0458f3902f62b7c3828e90816336dc0588b94819f3a540678101840a39e2067ce8b1f5e2e5456f87891b6d023e0128027019e023c73581011cce39cc25781390216084c737410b9ce6209c21b85310802042c7348b8d001a0984193837d03e5042e465872d0bc61f8a080c08f1ce639ac09c81011cde089430387ef0a6a288c010823d0802175449784a70e9a17f2080c1390042022c0bd8b8c811f023c6ae8e8f074e08dc73f89ef13e21a6c21b833106861bb474c8cdb1dea1fbc4048f59058609040fa81c10d69023e24d813900420e9c0478101021639dc73a8e7b015e0cc411286070a6a2b641a183231471042e09c802102163a0479c80af15b904061d381011cea30f40578331171e2b641a184091e2d0406045807c811f04e40108101011e39dc0588b92811f0e9c0858e7b171e08940478534821704e41408219051e04e4010808b074e050c0de81bb03b201ec2b1857a82030e9c26d80d39e32188a067c025004e033c0698e6b071a04043728ccc8203033c73581391cce0404734817d15ae2e343c480208203399c0678e6b020239bc356841719990406735838d02720084045819508020c5a069c0d31aba3a3c4398e7f01b704e435689250802129c497802081a7034c7cc88731aa9034e09c8021074e1664069838d0d5a24941898401094e0d0c49788ad12621af473a40d397262b743c48e76819f04e472e8d4d1cae39944b5869b1cb210dc5c5802101160fec2008eeb15aa02bc72d8f011cc2089429a4025804a027406980cf1cbd034e0128e8b004e0e340278e790dca3352027c26f029500960138025009e39ac4f289e31d1e0e9c257853107061a6c198844101a5013e01285b5009e040409c8021010e126c7818b9a809f027402789d513a639cc72b84af104e14c41c6840706261214388404f82720e9c010804f1cca1ab449283e90d35013e25788270a623e641c18437088210e44e889cf18720e3c1c48673047a1b1c3f78f32804b04e40128e771882008406d8b92804b04e40858025009e399c00980af1cea1a6c0108c3d017e08ca027c139004a013c56c402588da04e404489a70502085c11e8021004a19cc58d410b8216043c7d786ad0fce399a087c0131cb2024c61c410b813a16d4085838d0d5a0c4c200814b1cce27644ee8925068a114c34d410b9cb22b540448eeb1715009e05e8026820b088c20787fd13fa0c52080c09d020101f642d89a6804f04e4014802719b204e401480271ce23a4c11183a7028608640de828f037607647468e9b0af615f42b185fb0705009e09c8029004e01f46668223140e04065c689271e0503fe1848c3c80fb01f466a8223042e093c067cb9511023c0a03ec3091df201f46468d5d044619140908143051e04a203ec13900fa2e3c01080871e0501f6012807d04462cd203ec21902860a3c0de81bb03b204845cd4027827200a40138e6d1cbe335411184f3172a085c73c8c9701123bac0d28ade804f009c4ea89d31cae333411187fd042e08640a181f50486092414f85170d2a01f4733848b052901f610b824313a6275410c8e5702860a7c12481f50a2e176c5038d4f02da02247358e73171a0e3430e8eeb03b60c4c34785790686) (ReplayFast.packedGroup 6 0x35e40578a9f18020014003406180c2363c02d806100e6362a030c05b00c201f43dd8d850152021400b8d9111fe0a3455240a98002009c6ab868b002d01f602d8061065600043dd8c0716b201f40fd8d91154a098445f83a1002e01b407689da80fb07640f38d57010a1efc00b4073874e0004130406180c2016c1d3808b000209846c483090662365c1a180bf00e5018602d83a7065600040578f3f04c207645af8aa903f6303202dc0010172021401d83cf00b634a426a808b00c202d46bb807d04c21ecc1d08bff120a0142030c1e717fd016e05c80850076013600a8045011a013416a829712e9013601a8015008a023402d80cf03160004026851d015207541a081dd01ee041c18f404d819e00540c580f106b20d6c000806101b603dc02681cd039e0c7a026c00102a606ec026842303ca039206dc50f0a160d02067c0f106b20d6c0008f430241016e0c583cf0002079c05a8975075e016c0e78a30816b073405a40bb8002036a05cc177017200ec00080bb006a11ec0778c9f019e1ff2077c001017601bc06dc2e504c102ee05c803b004626044bf8c911ade13c46b982230002085c3fe82610a6208fc122816f074a0ea420584050146146205cc155004e05da04fc0f108ae0052041c1cd0c7101f66488d771aea35bc0608d7080ef34940458d50800b18cc0c680050b1101265438049160501ce2fa89f480d31884731405d80021fa202dc1eb0239012e2288764808f15c42ab404180660a3c0fb82b103ce13ec10d8219047a08740b1863312ea016c16b4033884a011402e80330dda269c79888450112022c26c8027057a03ac039825b0096045c2d58553058d00ce034805d0066109402280470082147429084ff0566009c075825b073613b41634047892a116c02389ae808300cc034807700ba011423f88eb00c2022478b83d3095a0a7408b80410052040203bc0450a4e2854077406980ba00cc21280450d6e00a40be405d810a00840aa806900ee109404483fb08b6119c2568f17010a00cc02282cd00c202e41b5832107ba15544e485ed034e082417c805d15f616c203bc42501120fec233817b095a00cc1d581fd013e15d46c082bf01ce07b2034c04700af0214010404b808e00cc2128045141226bc000884f00963cc465f805703361e6c2f8811300bb166c6c081ec809726bc0198a090002213c1ed8425008a0eac2f08495058216f4034811306ee0ad43ee81ec808f00cc212804501160b3429b84ad07f613fc23f852f092a113a019c4250066022c0ca8045053a03ac02e814b009619b42d882310d220abc023404b884a00cc0458195008a0a74075805d125e052c2ba8d81057e011e0dd81d9004e011c7af807d00ed011e023815a806710947b280331092263c2328191013d00ce2128f65135e0114041843708ca23ac04f85ab0b8e02ec1ed837700961c1c0108425008a02140198dae809701144d78f650106119405d83db06ee0c6c21288eb013e16c4336814b0096040c06d823082070adc15781ec817710940228ee3079a174204fc9af00d226d4771406985f6139403440839eca26bc212814b008a269c7988845000232fc7a18057013e066c3cd85030096020c2de8d810549020e33685b10ba6130412f82db0a4a0bb44ed823080ef2a9405d8d8480e70f6c5108e4d06ed012e03983cb031a1ecc025406b8f92039202bc08b022e0fd2019cf3900421e0c32a400b9b620b1c2668e7700660e540058e6704561a740d78203041e047c180806a801736c407f8e79099a002c2558215026e39d40578ad88017073c03b800a806713340e782c7001e252402b8f45041e00cc0418103042a06ba005cccf15b2002c4c58d51105636c20cec13f1a7506665cb8199004e38420cccdb9033239bc748800b033a3d6c73d419d92d620ac6ac4199806a009c7088b97001609e417b8e608327105c373418788fa3cea071c0f901c603ca0bec0b102cf005c703413d871a39da002c2850506001209ac5b9122607a2098c1a90cc60cfa094c7630c1e0edc28f8f530b710486328852d147d041653480af189d03fe07f81051871047e07f8c39071a040461e86e517c503fe58d80b102ce003407f8c3f1882040461e8c4917c624dc49c82c7039e0b14621811f02da08742c082610a62085c1958035106a151c1df83a9080a102c533898b104e16ec33a411f81fe30ec61f8101187a310c057896b1636299c5fd8701182103fe08f8597020230f407f8129187631242578f110242311a094c167023e0aec05e40ff8d3a040408f85971876048462380ff1885047e08f801e8243007c58d802704a2059a08fc11f020230f42088be2823f040461e8531189104160828101187a103c5f14119801e083208acc5102f62c9206dc0db0002021408087b3054d036e15480db053a011408a8c4b18b629ac1a886a118b9045614e80db0326304a088c451049e25ca06dc0850202063c1638b16803f2ca406d8073188a059c60f801f17e21bc410b88ff049629d40fc8c0881b7007c0068085188a0b1c16284cd031a1daa00fc01f18be01146428c5518ce122c5f8401f98aa036c6338111003e311408a8073031a16744e6826c822b04ec53a834b06661e5421b873f1811007e06d8c6718aa25140428167022a29d41a581730e1a1d1c40d85990626007c21c8441080e)) (q (ReplayFast.packedGroup 6 0x2c01380310106025202cc033155d010601b800b004e00c404a808b0082020c6594041806e0004005802700620254345885d000a022c228804b0d5e21a40198ca4806f218c0058027008a00dc075808b155a01cc020804500b2031c07f405980e6068c163404181162d8c0198040806f001400580270062011400980cb00c201cc075808b1b6a00cc79380590332001404e8c11058e0b140e78a2f1b7a00dc0fb8db70c0e06ec1d380630e6901ce0458b6280c3002c013808b00c22d8c0188185069600144b282c680c3002c0458dac806f022c00080368083022c05982c5099a040c11a403181160114653804100c2022c02280eb1b7e020c02280330116375411380308083010410e808b008a000403080eb1c9a1a2c0a882c502da374c0228a4f175e04245d940418082018604580451b5d010602280eb010600c60458045000a085c1278dd680170104043803100e6022403f806103c6002c72c404180620204002824b1e0e010436380730a850106020885c8113389c0428e66810f001404e808d0062333c042885480e7021c0398005013a0234125808910aa341478387ef10ba340467f80e91a0613240ae898703b205b414788d103750226002808704961b1c039802c810f01cc0f18031010301046674073800a0cac04e8031010a01cc2168e7d0ed202140188e7f0c8639e203bc005013a00047b140738062021466780771cb239dc040853b00e6064c7738198810300c40428e591cea04f421e4031800a0554008803101060204043845100ee340a043c0111c9a0204043800100621a2c0aa80770f9633ea040c011010602040028ec3140e08741628bac810f00c4008815500ee2a1a018c0110062020e000868b079e020c0a7815309de021c176822f055e06ec0b08487013214243164087879e18e2018c08100220014000808701123a74761824f1c9a085c75e8ebf15ea0874018810881130044726808701122cc47554089810e001422886af0f962ba2043c0810022000434580051d4a3b6c75d8e4d08a21abc0b4408180fa01fc753801100021a2c7528081079e3aa404187d304510206008808100fe013475540818022393403e808100fe2ba2040c005013a00447268eef00fa0cac000868b00fe150475283cf01963a9c2c88ea903e23ab430e85810e8901f6008804d800a027402640778002002c03b807d02a605440c4808280fb000434588a3060a08bc19c85ca80ef002c7268005013a002c000807d00ee23c40a84077800a0274195847d00021a2c0c58a2f04c60b7c040845100ee001422880cb14561cec76c861d00e50206000868b026501f6002809d065611f4000868b010228bc03e4081800a0274195847d0002054433b807d8266093c2288727019601de34d8b008017002c5c74073800239fc3458edc80c30214030802d00d702140c24061808204e4011405d8b0205d43dc8547091e177202acf710375010600a8139002202c201dcd07000a027400085e30a120cf42e7401584461e14002c055000a022401d8015108d00ee02a80150076010402e8035000a000423d80870112008465189b70dc609740cc405d80aa0054002808716c501060028041002a04ec00280871b59016e35580e109461baa01dc03b00ab0014020c085008100ee01d8015000a021c000813b1b5a22041d382611b790106043802080770014043801500ae36ba00ac05b000a021c02a801509aa15cc01d8dd5018213c201dc005010e0224008801500b601045b3401580aa00ec002808701120044000868b002a018402e80bb182d01866fe809f1bdd017604480111c9a079c3838a0b016e25d40f082c5055e276a02ac00501120044000805b0d16021c6e98ddd100e32b47c0896100aa37cc0208b6c80b7001404480111c9a00140438089002201ac01d800100b62acc0eb8ab880b70014043808900220004345805b10ae37a460c83090f6e018202dc0af000a021c01d834f00ba016c3db8c1c80d700043458def1c9a37f40578abe80c30014044801100021a2c0438947015e2af202dc005010e37ea01dc03b00fe04ec0028089002200043458e4d00b63aec75e89290d41016e04480111c9a000409d868b166209d4244403b800a0224008808700762d94020c0d501c900ee04480111c9a021c5b281cf058a1334143823503ce0abc0dd4005800a016c0208001010a35343458d63007639346b380af1535016e09d803b0082000404280770d162cc442b403b807600141778d5e80770104000808500761a2c0028045006a01fc6b1805b1ad604d429786171ace04a46b2870703ce0b2c114827d0122087409885af01e9016e002807f191e01040228d611ada12bc3718bfd169e01ac07a40418082016c03f82ee80b7001412980411abe011401a80111536323c47f803a8083001404a804100b635345fe8b4f191e088c00287fd11fe085c0ab8a9b1ace0e9c1b2405b8276025403b882903fe18240208223166223fc10b814310ae06f401087fd0432022c0b6828f153e30045a980810d9e0ed430581ba8083094c002c0051e520014046805b00c201cc0138017000a34945fb804103ce276c5a4407380b6009c00b80010d1601da030c0850042001604580611096001403b808510ea088c47f8217153e232404080ad10ad001602d808b00c20004008868b1afa) (ReplayFast.packedGroup 6 0x10dc253802e80c72e540e78e8b071a3ebc0318adf0c923a0a000c001051101ee00080e280ef00040e3407580020452039c0010d1901b6000807a80d3000426840678002187a032c0010329018e000831080c300040cb405f8002069202dc0010bb10166000866480a700042ca404d80023c5a025c0011e01011e00084a48087000424c404180021d4201dc001055100be00083fe805300040794025800203ea011c00101f100760c58046803301147b7401580023baa009c029005d000e0008002801700047814005800a06ac00084d1166a01d43724005800202c470284d11715000600583e7000a027404680190276007400a80230026000401a80ff01622e2c70282c7058a073c446806504e5008e00e80190076008c7bb804b05ee007400a8199001600942088531003a00545cd4025803a005459a40238046007400c8015009a007400a8023004a006400980011d1a3a4c020821d04320a3c1398043006a2232021c01d002a00ec0cc80231d1a046474d403b8046007400a803b0096014c5718e9b1d1a3364011801d004a00540028e93008208744c58219037a010a029c04b003a009400c80151ef20d0c0298e8f1d2a20d40b682c71735014e00c8f7906860004453801d004a0054005805304c214c407f837d0802033410f8b9280a7000400c88a7003a005407f80cd1729013605e8e128097007400a803d816206aa01dc0350031008e00a801d004a002c00288a90076066200ec019003a001404e8019004600f43b3816b05a6002c1f380111c9a004c09a852f0ad60b74025806713b627a2025c01900160f9c0088e4d000a02740118013009900f602580190026002c1f380111c9a00f4002809d0046013609a852f0251012e00583e7002215ac0b08706807b002c1f38011009a0062012c019009600f40128013001604ec041801d1d5d012e00a80130032002c09d8e5b004a3a1c7bb803d00022e4416281cf058e2234139820f00a636ca01ec01500160f9c0088013004e382a012c019002a004c00583e70b6a009400880bd1c150096012801500263a240128005049e002c2258013007a25cc687403d9c9a004c58540258016048c0024019802a012c009800b07ce001400080251cd2004409c8ec90032067c225824f0c863b1200cc04b0026009400583e7002a0064734403b800a017c0054025807a00ec01280150096002c1f380051ce63b4c0088ecf00820874503403d804a0054025800b07ce39cc00c8ed48077012c005813b1d460096025800b027600ec74f83e7004a0044002899301063a8201dc00b07ce0094008804b000a020c01d8ed10896093c2e2827f007900ee012803b00160f9c00880831c9a012c00280411326087457c821919ee13f4021403b80963b2c00583e70022012c002808313263b32012c015009600940cc803b1cd5009602580151cda002c09d8e5707ce001404e8001004a059c0468e6b00820874117822d04320a3c1398043037a0ebc07f404380161604000893b0ad20e142fc849106510106000815302a206f41af4025802a009201ec8c3000900ee00a804b001603046664015800a00543f0803b006f02140754015806e012c009803b010a0054714403b800a092c01b86c700760214005813b01ad00ee01a8005010a1f8401c803b02fe2b3201bc03700771f5c0024037810a055402580130c6e00dc0ba803519dd00de04281448047002c1f3801981060042009c001006e11ec00c802300160f9c01e80130076018c703821115ad00ee020800b000a08140118019000200dc23d8ccd0046006400981990016001406580428027000401b847b0032008c00583e7000a027402c801300c2068402d8063199a032c01d82650ed2061c738403b800a002c1f38037004601dc01d8437047a25ca031c00b000a08140204061807a000401b847b0032008c0b34059807a000401b847b0032008c0b38001006e11ec00c80230016001404e81a104762b5c4b58ade8083000401b800b000a008c23d80191ce6183420083290dd60104224882f033200f470a8b9b058e096c79240418046006466d40378032008c005813b07ce3c2401b803d1c0a2e2c12889ab021500f600c8023016100de00280190046002c09d8068803300dc0208019000a092c042800b02760f9c0ae8cb9014205cc01a8a8280330014125815f02ba05b40ec800500161124125813b00020ccc11b8efd01560d0c1d0810d01920064036803d14d1010601b800504960214363800b0276056201bc041000a0d8401b4041810a000423d80ea806f0104000847b010a016401b8cba80b3002c3ca8004806f00dc2008811000a000423d824b12c62a1201bc00108f6002c01b805880830d0c00586eb080200dc000847b008201662988cf88097002c43980048083000423d8085002a03aa01bc00b0c1a0012011c00b07ce00043458010803b002c1f3807c801700740428023001500c6588803315e10076020800b004e00c401b8095000a022c000806100b2054410e806300e6012c065834d022204ac4d982170482091c1d9801d1182025c10c87cb0662060c1e184cf0542113421f851880e7393404a4063800202543458005140e37b202cc001012a1a2c002808b031a016455a81111bd9016604a818d02da001404583c100972af4228804b0d5e016455d4061806e))) (q (q (ReplayFast.packedGroup 6 0xbe01e802e806300bc0138005002600040188033009a002c47f8a58806300040098005007a3ea40138013000a2ea447f8015006100f6002801308da00040428021014a1b1a017c02f000a006c0088013000e007611188ff0d8e05040ba8157003a00540268b4e805f006c008802f002a24d40368b58805f006c008802f00be2a92017c01b00220e9c2cc807d1545009e01380010026089400d8011000a1ec40ff8fa911fe1ff411e817502ae00a40178d670992358a017c01506b900a657684c915d5009e0098225000a001c3d88fa911fe1ff411e817502ae009c0268003001a030c52d402780360044002804d003b2a942648aa0803700040088013000a011400d82230d8e2d440a0801502e6185200dc0050026006c7d488ff008a2be40498a6a8037004c1118005008a0054363823d049a030c5db4011800a092c008801280330d84002401380d60012008c6c7000d003e339837b01ce11cc03840098ce61ea421b81b90d2e0fba000c007001e001404281450002002467d8cff1a0a340c0378ced074e00ec1984009800200140428145017a00140078001001202140a280110026006c67b8fb10031006e184849b19d1006666e8cef051a2a12009c011000a343c6908ceb018a0c2467c40118022348418480bd19f1004625780111a2a249405e8cf6802312bc184801100262ce459e8f371485004e00a8a8515160e340b8871080233ec40024009800a02140a28001001202f467940098002346c1a38d1c8003001c0028085000233fc0048ce5002233cc439802117de32645a08125002a2a32008c001005e00040028009010a05140078d090022004c68c401180020024672800719fe158468840098002002c5a0400180020024008849b000200442578009074e0014042814500321a6c22084390a620e0c198830f078a132c4ab89551506286c79940198012000400884af074e14c41c18331061e005459b401180120e9c0028007001e02140a28cfb003234040088cdf0b322a1c00e83430c5205b400d401d925a002200dc005010a05140038141043a10541b880d08023001c0028085028a00240078cfb003234041d381550021006600280850b2e006466f804d150e05cc4a6814080330e9c2cc8a87002a2cea004c005000e02140a28019000a02140a28009001e006c00e8a1b005100760028085028a000479b801d14362a0c3ec86cc803b3ed4000401b800a02146778beb004200ac3908c94801300240038005010a051400cc06f19d90026000800f095e00246778d0b00063e6c1f78437167a104c349800d002a17941bc400980020014042814500120a347da8cf5150a05cc40d896302b606f411e81d900a900260008005010a05140048cdd19ce3cdc54180138f9e0062004c00919ea3b9c67840098002001400380850012380c087801e80133cdc257853107de10dc004892b0ef500262008085028a092c10b8963043a232c3204001800e003c0028085028a343c682800119f20314675840d1a3e177c7018a9312ce327a000c005010a34740078d0f000e3414195800919d613244b581d9193e2fd401087bd0ca60134000881c802302b40694009874e2d1c00a85991525001e008802f0026001c022800f0012006c6778cf519ee01941378cf08037004c008801b152200545a2401b801e001c004801100a6007403e8d128013004c0038009008a003c6708cdd004e339a009c011005e16d40088009008a0014042801b19ba2a0c1d3869b17ca1e2c21b8021002a004c647401b802201140148005001e006c0088061007a005401d8a88807b00ec59e401b8022006a01dc3430c3a09342ae86430afe0cb42bb40078022001c022802980e62ce2003c005010a051400880090076290c01480050e42165c00280850d362cbc21b80211626001c288403b800a02140a282250e42004401d801514be024c4598a908077005453d402f951a00a600a8b4080372a4c00a8b468023001404281450022286c0024011800a02140a28045001e00446778cf512c6092c1268c9102f233da008c005010a05140b9801b0012017c673800f19c20044013cce9003b216c025401b91ea0012008cce5008a017c6794009800a000c004800b010a0514521800502e600cc04280a6801f0014042814502ea056c09f81ef02820a8c783826b0c7a0b2400882eb001e09da008c12f025a006c46e8015120d003e151826b000a02140a281750c7a0bac34381c5106a16042a3848f049a072a003c0430081001600280070022011406e400780d200140038b1703ce000c165814703760a3c3388706800f00141e78007031e0b1c00781cd0ade007402881e502ca0b74033401d803a15c43bc82f4801f0014003818f05960f3c0a6800f073a233438181490a4a09ec02886f3057200a403d802302360c1c4e680df128214a42978041096d003e0f2830a800f00147268007004e01a4001800f16462c74592888f1481009e1e781e7016a16341d74007800a001c00181470595001e00281cf000e06f45918b27164a2904057893b163e0e3404f8b1c800b00f409c802700c60012013c02700d22e3a013c027008a00bc7038069171900be022817d007600bc72f8063801e000a017c3a700761a6c1988437068600bc2538383070a25240348b8a8077018c03e805f00762b7203ec69b124a) (ReplayFast.packedGroup 5 0x6c006802d000a00bc00980030002088c3fe8019042e05d411e8d630012005458e400d800a055401780130006021433f800c8017001401780130006055404280230022165c2da80350cfe1ff43eb8021047a08fc12280471ac6002c64f897912fa35940ce805d014606fc7a8402182ba0012008c0231c06000c00985e3002206046b64011800a092c4c3821702be0a3c10e81d9011d002e002802f0026000c57689671acd000e0058003005e008c00280850002088c3638143043208f40de828f004206ec008802b07de10dc2e986e105c6140c012402b80360fa4093401184320a3c1f680110135002e01780050002001c005804d11fe2942001c005010a00fc0158003000a00d401780010f0e1ff2015c0030046001404280d8801b1ff40004003804600bc0028035010a0084001800d000a00040158085119200c425786e300660aec00c8b5a80672d544b38a52806303145e6402f800a02140178039000600345c1402f800a02140098158804700c4011802f00162caa018c007000a00c40198023005e013402b807900020014026836111fe2a9a018c023000a021401840338046001404280bd006300e47274023805e00c4001800d004500be0178013000a02140ac8031800a3ea4000402f802600140428e2319d202f400d8eb511921ff447f86c7074e1f6c02d4027963a00545344023800a021401c8b82802f004c5778015174d004e0118005010a004c00b801b006a00140428023002600e45664013800a021400980011f521ff401786d5004d00be003816d062e0c4c207834300922c143148206804f001c1c68afe80270054003801314a2001c00280350036000436382230ffa055c3f28bbb09922efa011c013036a009c011402d80ae0012013c06f0035008e0038005010a00b200dc023000a006c000830d0ffa05cc0268058804700dc002401b800e008c75e80070036009c011800502aa02243568ced082e3b0477388c91d75009e0038023000a05540448ec31f5233b2011c013003700140428e1719ba2e7400a88ff15cd004e36a8000802303f42538022800f004c003802f004e007c01980110036314c0278c068037009c00f8033003601b434d838d086e2c7402580150209004e0178030800f00bc0188007004e006c00f8c81006601b41c68c56800f00140098fa9000d00c6013801b003e2c9403a805f002a29c2017c005003600c4017803d008201dc0308bcf178e2f5401d8bd2808300c41c6803d005e004c002801b00023ea40368bd6807b00bc0098031000a006c00a8001007a3ea41c68faf00da2c3a01ec015005e004c018801b000a00047d4805f1619)) (q (ReplayFast.packedGroup 3 0xd40058aef02e61ff4673400b8012006c0118035000600b4002802f0026089477a87ef02820a3c11e824b02e6003454d40098026000c004800b18b20b9c5f2400b800600b401780091dea0a3c005823d10e6008c009800d1ada1064298400d800e003a004c00b047a21cc0008013000637246b4801f0ce610dc004400b805e00143f780010006258c00b4009866a0e9c7594001800a008c005801b001a178c000824b0892193a000c001001a14ec005801b002200240178223000a004c00188ff0d8e05040ab8028802300bc005801b000a004c00e4009802a000c016800b003600bc00986c7047a002458e400d8016) (q (ReplayFast.packedGroup 1 0x337c47f8ae88013001c000801300062e7a000c009000a00bc0098003000208940a08173004d00060048001003d0026004801b0002001401780130006) (ReplayFast.packedGroup 0 0x1c0098005005e000c0008009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30667 : (runProg 6 (evenMask 217) (s30667,get4 s30667 0) p30667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h67 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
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
  have u189 := (R Z3869 u198 198)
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
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u5 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33) u129 129)
  have u69 := (R u5 Z194 5)
  have u6 := (R u37 (R u5 (R u1 Z201 1) 5) 37)
  have u7 := (R u37 (R u5 (R u1 Z207 1) 5) 37)
  have u13 := (R u37 (R u5 (R u1 Z212 1) 5) 37)
  have good : Claims4 f s30667 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5636,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1229 96),Z6564,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z7061 u7 7),Z2136,Z2136⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7487 u13 13) u125 125),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z403,Z5812,Z403,Z403⟩,⟨(R u96 Z1446 96),(R Z6751 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2241,(R (R Z7168 u7 7) u119 119),Z2241,Z2241⟩,⟨Z3515,(R Z7618 u118 118),Z3515,Z3515⟩⟩,⟨⟨(R Z697 u6 6),(R Z6028 u125 125),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1653 96),(R Z6865 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),(R Z7275 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4848⟩,⟨⟨Z1005,Z6259,Z1005,Z1005⟩,⟨(R u37 (R u5 Z1886 5) 37),(R (R Z6954 u6 6) u118 118),(R u37 (R u5 Z1886 5) 37),(R u37 (R u5 Z1886 5) 37)⟩,⟨Z2841,Z7381,Z2841,Z2841⟩,Z5189⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5684,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u25 Z1312 25),(R Z6652 u125 125),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2167,(R (R Z7080 u7 7) u13 13),Z2167,Z2167⟩,⟨Z3224,Z7528,Z3224,Z3224⟩⟩,⟨⟨Z519,Z5843,Z519,Z519⟩,⟨(R u32 Z1522 32),Z6773,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),(R (R Z7188 u13 13) u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3619,Z7739,Z3619,Z3619⟩⟩,⟨⟨Z768,(R (R Z6084 u6 6) u118 118),Z768,Z768⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6894 u6 6) u7 7),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R (R Z7292 u74 74) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4984⟩,⟨⟨Z1030,(R Z6310 u13 13),Z1030,Z1030⟩,⟨Z1977,(R Z6995 u6 6),Z1977,Z1977⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7405 u13 13),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5363⟩⟩,⟨⟨⟨Z284,Z5728,Z284,Z284⟩,⟨(R u25 Z1363 25),(R (R Z6713 u6 6) u7 7),(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨Z2200,(R (R Z7102 u7 7) u118 118),Z2200,Z2200⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7553 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z560 u67 67),Z5867,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1561 96),Z6793,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R Z7210 u74 74) u118 118),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3760,Z7779,Z3760,Z3760⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6148 u7 7),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z6913 u6 6) u74 74) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2647,Z7314,Z2647,Z2647⟩,Z5051⟩,⟨⟨Z1113,Z6367,Z1113,Z1113⟩,⟨(R u48 Z2038 48),(R Z7019 u6 6),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7446 u13 13),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5416⟩⟩,⟨⟨⟨Z335,Z5767,Z335,Z335⟩,⟨(R Z1408 u89 89),(R Z6732 u7 7),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2225,(R Z7152 u7 7),Z2225,Z2225⟩,⟨Z3434,Z7594,Z3434,Z3434⟩⟩,⟨⟨(R Z617 u74 74),Z5968,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),Z6815,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z7251 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3864,(R Z7828 u119 119),Z3864,Z3864⟩⟩,⟨⟨Z967,(R Z6210 u74 74),Z967,Z967⟩,⟨Z1850,(R (R Z6932 u6 6) u13 13),Z1850,Z1850⟩,⟨Z2749,Z7355,Z2749,Z2749⟩,Z5132⟩,⟨⟨(R u85 Z1177 85),Z6428,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),(R (R Z7039 u7 7) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R Z7471 u13 13),Z3078,Z3078⟩,Z5501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5646,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),(R Z6584 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2142,(R Z7065 u7 7),Z2142,Z2142⟩,⟨Z3166,Z7494,Z3166,Z3166⟩⟩,⟨⟨(R u65 Z447 65),Z5816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1456 96),(R Z6758 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R (R Z7173 u13 13) u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3533,(R Z7622 u125 125),Z3533,Z3533⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z6036 u6 6) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1657 96),Z6872,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R (R Z7279 u74 74) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4900⟩,⟨⟨Z1016,Z6272,Z1016,Z1016⟩,⟨(R u37 Z1927 37),(R (R Z6958 u6 6) u125 125),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2864,(R Z7387 u125 125),Z2864,Z2864⟩,Z5254⟩⟩,⟨⟨⟨Z181,Z5696,Z181,Z181⟩,⟨Z1327,Z6668,Z1327,Z1327⟩,⟨Z2179,(R Z7086 u7 7),Z2179,Z2179⟩,⟨Z3234,Z7533,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5853,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1533 32),(R Z6778 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2300 37),(R (R Z7195 u13 13) u74 74),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3660,(R Z7750 u119 119),Z3660,Z3660⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6098 u6 6) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6898 u6 6) u7 7),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2478 112),(R Z7298 u13 13),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4997⟩,⟨⟨Z1037,(R Z6328 u13 13),Z1037,Z1037⟩,⟨(R u37 Z1991 37),(R Z6999 u6 6),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2988,(R Z7409 u13 13),Z2988,Z2988⟩,Z5381⟩⟩,⟨⟨⟨Z288,Z5738,Z288,Z288⟩,⟨(R u25 Z1373 25),(R Z6717 u6 6),(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2204,(R (R Z7106 u7 7) u125 125),Z2204,Z2204⟩,⟨Z3333,(R (R Z7557 u118 118) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z565,Z5871,Z565,Z565⟩,⟨(R u32 Z1577 32),Z6800,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R (R Z7214 u74 74) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3764,(R Z7786 u125 125),Z3764,Z3764⟩⟩,⟨⟨Z923,(R Z6164 u7 7),Z923,Z923⟩,⟨Z1821,(R (R Z6917 u6 6) u13 13),Z1821,Z1821⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7318,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5055⟩,⟨⟨(R u85 Z1122 85),(R Z6384 u118 118),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2045 48),(R (R Z7023 u6 6) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7450 u13 13),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5448⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5784,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1412 u89 89),(R Z6738 u7 7),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2229,(R Z7156 u7 7),Z2229,Z2229⟩,⟨Z3451,Z7599,Z3451,Z3451⟩⟩,⟨⟨Z651,Z5974,Z651,Z651⟩,⟨(R u32 Z1636 32),Z6841,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),(R Z7255 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3877⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6218 u74 74) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1854,(R (R Z6939 u6 6) u13 13),Z1854,Z1854⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7359,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5158⟩,⟨⟨(R u85 Z1188 85),(R Z6436 u119 119),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2084,(R (R Z7046 u7 7) u74 74),Z2084,Z2084⟩,⟨Z3087,(R (R Z7475 u13 13) u119 119),Z3087,Z3087⟩,Z5508⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5661,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1245 96),Z6596,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,(R (R Z7069 u7 7) u13 13),Z2146,Z2146⟩,⟨Z3181,Z7498,Z3181,Z3181⟩⟩,⟨⟨Z472,Z5827,Z472,Z472⟩,⟨(R u25 Z1473 25),(R Z6762 u74 74),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2261 48),(R Z7179 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3566,(R Z7627 u119 119),Z3566,Z3566⟩⟩,⟨⟨(R (R Z746 u7 7) u13 13),(R Z6046 u6 6),(R (R Z746 u7 7) u13 13),(R (R Z746 u7 7) u13 13)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6881,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2437 112),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4920⟩,⟨⟨Z1021,Z6284,Z1021,Z1021⟩,⟨(R Z1950 u6 6),(R Z6965 u6 6),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z7394 u119 119) u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z5287⟩⟩,⟨⟨⟨Z185,Z5702,Z185,Z185⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6684 u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2186 u74 74),(R (R Z7091 u7 7) u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3260 u125 125),Z7537,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z542,Z5858,Z542,Z542⟩,⟨(R u96 Z1547 96),(R Z6784 u13 13),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2318 u13 13),(R (R Z7199 u13 13) u74 74),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3680,(R (R Z7762 u118 118) u125 125),Z3680,Z3680⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6106 u7 7),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R Z6902 u6 6) u13 13) u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),(R (R Z7303 u13 13) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5027⟩,⟨⟨Z1041,(R (R Z6336 u13 13) u119 119),Z1041,Z1041⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7004 u6 6) u118 118),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7416 u13 13),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5396⟩⟩,⟨⟨⟨Z293,Z5743,Z293,Z293⟩,⟨Z1380,(R Z6724 u6 6),Z1380,Z1380⟩,⟨Z2209,(R (R Z7132 u7 7) u118 118),Z2209,Z2209⟩,⟨Z3341,(R (R Z7563 u119 119) u125 125),Z3341,Z3341⟩⟩,⟨⟨Z590,Z5942,Z590,Z590⟩,⟨(R u32 Z1582 32),Z6804,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R Z7221 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3830,(R Z7792 u119 119),Z3830,Z3830⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6179 u74 74),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1834,(R Z6923 u6 6),Z1834,Z1834⟩,⟨Z2673,Z7325,Z2673,Z2673⟩,Z5098⟩,⟨⟨(R u85 Z1129 85),Z6411,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2053 u168 168),(R (R Z7028 u6 6) u118 118),(R Z2053 u168 168),(R Z2053 u168 168)⟩,⟨(R Z3050 u115 115),(R Z7455 u13 13),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5478⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z5794,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u32 Z1424 32),(R (R Z6743 u7 7) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2233,(R Z7160 u7 7),Z2233,Z2233⟩,⟨Z3456,Z7603,Z3456,Z3456⟩⟩,⟨⟨Z660,Z5996,Z660,Z660⟩,⟨(R u96 Z1645 96),Z6846,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R (R Z7260 u74 74) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3885⟩,⟨⟨Z991,(R (R Z6230 u74 74) u125 125),Z991,Z991⟩,⟨Z1864,(R (R Z6943 u6 6) u13 13),Z1864,Z1864⟩,⟨Z2796,(R Z7365 u118 118),Z2796,Z2796⟩,Z5164⟩,⟨⟨(R u32 Z1206 32),(R Z6447 u125 125),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R (R Z7050 u7 7) u74 74),Z2110,Z2110⟩,⟨Z3103,(R (R (R Z7479 u13 13) u118 118) u119 119),Z3103,Z3103⟩,Z5580⟩⟩⟩,⟨⟨⟨⟨Z161,Z5678,Z161,Z161⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),Z6632,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2159,(R (R Z7076 u7 7) u13 13),Z2159,Z2159⟩,⟨(R (R Z3208 u118 118) u125 125),Z7524,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5831,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u85 Z1506 85),Z6766,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2275 112),(R (R Z7184 u74 74) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3614,(R Z7631 u125 125),Z3614,Z3614⟩⟩,⟨⟨Z761,(R Z6064 u6 6),Z761,Z761⟩,⟨Z1749,(R (R Z6887 u6 6) u7 7),Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R (R Z7287 u74 74) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4948⟩,⟨⟨Z1025,(R Z6293 u13 13),Z1025,Z1025⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z6969 u6 6),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2958,(R Z7398 u13 13),Z2958,Z2958⟩,Z5312⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5720,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6700 u119 119) u125 125),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2191,(R Z7097 u7 7),Z2191,Z2191⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7548 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z551,Z5863,Z551,Z551⟩,⟨(R u96 Z1557 96),(R (R Z6789 u13 13) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u101 101),(R Z7205 u74 74),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3724,(R Z7768 u125 125),Z3724,Z3724⟩⟩,⟨⟨Z883,(R Z6119 u7 7),Z883,Z883⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6908 u6 6) u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),Z7307,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5042⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R (R Z6348 u13 13) u125 125),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R Z2028 u119 119),(R (R Z7008 u6 6) u125 125),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3006,(R Z7420 u13 13),Z3006,Z3006⟩,Z5412⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5749,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1403,(R Z6728 u6 6),Z1403,Z1403⟩,⟨Z2218,(R (R Z7136 u7 7) u125 125),Z2218,Z2218⟩,⟨Z3395,Z7590,Z3395,Z3395⟩⟩,⟨⟨(R Z612 u74 74),(R Z5959 u7 7),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1602 96),Z6811,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R Z7225 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3860,(R Z7819 u119 119),Z3860,Z3860⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6196 u74 74),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1845,(R (R Z6928 u6 6) u119 119),Z1845,Z1845⟩,⟨(R (R Z2677 u114 114) u115 115),Z7329,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z5120⟩,⟨⟨Z1148,Z6421,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R Z7034 u6 6),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3073,(R (R Z7460 u13 13) u125 125),Z3073,Z3073⟩,Z5494⟩⟩,⟨⟨⟨Z382,Z5807,Z382,Z382⟩,⟨(R u32 Z1432 32),(R (R Z6747 u7 7) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2237,(R (R Z7164 u7 7) u118 118),Z2237,Z2237⟩,⟨Z3467,(R Z7614 u119 119),Z3467,Z3467⟩⟩,⟨⟨(R Z669 u69 69),Z6008,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1649 96),Z6854,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z7264 u74 74) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4790⟩,⟨⟨Z996,Z6253,Z996,Z996⟩,⟨Z1870,(R Z6949 u6 6),Z1870,Z1870⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7377,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5183⟩,⟨⟨(R u32 Z1216 32),Z6548,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2131 u97 97),(R Z7054 u7 7),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3115,(R (R Z7483 u13 13) u119 119),Z3115,Z3115⟩,Z5618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5643,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1232 96),(R Z6568 u125 125),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,(R Z7062 u7 7),Z2138,Z2138⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7488 u13 13) u125 125),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z404,Z5813,Z404,Z404⟩,⟨(R u96 Z1450 96),(R Z6754 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),(R Z7170 u7 7),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3527,(R Z7619 u119 119),Z3527,Z3527⟩⟩,⟨⟨Z705,(R (R Z6030 u6 6) u7 7),Z705,Z705⟩,⟨(R u96 Z1654 96),Z6866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z7276 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4875⟩,⟨⟨Z1008,Z6260,Z1008,Z1008⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R Z6955 u6 6) u119 119),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2843,(R Z7383 u118 118),Z2843,Z2843⟩,Z5192⟩⟩,⟨⟨⟨Z178,Z5686,Z178,Z178⟩,⟨(R u25 Z1315 25),(R Z6656 u118 118),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2168,(R (R (R Z7081 u7 7) u13 13) u125 125),Z2168,Z2168⟩,⟨Z3225,Z7529,Z3225,Z3225⟩⟩,⟨⟨Z522,Z5845,Z522,Z522⟩,⟨(R u32 Z1530 32),(R Z6774 u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R (R Z7189 u13 13) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3620,(R Z7740 u125 125),Z3620,Z3620⟩⟩,⟨⟨Z773,(R (R Z6088 u6 6) u119 119),Z773,Z773⟩,⟨(R Z1760 u97 97),(R (R Z6895 u6 6) u7 7),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2475 112),(R Z7293 u13 13),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4986⟩,⟨⟨Z1031,(R Z6312 u13 13),Z1031,Z1031⟩,⟨(R u37 Z1978 37),(R (R Z6996 u6 6) u118 118),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7406 u13 13) u118 118),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5369⟩⟩,⟨⟨⟨Z285,Z5730,Z285,Z285⟩,⟨(R u25 Z1364 25),(R (R Z6714 u6 6) u74 74),(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2201,(R (R Z7103 u7 7) u119 119),Z2201,Z2201⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7554,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z562 u67 67),Z5868,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1573 32),Z6796,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R (R Z7211 u74 74) u119 119),Z2348,Z2348⟩,⟨Z3761,Z7780,Z3761,Z3761⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6156 u7 7) u119 119),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,(R (R Z6914 u6 6) u74 74),Z1818,Z1818⟩,⟨Z2648,(R Z7315 u118 118),Z2648,Z2648⟩,Z5052⟩,⟨⟨(R (R Z1116 u6 6) u21 21),Z6374,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨(R u48 Z2039 48),(R Z7020 u6 6),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7447 u13 13),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5417⟩⟩,⟨⟨⟨Z336,Z5779,Z336,Z336⟩,⟨(R Z1409 u89 89),(R (R Z6733 u7 7) u13 13),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2226,(R (R Z7153 u7 7) u118 118),Z2226,Z2226⟩,⟨Z3436,Z7595,Z3436,Z3436⟩⟩,⟨⟨Z645,(R Z5969 u13 13),Z645,Z645⟩,⟨(R u96 Z1607 96),Z6816,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R (R Z7252 u74 74) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3873⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6212 u74 74),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1851,(R (R Z6933 u6 6) u13 13),Z1851,Z1851⟩,⟨Z2750,Z7356,Z2750,Z2750⟩,Z5137⟩,⟨⟨Z1180,(R Z6429 u118 118),Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R (R Z7040 u7 7) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3080,(R Z7472 u13 13),Z3080,Z3080⟩,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1241 96),(R Z6588 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2143,(R Z7066 u7 7),Z2143,Z2143⟩,⟨Z3167,Z7495,Z3167,Z3167⟩⟩,⟨⟨(R u65 Z450 65),Z5823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),(R (R Z6759 u74 74) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z7174 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3536,(R (R Z7623 u118 118) u119 119),Z3536,Z3536⟩⟩,⟨⟨(R Z723 u74 74),(R Z6038 u6 6),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),(R Z6873 u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z7280 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4902⟩,⟨⟨Z1017,(R Z6274 u118 118),Z1017,Z1017⟩,⟨(R u37 Z1929 37),(R Z6961 u6 6),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2865,(R (R Z7388 u118 118) u119 119),Z2865,Z2865⟩,Z5257⟩⟩,⟨⟨⟨Z182,Z5697,Z182,Z182⟩,⟨Z1333,(R Z6672 u125 125),Z1333,Z1333⟩,⟨Z2183,(R Z7088 u7 7),Z2183,Z2183⟩,⟨Z3256,(R Z7534 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5855,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1534 32),(R Z6779 u13 13),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u37 Z2303 37),(R (R Z7196 u13 13) u74 74),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3672,Z7752,Z3672,Z3672⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6100 u6 6) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,(R (R Z6899 u6 6) u7 7),Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R Z7300 u13 13),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4998⟩,⟨⟨Z1038,(R (R Z6330 u13 13) u118 118),Z1038,Z1038⟩,⟨(R Z2002 u7 7),(R (R Z7000 u6 6) u125 125),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7410 u13 13) u125 125),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5386⟩⟩,⟨⟨⟨Z289,Z5739,Z289,Z289⟩,⟨(R u25 Z1374 25),(R Z6718 u6 6),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2205,(R Z7128 u7 7),Z2205,Z2205⟩,⟨Z3335,(R Z7559 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z567,Z5872,Z567,Z567⟩,⟨(R u32 Z1578 32),(R Z6801 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R Z7217 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3826,(R (R Z7787 u118 118) u119 119),Z3826,Z3826⟩⟩,⟨⟨Z926,(R (R Z6168 u7 7) u125 125),Z926,Z926⟩,⟨Z1822,(R Z6918 u6 6),Z1822,Z1822⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7319 u125 125),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5056⟩,⟨⟨(R u85 Z1124 85),Z6392,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2047 48),(R Z7025 u6 6),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7451 u13 13),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5453⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5785,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),(R Z6739 u7 7),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R (R Z7157 u7 7) u125 125),Z2230,Z2230⟩,⟨Z3452,(R Z7600 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z654,Z5978,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6842,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2399,(R (R Z7256 u74 74) u125 125),Z2399,Z2399⟩,Z3878⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6220 u74 74) u119 119),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1856,(R (R Z6940 u6 6) u13 13),Z1856,Z1856⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7360,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5159⟩,⟨⟨Z1191,Z6440,Z1191,Z1191⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7047 u7 7) u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3092,(R Z7476 u13 13),Z3092,Z3092⟩,Z5554⟩⟩⟩,⟨⟨⟨⟨Z141,Z5671,Z141,Z141⟩,⟨(R u96 Z1247 96),(R Z6598 u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2151,(R (R Z7072 u7 7) u13 13),Z2151,Z2151⟩,⟨Z3184,Z7499,Z3184,Z3184⟩⟩,⟨⟨Z475,Z5828,Z475,Z475⟩,⟨(R u25 Z1479 25),(R (R Z6763 u74 74) u125 125),(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u112 Z2269 112),(R Z7181 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3572,(R Z7628 u119 119),Z3572,Z3572⟩⟩,⟨⟨(R Z747 u13 13),(R Z6048 u6 6),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R Z6884 u6 6) u7 7) u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2456 48),(R (R Z7284 u74 74) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4932⟩,⟨⟨Z1022,Z6288,Z1022,Z1022⟩,⟨Z1963,(R (R Z6966 u6 6) u118 118),Z1963,Z1963⟩,⟨(R (R Z2890 u118 118) u119 119),Z7395,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5303⟩⟩,⟨⟨⟨Z186,Z5704,Z186,Z186⟩,⟨(R Z1355 u89 89),(R (R Z6688 u118 118) u125 125),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2187 u74 74),(R Z7092 u7 7),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7538 u125 125),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z545,Z5859,Z545,Z545⟩,⟨(R u96 Z1548 96),(R Z6786 u13 13),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R (R Z7200 u13 13) u74 74),Z2328,Z2328⟩,⟨Z3708,(R Z7763 u119 119),Z3708,Z3708⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6110 u7 7) u13 13),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z6903 u6 6) u74 74),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2483 112),(R Z7304 u13 13),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5028⟩,⟨⟨(R u85 Z1070 85),(R Z6343 u13 13),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2025 u101 101),(R (R Z7005 u6 6) u119 119),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2998 u114 114),(R Z7417 u13 13),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5407⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5744,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1385,(R Z6725 u6 6),Z1385,Z1385⟩,⟨Z2212,(R (R Z7133 u7 7) u119 119),Z2212,Z2212⟩,⟨Z3392,Z7564,Z3392,Z3392⟩⟩,⟨⟨Z591,(R Z5950 u125 125),Z591,Z591⟩,⟨(R u96 Z1599 96),(R Z6805 u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R (R Z7222 u74 74) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3831,(R (R Z7793 u119 119) u125 125),Z3831,Z3831⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6180 u74 74),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1837,(R Z6925 u6 6),Z1837,Z1837⟩,⟨Z2674,Z7326,Z2674,Z2674⟩,Z5100⟩,⟨⟨Z1133,Z6413,Z1133,Z1133⟩,⟨(R u112 Z2058 112),(R (R Z7029 u6 6) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7456 u13 13) u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5480⟩⟩,⟨⟨⟨(R Z378 u7 7),Z5797,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u32 Z1425 32),(R (R Z6744 u7 7) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,(R Z7161 u7 7),Z2234,Z2234⟩,⟨Z3460,(R Z7604 u125 125),Z3460,Z3460⟩⟩,⟨⟨(R Z665 u69 69),Z6002,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1646 96),(R Z6847 u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R Z7261 u74 74) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4750⟩,⟨⟨Z992,(R (R Z6232 u74 74) u125 125),Z992,Z992⟩,⟨Z1865,(R (R Z6944 u6 6) u13 13),Z1865,Z1865⟩,⟨Z2797,(R Z7366 u119 119),Z2797,Z2797⟩,Z5177⟩,⟨⟨(R u32 Z1210 32),(R Z6448 u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,(R (R Z7051 u7 7) u74 74),Z2113,Z2113⟩,⟨Z3104,(R (R Z7480 u13 13) u118 118),Z3104,Z3104⟩,Z5583⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5679,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R Z6636 u118 118),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2162,(R (R (R Z7077 u7 7) u13 13) u118 118),Z2162,Z2162⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5833,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R (R Z1515 u89 89) u125 125),Z6769,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2279 112),(R Z7185 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3615,(R Z7632 u125 125),Z3615,Z3615⟩⟩,⟨⟨Z763,(R Z6074 u6 6),Z763,Z763⟩,⟨Z1751,(R (R Z6888 u6 6) u7 7),Z1751,Z1751⟩,⟨(R u48 Z2471 48),(R (R Z7288 u74 74) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4957⟩,⟨⟨Z1027,(R Z6294 u13 13),Z1027,Z1027⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6970 u6 6) u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2959,(R Z7401 u13 13),Z2959,Z2959⟩,Z5323⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5723,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1359 u74 74),Z6704,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2193,(R Z7098 u7 7),Z2193,Z2193⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7549,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z554,Z5864,Z554,Z554⟩,⟨(R u96 Z1558 96),(R Z6790 u13 13),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u125 125),(R Z7206 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3733,Z7776,Z3733,Z3733⟩⟩,⟨⟨Z894,(R Z6120 u7 7),Z894,Z894⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6910 u6 6) u74 74),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2628,Z7310,Z2628,Z2628⟩,Z5046⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6350,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z7016 u6 6),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3009,(R Z7421 u13 13),Z3009,Z3009⟩,Z5413⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5752,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1404,(R Z6729 u6 6),Z1404,Z1404⟩,⟨Z2219,(R Z7139 u7 7),Z2219,Z2219⟩,⟨Z3397,Z7591,Z3397,Z3397⟩⟩,⟨⟨(R Z613 u74 74),(R Z5960 u7 7),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1603 96),Z6812,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R (R Z7226 u74 74) u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3861,Z7821,Z3861,Z3861⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6200 u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1846,(R Z6929 u6 6),Z1846,Z1846⟩,⟨(R (R Z2678 u114 114) u115 115),Z7330,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z5125⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z6422,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u112 Z2067 112),(R (R Z7036 u6 6) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3074,(R Z7468 u13 13),Z3074,Z3074⟩,Z5498⟩⟩,⟨⟨⟨Z386,Z5809,Z386,Z386⟩,⟨(R u96 Z1440 96),(R Z6748 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2238,(R (R Z7165 u7 7) u118 118),Z2238,Z2238⟩,⟨Z3510,Z7615,Z3510,Z3510⟩⟩,⟨⟨(R Z670 u69 69),(R Z6012 u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1650 96),(R Z6855 u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R Z7272 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4795⟩,⟨⟨Z997,Z6254,Z997,Z997⟩,⟨(R u37 Z1873 37),(R Z6950 u6 6),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7378 u118 118),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5185⟩,⟨⟨(R u32 Z1218 32),(R Z6552 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7055 u7 7),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3121,(R (R Z7484 u13 13) u119 119),Z3121,Z3121⟩,Z5624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z6576,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2140,(R (R Z7063 u7 7) u118 118),Z2140,Z2140⟩,⟨Z3158,Z7491,Z3158,Z3158⟩⟩,⟨⟨Z405,Z5814,Z405,Z405⟩,⟨(R u96 Z1451 96),(R Z6755 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R (R Z7171 u7 7) u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3528,Z7620,Z3528,Z3528⟩⟩,⟨⟨Z706,(R (R Z6032 u6 6) u7 7),Z706,Z706⟩,⟨(R u96 Z1655 96),Z6867,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),(R (R Z7277 u74 74) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4888⟩,⟨⟨Z1014,Z6266,Z1014,Z1014⟩,⟨Z1924,(R Z6956 u6 6),Z1924,Z1924⟩,⟨Z2847,(R Z7384 u119 119),Z2847,Z2847⟩,Z5204⟩⟩,⟨⟨⟨Z179,Z5692,Z179,Z179⟩,⟨(R u25 Z1316 25),(R Z6660 u119 119),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2170,(R Z7082 u7 7),Z2170,Z2170⟩,⟨Z3226,(R Z7530 u125 125),Z3226,Z3226⟩⟩,⟨⟨Z531,Z5849,Z531,Z531⟩,⟨(R u32 Z1531 32),(R Z6775 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R (R Z7192 u13 13) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3654,Z7748,Z3654,Z3654⟩⟩,⟨⟨Z774,(R Z6092 u6 6),Z774,Z774⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R (R Z6896 u6 6) u7 7) u118 118),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2476 112),(R Z7294 u13 13),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4993⟩,⟨⟨Z1035,(R Z6322 u13 13),Z1035,Z1035⟩,⟨(R u37 Z1980 37),(R (R Z6997 u6 6) u119 119),(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7407 u13 13) u119 119),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5370⟩⟩,⟨⟨⟨Z286,Z5731,Z286,Z286⟩,⟨(R u25 Z1371 25),(R Z6715 u6 6),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2202,(R Z7104 u7 7),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7555,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z563 u67 67),Z5869,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1575 32),Z6797,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R Z7212 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3762,(R Z7783 u119 119),Z3762,Z3762⟩⟩,⟨⟨Z920,(R Z6159 u7 7),Z920,Z920⟩,⟨Z1819,(R (R Z6915 u6 6) u74 74),Z1819,Z1819⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7316 u119 119),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5053⟩,⟨⟨(R (R Z1119 u6 6) u21 21),Z6378,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨(R u48 Z2041 48),(R (R Z7021 u6 6) u125 125),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7448 u13 13) u118 118),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5436⟩⟩,⟨⟨⟨Z346,Z5780,Z346,Z346⟩,⟨(R Z1410 u89 89),(R Z6734 u7 7),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2227,(R (R Z7154 u7 7) u119 119),Z2227,Z2227⟩,⟨Z3437,(R Z7596 u125 125),Z3437,Z3437⟩⟩,⟨⟨Z647,(R Z5970 u13 13),Z647,Z647⟩,⟨(R u96 Z1608 96),(R Z6817 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R (R Z7253 u74 74) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3874⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6214 u74 74) u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1852,(R (R Z6936 u6 6) u13 13),Z1852,Z1852⟩,⟨Z2754,(R Z7357 u118 118),Z2754,Z2754⟩,Z5146⟩,⟨⟨(R u85 Z1185 85),(R Z6431 u118 118),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),(R (R Z7043 u7 7) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R (R Z7473 u13 13) u125 125),Z3081,Z3081⟩,Z5503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5652,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),Z6592,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R (R Z7067 u7 7) u125 125),Z2144,Z2144⟩,⟨Z3175,(R Z7496 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5825,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1458 96),(R (R Z6760 u74 74) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R Z7175 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3540,(R Z7625 u118 118),Z3540,Z3540⟩⟩,⟨⟨Z724,(R (R Z6042 u6 6) u13 13),Z724,Z724⟩,⟨Z1712,(R Z6876 u118 118),Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R Z7281 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4903⟩,⟨⟨Z1018,(R Z6276 u118 118),Z1018,Z1018⟩,⟨(R u37 Z1930 37),(R Z6962 u6 6),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2866,(R Z7390 u118 118),Z2866,Z2866⟩,Z5283⟩⟩,⟨⟨⟨Z183,Z5700,Z183,Z183⟩,⟨Z1348,(R (R Z6676 u118 118) u119 119),Z1348,Z1348⟩,⟨(R Z2184 u74 74),(R Z7089 u7 7),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7535 u119 119),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5856,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1535 32),(R Z6780 u13 13),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2306 37),(R (R (R Z7197 u13 13) u74 74) u118 118),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3675,(R Z7753 u125 125),Z3675,Z3675⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6102 u7 7) u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,(R (R (R Z6900 u6 6) u7 7) u125 125),Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z7301 u13 13),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5001⟩,⟨⟨Z1039,(R (R Z6332 u13 13) u118 118),Z1039,Z1039⟩,⟨Z2010,(R Z7002 u6 6),Z2010,Z2010⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7413 u13 13),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5388⟩⟩,⟨⟨⟨Z290,Z5741,Z290,Z290⟩,⟨(R u25 Z1375 25),(R Z6721 u6 6),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2207,(R Z7130 u7 7),Z2207,Z2207⟩,⟨Z3337,(R (R Z7560 u118 118) u125 125),Z3337,Z3337⟩⟩,⟨⟨Z574,Z5914,Z574,Z574⟩,⟨(R u32 Z1580 32),(R Z6802 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R Z7218 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3827,(R Z7789 u118 118),Z3827,Z3827⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6174 u13 13) u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1828,(R Z6919 u6 6),Z1828,Z1828⟩,⟨Z2671,Z7322,Z2671,Z2671⟩,Z5072⟩,⟨⟨(R u85 Z1126 85),(R Z6400 u125 125),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2048 48),(R (R Z7026 u6 6) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3048 u121 121),(R (R Z7452 u13 13) u125 125),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5472⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5787,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),(R Z6741 u7 7),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,(R (R Z7158 u7 7) u118 118),Z2231,Z2231⟩,⟨Z3454,(R Z7601 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z656,Z5979,Z656,Z656⟩,⟨(R u96 Z1643 96),(R Z6844 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),(R Z7258 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3880⟩,⟨⟨Z989,(R Z6224 u74 74),Z989,Z989⟩,⟨Z1858,(R (R (R Z6941 u6 6) u13 13) u118 118),Z1858,Z1858⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7361 u125 125),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z5160⟩,⟨⟨(R Z1199 u119 119),Z6444,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7048 u7 7) u74 74) u118 118),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3093,(R Z7477 u13 13),Z3093,Z3093⟩,Z5557⟩⟩⟩,⟨⟨⟨⟨Z158,Z5674,Z158,Z158⟩,⟨(R u25 Z1255 25),(R Z6600 u125 125),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2154,(R (R Z7073 u7 7) u13 13),Z2154,Z2154⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7500 u125 125),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z478,Z5829,Z478,Z478⟩,⟨(R (R Z1490 u13 13) u21 21),(R Z6764 u13 13),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u112 Z2273 112),(R Z7182 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3589,(R (R Z7629 u119 119) u125 125),Z3589,Z3589⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),(R Z6050 u6 6),(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6885 u6 6) u7 7),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2457 48),(R (R Z7285 u74 74) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4939⟩,⟨⟨Z1023,(R Z6290 u125 125),Z1023,Z1023⟩,⟨Z1968,(R (R Z6967 u6 6) u119 119),Z1968,Z1968⟩,⟨(R Z2892 u118 118),(R Z7396 u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5308⟩⟩,⟨⟨⟨Z187,Z5706,Z187,Z187⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6692 u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2188 u74 74),(R Z7093 u7 7),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3264,Z7546,Z3264,Z3264⟩⟩,⟨⟨Z548,Z5861,Z548,Z548⟩,⟨(R u96 Z1549 96),(R Z6787 u13 13),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R (R (R Z7201 u13 13) u74 74) u125 125),Z2334,Z2334⟩,⟨Z3716,(R Z7764 u119 119),Z3716,Z3716⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6114 u7 7),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6904 u6 6) u74 74),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2484 112),(R Z7305 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5034⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R Z6344 u13 13),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z7006 u6 6),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2999,(R (R Z7418 u13 13) u118 118),Z2999,Z2999⟩,Z5408⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5747,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1394,(R (R Z6726 u6 6) u118 118),Z1394,Z1394⟩,⟨Z2214,(R Z7134 u7 7),Z2214,Z2214⟩,⟨Z3393,(R Z7565 u125 125),Z3393,Z3393⟩⟩,⟨⟨Z599,(R Z5956 u6 6),Z599,Z599⟩,⟨(R u96 Z1600 96),Z6808,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R (R Z7223 u74 74) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3858,(R Z7796 u125 125),Z3858,Z3858⟩⟩,⟨⟨Z936,(R Z6193 u74 74),Z936,Z936⟩,⟨Z1843,(R Z6926 u6 6),Z1843,Z1843⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7327 u118 118),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z5101⟩,⟨⟨Z1138,Z6415,Z1138,Z1138⟩,⟨(R u112 Z2061 112),(R (R (R Z7030 u6 6) u118 118) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R Z7458 u13 13),Z3052,Z3052⟩,Z5489⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5800,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1426 32),(R Z6745 u7 7),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,(R (R Z7162 u7 7) u125 125),Z2235,Z2235⟩,⟨Z3462,Z7612,Z3462,Z3462⟩⟩,⟨⟨(R Z666 u69 69),Z6004,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1647 96),Z6849,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z7262 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4767⟩,⟨⟨Z993,(R Z6234 u13 13),Z993,Z993⟩,⟨Z1866,(R (R (R Z6945 u6 6) u13 13) u125 125),Z1866,Z1866⟩,⟨Z2807,Z7367,Z2807,Z2807⟩,Z5178⟩,⟨⟨(R u32 Z1212 32),Z6536,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2116,(R (R (R Z7052 u7 7) u74 74) u125 125),Z2116,Z2116⟩,⟨Z3108,(R (R Z7481 u13 13) u118 118),Z3108,Z3108⟩,Z5586⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5681,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1307,(R Z6640 u119 119),Z1307,Z1307⟩,⟨Z2164,(R (R (R Z7078 u7 7) u13 13) u119 119),Z2164,Z2164⟩,⟨Z3222,(R Z7526 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z512,Z5836,Z512,Z512⟩,⟨(R u32 Z1520 32),Z6770,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R Z7186 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3616,Z7734,Z3616,Z3616⟩⟩,⟨⟨Z764,(R Z6076 u6 6),Z764,Z764⟩,⟨Z1753,(R (R Z6891 u6 6) u7 7),Z1753,Z1753⟩,⟨(R u112 Z2472 112),(R (R (R Z7289 u74 74) u119 119) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4965⟩,⟨⟨Z1028,(R Z6295 u13 13),Z1028,Z1028⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z6992 u6 6),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2962,(R Z7402 u13 13),Z2962,Z2962⟩,Z5336⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5724,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1360,(R Z6708 u125 125),Z1360,Z1360⟩,⟨Z2197,(R Z7100 u7 7),Z2197,Z2197⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7550,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z557,Z5865,Z557,Z557⟩,⟨(R u96 Z1559 96),(R Z6791 u13 13),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z7208 u74 74),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3758,(R Z7777 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z6136 u7 7),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6911 u6 6) u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2645,Z7311,Z2645,Z2645⟩,Z5047⟩,⟨⟨Z1095,Z6364,Z1095,Z1095⟩,⟨(R u48 Z2032 48),(R (R Z7017 u6 6) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R (R Z7422 u13 13) u125 125),Z3018,Z3018⟩,Z5414⟩⟩,⟨⟨⟨Z299,Z5758,Z299,Z299⟩,⟨Z1406,(R (R Z6730 u6 6) u125 125),Z1406,Z1406⟩,⟨Z2223,(R (R Z7140 u7 7) u118 118),Z2223,Z2223⟩,⟨Z3399,(R Z7592 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z614 u74 74),(R Z5961 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),(R Z6813 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R Z7248 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3862,(R Z7822 u125 125),Z3862,Z3862⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6206 u74 74),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1847,(R Z6930 u6 6),Z1847,Z1847⟩,⟨(R Z2680 u114 114),(R Z7331 u125 125),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z5126⟩,⟨⟨(R (R Z1172 u7 7) u21 21),Z6423,(R (R Z1172 u7 7) u21 21),(R (R Z1172 u7 7) u21 21)⟩,⟨(R u112 Z2070 112),(R (R Z7037 u7 7) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R (R Z7469 u13 13) u118 118),Z3075,Z3075⟩,Z5499⟩⟩,⟨⟨⟨Z391,Z5810,Z391,Z391⟩,⟨(R u96 Z1444 96),(R (R Z6749 u13 13) u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2239,(R (R (R Z7166 u7 7) u118 118) u125 125),Z2239,Z2239⟩,⟨Z3512,Z7616,Z3512,Z3512⟩⟩,⟨⟨Z671,Z6020,Z671,Z671⟩,⟨(R u96 Z1651 96),Z6863,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R (R Z7273 u74 74) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4812⟩,⟨⟨Z998,Z6255,Z998,Z998⟩,⟨(R u37 (R u5 Z1875 5) 37),(R Z6952 u6 6),(R u37 (R u5 Z1875 5) 37),(R u37 (R u5 Z1875 5) 37)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7379 u119 119),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5186⟩,⟨⟨(R u32 Z1219 32),(R Z6556 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7058 u7 7),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z7485 u13 13) u119 119) u125 125),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5625⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z5645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1236 96),Z6580,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2141,(R (R Z7064 u7 7) u119 119),Z2141,Z2141⟩,⟨Z3163,Z7492,Z3163,Z3163⟩⟩,⟨⟨(R u65 Z443 65),Z5815,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1452 96),(R Z6757 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R (R Z7172 u7 7) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3531,Z7621,Z3531,Z3531⟩⟩,⟨⟨Z707,(R (R Z6033 u6 6) u74 74),Z707,Z707⟩,⟨(R u96 Z1656 96),(R Z6870 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),(R (R Z7278 u74 74) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4893⟩,⟨⟨Z1015,Z6268,Z1015,Z1015⟩,⟨(R u37 Z1925 37),(R Z6957 u6 6),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2853,Z7386,Z2853,Z2853⟩,Z5221⟩⟩,⟨⟨⟨Z180,Z5694,Z180,Z180⟩,⟨(R u25 Z1317 25),Z6664,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2176,(R Z7085 u7 7),Z2176,Z2176⟩,⟨Z3228,Z7532,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5852,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1532 32),Z6777,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R (R Z7193 u13 13) u74 74),Z2295,Z2295⟩,⟨Z3656,(R Z7749 u118 118),Z3656,Z3656⟩⟩,⟨⟨Z775,(R Z6096 u6 6),Z775,Z775⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z6897 u6 6) u7 7) u119 119),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z7297 u13 13),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4996⟩,⟨⟨Z1036,(R Z6324 u13 13),Z1036,Z1036⟩,⟨(R u37 Z1989 37),(R Z6998 u6 6),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2984,(R Z7408 u13 13),Z2984,Z2984⟩,Z5377⟩⟩,⟨⟨⟨Z287,Z5734,Z287,Z287⟩,⟨(R u25 Z1372 25),(R (R Z6716 u6 6) u13 13),(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2203,(R Z7105 u7 7),Z2203,Z2203⟩,⟨Z3331,(R Z7556 u125 125),Z3331,Z3331⟩⟩,⟨⟨(R Z564 u67 67),Z5870,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1576 32),Z6799,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R Z7213 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3763,Z7785,Z3763,Z3763⟩⟩,⟨⟨Z921,(R Z6160 u7 7),Z921,Z921⟩,⟨Z1820,(R (R (R Z6916 u6 6) u74 74) u125 125),Z1820,Z1820⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7317,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5054⟩,⟨⟨(R Z1121 u6 6),Z6380,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u48 Z2044 48),(R (R Z7022 u6 6) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3035,(R (R Z7449 u13 13) u119 119),Z3035,Z3035⟩,Z5445⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5783,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1411,(R Z6735 u7 7),Z1411,Z1411⟩,⟨Z2228,(R Z7155 u7 7),Z2228,Z2228⟩,⟨Z3439,Z7598,Z3439,Z3439⟩⟩,⟨⟨Z650,(R Z5971 u13 13),Z650,Z650⟩,⟨(R u32 Z1633 32),Z6839,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z7254 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3875⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6216 u74 74) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R (R Z6937 u6 6) u13 13),Z1853,Z1853⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7358 u119 119),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5156⟩,⟨⟨(R u85 Z1186 85),(R Z6432 u118 118),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2083,(R (R Z7044 u7 7) u74 74),Z2083,Z2083⟩,⟨Z3086,(R (R Z7474 u13 13) u118 118),Z3086,Z3086⟩,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),Z6594,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,(R (R Z7068 u7 7) u13 13),Z2145,Z2145⟩,⟨Z3176,(R Z7497 u119 119),Z3176,Z3176⟩⟩,⟨⟨Z471,Z5826,Z471,Z471⟩,⟨Z1466,(R Z6761 u74 74),Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R Z7178 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3564,(R (R Z7626 u118 118) u125 125),Z3564,Z3564⟩⟩,⟨⟨Z743,(R (R Z6044 u6 6) u13 13),Z743,Z743⟩,⟨Z1723,(R Z6879 u119 119),Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z7282 u74 74) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4917⟩,⟨⟨Z1019,(R Z6280 u119 119),Z1019,Z1019⟩,⟨(R u37 Z1932 37),(R Z6964 u6 6),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7391 u118 118) u125 125),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z5284⟩⟩,⟨⟨⟨Z184,Z5701,Z184,Z184⟩,⟨Z1351,(R Z6680 u118 118),Z1351,Z1351⟩,⟨(R Z2185 u74 74),(R (R Z7090 u7 7) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7536,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z541,Z5857,Z541,Z541⟩,⟨(R u96 Z1546 96),(R Z6783 u13 13),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2312 37),(R (R (R Z7198 u13 13) u74 74) u119 119),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3677,Z7757,Z3677,Z3677⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6104 u7 7) u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6901 u6 6) u74 74),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2481 112),(R (R Z7302 u13 13) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5025⟩,⟨⟨Z1040,(R (R Z6334 u13 13) u119 119),Z1040,Z1040⟩,⟨Z2021,(R Z7003 u6 6),Z2021,Z2021⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7414 u13 13),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5389⟩⟩,⟨⟨⟨Z291,Z5742,Z291,Z291⟩,⟨(R u25 Z1376 25),(R Z6722 u6 6),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2208,(R Z7131 u7 7),Z2208,Z2208⟩,⟨Z3339,(R Z7562 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z588,(R Z5934 u118 118),Z588,Z588⟩,⟨(R u32 Z1581 32),Z6803,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R Z7220 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3828,(R (R Z7790 u118 118) u125 125),Z3828,Z3828⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6177 u74 74),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1832,(R Z6922 u6 6),Z1832,Z1832⟩,⟨Z2672,Z7323,Z2672,Z2672⟩,Z5093⟩,⟨⟨(R u85 Z1127 85),Z6409,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2050 48),(R (R (R Z7027 u6 6) u118 118) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7454 u13 13),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5476⟩⟩,⟨⟨⟨Z353,Z5788,Z353,Z353⟩,⟨(R u32 Z1420 32),(R Z6742 u7 7),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,(R (R Z7159 u7 7) u119 119),Z2232,Z2232⟩,⟨Z3455,Z7602,Z3455,Z3455⟩⟩,⟨⟨Z657,Z5992,Z657,Z657⟩,⟨(R u96 Z1644 96),Z6845,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R Z7259 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3881⟩,⟨⟨Z990,(R Z6228 u74 74),Z990,Z990⟩,⟨Z1860,(R (R (R Z6942 u6 6) u13 13) u119 119),Z1860,Z1860⟩,⟨Z2795,Z7363,Z2795,Z2795⟩,Z5163⟩,⟨⟨(R u32 Z1203 32),(R Z6445 u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7049 u7 7) u74 74) u119 119),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3101,(R (R Z7478 u13 13) u125 125),Z3101,Z3101⟩,Z5561⟩⟩⟩,⟨⟨⟨⟨Z159,Z5676,Z159,Z159⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),Z6630,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨Z2156,(R (R Z7075 u7 7) u13 13),Z2156,Z2156⟩,⟨(R Z3207 u125 125),Z7522,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5830,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u85 Z1500 85),Z6765,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2274 112),(R (R Z7183 u74 74) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3595,Z7630,Z3595,Z3595⟩⟩,⟨⟨(R Z749 u7 7),(R Z6062 u6 6),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R Z6886 u6 6) u7 7) u13 13),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2462 48),(R (R (R Z7286 u74 74) u118 118) u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4943⟩,⟨⟨Z1024,(R Z6292 u125 125),Z1024,Z1024⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6968 u6 6),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2946,(R Z7397 u125 125),Z2946,Z2946⟩,Z5309⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5707,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6696 u119 119),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2189,(R (R Z7094 u7 7) u125 125),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7547 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z550,Z5862,Z550,Z550⟩,⟨(R u96 Z1556 96),(R (R Z6788 u13 13) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z7202 u74 74),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3719,(R (R Z7765 u119 119) u125 125),Z3719,Z3719⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6117 u7 7),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,(R (R Z6907 u6 6) u74 74),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R Z7306 u13 13) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5040⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R (R Z6346 u13 13) u125 125),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7007 u6 6),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3005,(R (R Z7419 u13 13) u119 119),Z3005,Z3005⟩,Z5409⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5748,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1395,(R (R Z6727 u6 6) u119 119),Z1395,Z1395⟩,⟨Z2217,(R Z7135 u7 7),Z2217,Z2217⟩,⟨Z3394,Z7588,Z3394,Z3394⟩⟩,⟨⟨Z600,(R Z5957 u7 7),Z600,Z600⟩,⟨(R u96 Z1601 96),Z6809,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z7224 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3859,(R Z7818 u118 118),Z3859,Z3859⟩⟩,⟨⟨Z941,(R Z6195 u74 74),Z941,Z941⟩,⟨Z1844,(R (R Z6927 u6 6) u118 118),Z1844,Z1844⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7328 u119 119),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z5118⟩,⟨⟨(R Z1147 u118 118),Z6416,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2064 112),(R (R Z7032 u6 6) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R Z7459 u13 13),Z3054,Z3054⟩,Z5493⟩⟩,⟨⟨⟨Z380,Z5805,Z380,Z380⟩,⟨(R u32 Z1431 32),(R Z6746 u7 7),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2236,(R (R (R Z7163 u7 7) u118 118) u119 119),Z2236,Z2236⟩,⟨Z3465,(R Z7613 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R Z668 u69 69),Z6006,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1648 96),Z6850,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R Z7263 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4783⟩,⟨⟨Z995,Z6244,Z995,Z995⟩,⟨Z1869,(R Z6946 u6 6),Z1869,Z1869⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7369 u125 125),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5179⟩,⟨⟨(R u32 Z1215 32),Z6544,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7053 u7 7) u13 13),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3109,(R (R (R Z7482 u13 13) u118 118) u125 125),Z3109,Z3109⟩,Z5597⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5683,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u25 Z1309 25),Z6648,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2165,(R (R Z7079 u7 7) u13 13),Z2165,Z2165⟩,⟨Z3223,(R Z7527 u119 119),Z3223,Z3223⟩⟩,⟨⟨Z518,Z5837,Z518,Z518⟩,⟨(R u32 Z1521 32),Z6772,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R (R Z7187 u74 74) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3617,(R Z7737 u119 119),Z3617,Z3617⟩⟩,⟨⟨Z765,(R Z6080 u6 6),Z765,Z765⟩,⟨Z1756,(R (R Z6892 u6 6) u7 7),Z1756,Z1756⟩,⟨(R u112 Z2473 112),(R (R Z7291 u74 74) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4983⟩,⟨⟨Z1029,(R Z6298 u13 13),Z1029,Z1029⟩,⟨(R Z1976 u118 118),(R Z6994 u6 6),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7404 u13 13),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5362⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5727,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u25 Z1362 25),(R Z6712 u125 125),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2198,(R Z7101 u7 7),Z2198,Z2198⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7551 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z559 u67 67),Z5866,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1560 96),(R (R Z6792 u13 13) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u101 101) u125 125),(R Z7209 u74 74),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3759,(R Z7778 u119 119),Z3759,Z3759⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6142 u7 7),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z6912 u6 6) u74 74) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2646,Z7313,Z2646,Z2646⟩,Z5049⟩,⟨⟨Z1108,Z6365,Z1108,Z1108⟩,⟨(R u48 Z2035 48),(R (R Z7018 u6 6) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7444 u13 13),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5415⟩⟩,⟨⟨⟨Z334,Z5760,Z334,Z334⟩,⟨(R Z1407 u89 89),(R (R Z6731 u7 7) u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2224,(R Z7142 u7 7),Z2224,Z2224⟩,⟨Z3433,(R Z7593 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z616,(R Z5964 u74 74),Z616,Z616⟩,⟨(R u96 Z1605 96),(R Z6814 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R Z7250 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3863,(R Z7825 u118 118),Z3863,Z3863⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6208 u74 74),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1848,(R (R Z6931 u6 6) u125 125),Z1848,Z1848⟩,⟨Z2748,Z7353,Z2748,Z2748⟩,Z5129⟩,⟨⟨(R u85 Z1175 85),Z6426,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),(R (R (R Z7038 u7 7) u13 13) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,(R (R Z7470 u13 13) u119 119),Z3077,Z3077⟩,Z5500⟩⟩,⟨⟨⟨Z392,Z5811,Z392,Z392⟩,⟨(R u96 Z1445 96),(R Z6750 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R (R Z7167 u7 7) u119 119),Z2240,Z2240⟩,⟨Z3514,(R Z7617 u125 125),Z3514,Z3514⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),(R Z6026 u125 125),(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1652 96),(R Z6864 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R (R Z7274 u74 74) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4831⟩,⟨⟨Z999,Z6257,Z999,Z999⟩,⟨(R u37 (R u5 Z1880 5) 37),(R Z6953 u6 6),(R u37 (R u5 Z1880 5) 37),(R u37 (R u5 Z1880 5) 37)⟩,⟨Z2840,Z7380,Z2840,Z2840⟩,Z5188⟩,⟨⟨(R u32 Z1221 32),Z6560,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7059 u7 7),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7486 u13 13),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30667 ok30667)
