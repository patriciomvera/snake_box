import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s15678 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 16980091061) (lf 69827109511223) (lf 9076599815166644076580)) (node (lf 6107389981) (lf 972891882211819716) (lf 3211543) (lf 6107389981)) (node (lf 1417261) (lf 135804116164759) (lf 3375473) (lf 1417261)) (node (lf 93694038668630720082395158) (lf 1990891) (lf 1080983764853276707) (lf 93694038668630720082395158))) (node (node (lf 3020136465) (lf 12819292335) (lf 69827377979451) (lf 130853024677926)) (node (lf 319523) (lf 130855844044998) (lf 3326247) (lf 319523)) (node (lf 12819226791) (lf 14564368537) (lf 711647908310794256) (lf 12819226791)) (node (lf 135802505322647) (lf 1941613) (lf 9371873817837565493278) (lf 135802505322647))) (node (node (lf 13960085649) (lf 581699) (lf 1139548160517701820) (lf 108864805060676)) (node (lf 1324087979945549858) (lf 1522263958689046594) (lf 3473719) (lf 1324087979945549858)) (node (lf 11879686289) (lf 16980353243) (lf 837756396002107422) (lf 11879686289)) (node (lf 12416639129) (lf 69826572574767) (lf 108860778528776) (lf 12416639129))) (node (node (lf 118209782161559) (lf 1468220762757849154) (lf 3195139) (lf 129756465823826)) (node (lf 101716168335497) (lf 14832804037) (lf 3227987) (lf 101716168335497)) (node (lf 1482805) (lf 17114587343) (lf 963865983540641827) (lf 1482805)) (node (lf 138001528610995) (lf 1085498367919390896) (lf 9224254824853300346902) (lf 138001528610995)))) (node (node (node (lf 303109) (lf 9298010295745849426076) (lf 140204310192311) (lf 1343524)) (node (lf 155037179789342) (lf 7315497029) (lf 3195163) (lf 155037179789342)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 3252619) (lf 12684992677)) (node (lf 101717107957911) (lf 15369543845) (lf 1135039055815114787) (lf 101717107957911))) (node (node (lf 1207006483456327684) (lf 17114325167) (lf 140204578791611) (lf 107764085456946)) (node (lf 10773132748219717271556) (lf 5436448841) (lf 3359023) (lf 10773132748219717271556)) (node (lf 1071961176731410598) (lf 1794139) (lf 927820693310300176) (lf 1071961176731410598)) (node (lf 9076626847213796245654) (lf 62129722466349) (lf 7231799291609604079624) (lf 9076626847213796245654))) (node (node (lf 12080873624) (lf 11953832472922519257092) (lf 14093884494345342271550) (lf 130855037943876)) (node (lf 11678318759) (lf 119861130461395) (lf 3375425) (lf 11678318759)) (node (lf 16174686353) (lf 14832803997) (lf 1080950779503992862) (lf 16174686353)) (node (lf 16711622837) (lf 140203907735727) (lf 135249057988616) (lf 16711622837))) (node (node (lf 963870386419859607) (lf 13826064583) (lf 3260675) (lf 1933420)) (node (lf 792726454291169416) (lf 47834326425623) (lf 3359063) (lf 792726454291169416)) (node (lf 12416622771) (lf 1827037) (lf 981883680853491747) (lf 12416622771)) (node (lf 1548349) (lf 16577880275) (lf 129752439291926) (lf 1548349)))) (node (node (node (lf 22541666230281) (lf 8523341879) (lf 1144050661371592886) (lf 137449960325156)) (node (lf 1302559) (lf 129756332400836) (lf 3326235) (lf 1302559)) (node (lf 130304812884133) (lf 9076798001593970114710) (lf 3187075) (lf 130304812884133)) (node (lf 135802102669463) (lf 8255283307) (lf 6862999529118679597084) (lf 135802102669463))) (node (node (lf 5301985297) (lf 1564861) (lf 9298289549712696230074) (lf 115460666966066)) (node (lf 125906229469349) (lf 14027448465) (lf 3195187) (lf 125906229469349)) (node (lf 3288702993) (lf 138003542139091) (lf 1143993478645309456) (lf 3288702993)) (node (lf 3825655833) (lf 9298240007368016167116) (lf 7231925392399170682888) (lf 3825655833))) (node (node (lf 1237015) (lf 125907840344261) (lf 140204310388927) (lf 9224317900536851087428)) (node (lf 26940786663461) (lf 1744981) (lf 3293509) (lf 26940786663461)) (node (lf 1378133375302656034) (lf 8523604047) (lf 1144001175226703902) (lf 1378133375302656034)) (node (lf 1531963) (lf 1144046262788374702) (lf 8781388851895389683734) (lf 1531963))) (node (node (lf 10268893321) (lf 40136939708425) (lf 3350935) (lf 130857722298476)) (node (lf 12550791341) (lf 119311441748167) (lf 3195235) (lf 12550791341)) (node (lf 12416622757) (lf 1810641) (lf 1080976068271767587) (lf 12416622757)) (node (lf 4094009373) (lf 16309182643) (lf 7305658340891777351716) (lf 4094009373)))) (node (node (node (lf 92369178460297) (lf 12819325111) (lf 136905708208312) (lf 108862791794726)) (node (lf 14899470486) (lf 7449731143) (lf 3309861) (lf 14899470486)) (node (lf 11142328850567662002214) (lf 16711885015) (lf 3359103) (lf 11142328850567662002214)) (node (lf 135801968418983) (lf 1941739) (lf 8043591150937750011934) (lf 135801968418983))) (node (node (lf 148439304618014) (lf 1548465) (lf 139105067180221) (lf 135251876560946)) (node (lf 125356406538405) (lf 16174948553) (lf 3391797) (lf 125356406538405)) (node (lf 11879702697) (lf 137453719216338) (lf 981870486713819164) (lf 11879702697)) (node (lf 3825541145) (lf 9298226494919463764140) (lf 107761266884616) (lf 3825541145))) (node (node (lf 1252030385236410391) (lf 125358554316997) (lf 1148555359906676926) (lf 130855172161606)) (node (lf 97318121824421) (lf 121510330785989) (lf 3260743) (lf 97318121824421)) (node (lf 102266796671155) (lf 14967070879) (lf 981879282806915107) (lf 102266796671155)) (node (lf 12685107379) (lf 1657386792661942320) (lf 107762206408726) (lf 12685107379))) (node (node (lf 14563877001) (lf 114912455614601) (lf 3178765) (lf 137454926381166)) (node (lf 1925293) (lf 135804653068499) (lf 3342691) (lf 1925293)) (node (lf 30239992635415) (lf 876579) (lf 1080977167783411747) (lf 30239992635415)) (node (lf 12685107357) (lf 204517216518196) (lf 9076545771971115532324) (lf 12685107357))))) (node (node (node (node (lf 73733) (lf 12684992669) (lf 69826975031351) (lf 107763145932836)) (node (lf 6107389983) (lf 972891882211819656) (lf 3227927) (lf 6107389983)) (node (lf 7315234853) (lf 135804653068487) (lf 3482023) (lf 7315234853)) (node (lf 93696104730989123407855654) (lf 16242262244) (lf 1117012562409111587) (lf 93696104730989123407855654))) (node (node (lf 5167620113) (lf 12819292319) (lf 69827243499579) (lf 135251071254566)) (node (lf 417827) (lf 130856783577295) (lf 3424553) (lf 417827)) (node (lf 16040452263) (lf 16711885001) (lf 774698303698001936) (lf 16040452263)) (node (lf 7010591510958326464662) (lf 59930564993069) (lf 8043744273325080887326) (lf 7010591510958326464662))) (node (node (lf 12147990681) (lf 680003) (lf 139104060407996) (lf 115461874925636)) (node (lf 1324087980348203042) (lf 1522266157712302146) (lf 3522871) (lf 1324087980348203042)) (node (lf 16174686381) (lf 14832853149) (lf 927828389891694622) (lf 16174686381)) (node (lf 16711622839) (lf 62129856700463) (lf 1114120) (lf 16711622839))) (node (node (lf 118209782210711) (lf 118211393167559) (lf 3219847) (lf 130855977467986)) (node (lf 97318121808009) (lf 990910679573217476) (lf 3277139) (lf 97318121808009)) (node (lf 3557187621) (lf 14966972575) (lf 981880382318559267) (lf 3557187621)) (node (lf 16845889723) (lf 132507124760752) (lf 108861718052886) (lf 16845889723)))) (node (node (node (lf 565253) (lf 4228341791) (lf 1144050661371822294) (lf 129753378816036)) (node (lf 1286173) (lf 130306155323589) (lf 3244315) (lf 1286173)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 3277175) (lf 15906218149)) (node (lf 135802102669491) (lf 129757741613220) (lf 1144046255204073507) (lf 135802102669491))) (node (node (lf 1207006484530069508) (lf 17114325151) (lf 140204578660539) (lf 7748515314347014651954)) (node (lf 10773132750418740527108) (lf 14027448525) (lf 3408175) (lf 10773132750418740527108)) (node (lf 1450033) (lf 6241869907) (lf 981863889644052496) (lf 1450033)) (node (lf 9076653869361651826838) (lf 68726792233005) (lf 82472499068936) (lf 9076653869361651826838))) (node (node (lf 14228357272) (lf 11953868501719538221060) (lf 140204578889967) (lf 135253084520516)) (node (lf 12215189671) (lf 133055269994707) (lf 3408193) (lf 12215189671)) (node (lf 8855234388183685070992) (lf 16980353229) (lf 1116979577059827742) (lf 8855234388183685070992)) (node (lf 12416524441) (lf 140203773485263) (lf 137448081276936) (lf 12416524441))) (node (node (lf 117659959230615) (lf 14362935495) (lf 3293443) (lf 1949806)) (node (lf 828755251310133384) (lf 65426781003799) (lf 3318163) (lf 828755251310133384)) (node (lf 103915996995749) (lf 1827033) (lf 981884780365135907) (lf 103915996995749)) (node (lf 4094124085) (lf 16577880243) (lf 130851950936086) (lf 4094124085)))) (node (node (node (lf 9740061028098951421956) (lf 4228243487) (lf 1144050111280234678) (lf 9076870031144286797860)) (node (lf 253975) (lf 129757137731789) (lf 3178789) (lf 253975)) (node (lf 1062952877965025444) (lf 5973401673) (lf 3219847) (lf 1062952877965025444)) (node (lf 105015642841255) (lf 8255299691) (lf 8043591149838238384156) (lf 105015642841255))) (node (node (lf 5301985311) (lf 1564857) (lf 9372076526007534436538) (lf 1458226)) (node (lf 125906229502117) (lf 14027432137) (lf 3277107) (lf 125906229502117)) (node (lf 7583703085) (lf 138003676356819) (lf 981868287690563608) (lf 7583703085)) (node (lf 8120639543) (lf 9298240007368016167084) (lf 97865662087176) (lf 8120639543))) (node (node (lf 30238650343447) (lf 116561924391109) (lf 1148555360443678942) (lf 115462009143366)) (node (lf 22542605918217) (lf 5704933445) (lf 3342661) (lf 22542605918217)) (node (lf 1378133375436873762) (lf 14967070935) (lf 981877083783626787) (lf 1378133375436873762)) (node (lf 8254890043) (lf 1080995317913600174) (lf 91269531746326) (lf 8254890043))) (node (node (lf 12416393367) (lf 114912455614661) (lf 3547567) (lf 135255768875116)) (node (lf 1433773) (lf 119311441748119) (lf 3228003) (lf 1433773)) (node (lf 12685058213) (lf 1777873) (lf 1135019264605519907) (lf 12685058213)) (node (lf 8389107757) (lf 1126035163082014898) (lf 91270471270436) (lf 8389107757)))) (node (node (node (lf 109961364504713) (lf 12819325103) (lf 16711876792) (lf 115459861659686)) (node (lf 122058542669974) (lf 131405666967751) (lf 3211559) (lf 122058542669974)) (node (lf 11879702695) (lf 14564384921) (lf 3383707) (lf 11879702695)) (node (lf 135801968418967) (lf 16846282987) (lf 7527091324072197799966) (lf 135801968418967))) (node (node (lf 139273) (lf 1515697) (lf 139105000063196) (lf 137450899849266)) (node (lf 125356406571173) (lf 14027399313) (lf 3359031) (lf 125356406571173)) (node (lf 11879702673) (lf 137453853434066) (lf 1080949679992365084) (lf 11879702673)) (node (lf 8120639513) (lf 9298240007367613317292) (lf 7748515291257270468616) (lf 8120639513))) (node (node (lf 1252047977422454807) (lf 1630279) (lf 1148553160883421374) (lf 135253218738246)) (node (lf 101716168335525) (lf 14832804051) (lf 3293511) (lf 101716168335525)) (node (lf 133053122248883) (lf 14967038159) (lf 1080958476085461027) (lf 133053122248883)) (node (lf 138001394393267) (lf 132507192107217) (lf 7748515298953851863062) (lf 138001394393267))) (node (node (lf 972878684850667656) (lf 119310502125705) (lf 3244301) (lf 137455463252086)) (node (lf 1532079) (lf 122609976631447) (lf 3178861) (lf 1532079)) (node (lf 65424633258023) (lf 194620672196642) (lf 1135020364117164067) (lf 65424633258023)) (node (lf 16980091067) (lf 204517484953652) (lf 9224119724561060380708) (lf 16980091067))))) (node (node (node (node (lf 2483101701) (lf 16980091053) (lf 1684415537855774774) (lf 8781541981979301953572)) (node (lf 155037179559964) (lf 972891882211803272) (lf 3277079) (lf 155037179559964)) (node (lf 11068532865974057410596) (lf 122609976533143) (lf 3277173) (lf 11068532865974057410596)) (node (lf 93696104730988573316399126) (lf 15906676933) (lf 1135026961187029027) (lf 93696104730988573316399126))) (node (node (lf 5167751197) (lf 17114325175) (lf 13946297033705294348346) (lf 137450094542886)) (node (lf 1351717) (lf 130856783569094) (lf 3457321) (lf 1351717)) (node (lf 16040583343) (lf 14564270233) (lf 783705503086960656) (lf 16040583343)) (node (lf 9076653869361651925158) (lf 68727060930637) (lf 9150566937645734903848) (lf 9076653869361651925158))) (node (node (lf 14295474329) (lf 1613893) (lf 69827243729007) (lf 1605700)) (node (lf 100617059377319) (lf 1522266157846519874) (lf 3391803) (lf 100617059377319)) (node (lf 11879653521) (lf 14832804045) (lf 963857187447529502) (lf 11879653521)) (node (lf 12416622761) (lf 69826438094895) (lf 129751499767816) (lf 12416622761))) (node (node (lf 100066162573463) (lf 117661570236615) (lf 3227907) (lf 135254024044626)) (node (lf 101716168319113) (lf 1761367) (lf 3293523) (lf 101716168319113)) (node (lf 11363464596172608782372) (lf 17114587295) (lf 1080959575597105187) (lf 11363464596172608782372)) (node (lf 16845856947) (lf 132506990543024) (lf 115458787917846) (lf 16845856947)))) (node (node (node (lf 4630814725) (lf 8523341883) (lf 1144050661371822262) (lf 130852890460196)) (node (lf 14832607389) (lf 130306960629957) (lf 3277083) (lf 14832607389)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 3309943) (lf 15906349229)) (node (lf 101717107859607) (lf 1925227) (lf 7895918111459421437968) (lf 101717107859607))) (node (node (lf 3154370577) (lf 9371806279240076607646) (lf 9372081034555501134042) (lf 107764085456946)) (node (lf 99517413531813) (lf 14027448521) (lf 3440943) (lf 99517413531813)) (node (lf 3288719377) (lf 6376087635) (lf 1080943082922598416) (lf 3288719377)) (node (lf 9076653868811560468630) (lf 13429788191944845393964) (lf 7231862342004387381256) (lf 9076653868811560468630))) (node (node (lf 14228553880) (lf 11953868503918561476612) (lf 140204578889919) (lf 137452107808836)) (node (lf 12215238823) (lf 133055538430163) (lf 3440961) (lf 12215238823)) (node (lf 32439284441139) (lf 14832738461) (lf 1134993975837745182) (lf 32439284441139)) (node (lf 16711622825) (lf 140203773255855) (lf 6125057705276382412822) (lf 16711622825))) (node (node (lf 117659959279767) (lf 14362984647) (lf 3318163) (lf 2015350)) (node (lf 828759099802173576) (lf 65426780905495) (lf 3375457) (lf 828759099802173576)) (node (lf 12685058227) (lf 1827025) (lf 981886979388424227) (lf 12685058227)) (node (lf 4094124077) (lf 16846315731) (lf 135249997512726) (lf 4094124077)))) (node (node (node (lf 9740205152083120300036) (lf 8523341871) (lf 2039929) (lf 97867675353126)) (node (lf 516127) (lf 129757137707204) (lf 3195173) (lf 516127)) (node (lf 1433647) (lf 14564384981) (lf 3244411) (lf 1433647)) (node (lf 105015642841239) (lf 16040960235) (lf 7895990176750040891422) (lf 105015642841239))) (node (node (lf 148439304486928) (lf 1564849) (lf 2072701) (lf 129754318340146)) (node (lf 98967590600869) (lf 16174948557) (lf 3309875) (lf 98967590600869)) (node (lf 3288670225) (lf 122060556427474) (lf 774704900767768604) (lf 3288670225)) (node (lf 3825639465) (lf 8855504637150434525356) (lf 8707664918298619166728) (lf 3825639465))) (node (node (lf 47832447000599) (lf 125358017413317) (lf 1148555360443678910) (lf 1622086)) (node (lf 89462576903014139050622984) (lf 119311307530437) (lf 3162439) (lf 89462576903014139050622984)) (node (lf 102816619602099) (lf 14967070927) (lf 918828887084204067) (lf 102816619602099)) (node (lf 8254873651) (lf 1144046262788145326) (lf 97866601611286) (lf 8254873651))) (node (node (lf 14563877015) (lf 119310502125765) (lf 3178761) (lf 137454792163436)) (node (lf 1532077) (lf 135804250415303) (lf 3260771) (lf 1532077)) (node (lf 846777897163571364) (lf 122060556402896) (lf 963883575726948387) (lf 846777897163571364)) (node (lf 12685107381) (lf 8389599285) (lf 8707610890496253411364) (lf 12685107381)))) (node (node (node (lf 109962438246537) (lf 12819325087) (lf 2056315) (lf 1359910)) (node (lf 14899724447) (lf 131406606491847) (lf 3227943) (lf 14899724447)) (node (lf 16040468655) (lf 14564368585) (lf 3473791) (lf 16040468655)) (node (lf 105015642742935) (lf 1958123) (lf 7896026205547059920926) (lf 105015642742935))) (node (node (lf 11812348040) (lf 104466222612656) (lf 139105000063164) (lf 8707809056576439468082)) (node (lf 1368103) (lf 16174948497) (lf 3408183) (lf 1368103)) (node (lf 16174686383) (lf 14832853205) (lf 1134992876326117404) (lf 16174686383)) (node (lf 12416639157) (lf 1957999) (lf 9076680864566774104072) (lf 12416639157))) (node (node (lf 1252047979033116695) (lf 1468216364308684866) (lf 3162371) (lf 137452242026566)) (node (lf 92919941079177) (lf 14295916741) (lf 3342663) (lf 92919941079177)) (node (lf 133053390684339) (lf 17114587351) (lf 1135001672419213347) (lf 133053390684339)) (node (lf 16845873339) (lf 132507192107185) (lf 8707745990788493377558) (lf 16845873339))) (node (node (lf 3959676957) (lf 114912455598217) (lf 3211535) (lf 135255903092846)) (node (lf 15772115119) (lf 135804116164807) (lf 3244399) (lf 15772115119)) (node (lf 65424633258007) (lf 1925349) (lf 1144027563506122787) (lf 65424633258007)) (node (lf 12685058221) (lf 2023543) (lf 97867541135396) (lf 12685058221))))) (node (node (node (node (lf 4630585349) (lf 16980091037) (lf 140204310421687) (lf 115459727441956)) (node (lf 155037179789340) (lf 1679437) (lf 3326231) (lf 155037179789340)) (node (lf 11879686309) (lf 135804116066455) (lf 3309941) (lf 11879686309)) (node (lf 101717107957927) (lf 15906676901) (lf 1144034160575987747) (lf 101717107957927))) (node (node (lf 1206988891270283268) (lf 12819226783) (lf 140204713140467) (lf 8781713119864653971494)) (node (lf 10773096719422698307588) (lf 7583965263) (lf 3391789) (lf 10773096719422698307588)) (node (lf 131404458746023) (lf 16711884953) (lf 918813493921341456) (lf 131404458746023)) (node (lf 9076653869361651925142) (lf 68727060930605) (lf 8043618184630142189620) (lf 9076653869361651925142))) (node (node (lf 14295670937) (lf 46734143692805) (lf 14093884496544365527102) (lf 129755526299716)) (node (lf 100067236446375) (lf 120410953392339) (lf 3350935) (lf 100067236446375)) (node (lf 16174686377) (lf 16980353237) (lf 981871586225446942) (lf 16174686377)) (node (lf 12416622745) (lf 13503584176538449985582) (lf 130851011411976) (lf 12416622745))) (node (node (lf 117658348617879) (lf 117661570236615) (lf 3252619) (lf 137453047332946)) (node (lf 828759099802173604) (lf 65426781003847) (lf 3342675) (lf 828759099802173604)) (node (lf 101716973740197) (lf 1585318752055656528) (lf 1144009971319816227) (lf 101716973740197)) (node (lf 1126004373065261234) (lf 16846348531) (lf 1228822) (lf 1126004373065261234)))) (node (node (node (lf 1122313) (lf 4228309023) (lf 1117028513516011702) (lf 135250937036836)) (node (lf 14765490333) (lf 120960239378628) (lf 3293467) (lf 14765490333)) (node (lf 130304007577765) (lf 9076798002144061472918) (lf 3449251) (lf 130304007577765)) (node (lf 135802102669479) (lf 7449976939) (lf 6641539521041959993372) (lf 135802102669479))) (node (node (lf 5301854225) (lf 1441185969646010416) (lf 9372081034555501134010) (lf 108863597101106)) (node (lf 125905692598437) (lf 16174948559) (lf 3457327) (lf 125905692598437)) (node (lf 7583703087) (lf 8255135827) (lf 1134986279256350736) (lf 7583703087)) (node (lf 1515577) (lf 139104127590573) (lf 91268592222216) (lf 1515577))) (node (node (lf 14228553884) (lf 117111747322053) (lf 140204578824383) (lf 8707809066472044118084)) (node (lf 1384489) (lf 133055538446547) (lf 3178821) (lf 1384489)) (node (lf 1378131176279400482) (lf 16980353181) (lf 1134993975838007326) (lf 1378131176279400482)) (node (lf 16711622809) (lf 1144046262788374734) (lf 90170020102166) (lf 16711622809))) (node (node (lf 1253401) (lf 1646665) (lf 3326211) (lf 2048122)) (node (lf 828759099802157192) (lf 103367511432038939215052822) (lf 3162467) (lf 828759099802157192)) (node (lf 12148170917) (lf 1810649) (lf 981896874993221667) (lf 12148170917)) (node (lf 4094074925) (lf 16846315699) (lf 137449020801046) (lf 4094074925)))) (node (node (node (lf 110512261243017) (lf 8523341855) (lf 16712122584) (lf 107763280150566)) (node (lf 12751986838) (lf 1695823) (lf 3260709) (lf 12751986838)) (node (lf 7449468967) (lf 14564384969) (lf 3416479) (lf 7449468967)) (node (lf 100617327796375) (lf 16846266603) (lf 6862999530218191224862) (lf 100617327796375))) (node (node (lf 148439304618000) (lf 1548473) (lf 8389615725) (lf 130853829984306)) (node (lf 125355869667493) (lf 14027432081) (lf 3326259) (lf 125355869667493)) (node (lf 11879702701) (lf 137453853442267) (lf 918820090991108124) (lf 11879702701)) (node (lf 3825639449) (lf 9298240007368015970476) (lf 9224173752363426136072) (lf 3825639449))) (node (node (lf 47832447049751) (lf 125358554284229) (lf 1148555360443547838) (lf 129755660517446)) (node (lf 10920724719606218145828) (lf 14564368595) (lf 3211591) (lf 10920724719606218145828)) (node (lf 133602945179827) (lf 17114587355) (lf 927836086473162787) (lf 133602945179827)) (node (lf 11585104751533025091634) (lf 1144045712696787118) (lf 97866601611286) (lf 11585104751533025091634))) (node (node (lf 12416393353) (lf 110514274869385) (lf 3211529) (lf 135255903092846)) (node (lf 15772115117) (lf 122609976631495) (lf 3309923) (lf 15772115117)) (node (lf 1499191) (lf 876611) (lf 981897974504865827) (lf 1499191)) (node (lf 12685107373) (lf 8120868917) (lf 8781397866791225835556) (lf 12685107373)))) (node (node (node (lf 109962438312073) (lf 17114325179) (lf 69827377979483) (lf 129753513033766)) (node (lf 303139) (lf 122059751022790) (lf 3309863) (lf 303139)) (node (lf 131403519221927) (lf 16711885013) (lf 3539327) (lf 131403519221927)) (node (lf 135802505322663) (lf 2056427) (lf 9298086841542593069086) (lf 135802505322663))) (node (node (lf 13959831688) (lf 565315) (lf 139104999932092) (lf 9224317890641246437426)) (node (lf 1324083581899038754) (lf 50033618231379) (lf 3424567) (lf 1324083581899038754)) (node (lf 11879686313) (lf 14832853197) (lf 783713199668355102) (lf 11879686313)) (node (lf 12416639145) (lf 69826572574799) (lf 9224254817156718952456) (lf 12416639145))) (node (node (lf 100615985504407) (lf 1468220762355195970) (lf 3187075) (lf 1720402)) (node (lf 97318121824393) (lf 14564368581) (lf 3195219) (lf 97318121824393)) (node (lf 133053390700723) (lf 14967038111) (lf 927837185984806947) (lf 133053390700723)) (node (lf 12819325107) (lf 132507124990128) (lf 9076680872263355498518) (lf 12819325107))) (node (node (lf 6107160605) (lf 119310502109321) (lf 3244303) (lf 6107160605)) (node (lf 128655344124076) (lf 118211661586583) (lf 3285391) (lf 128655344124076)) (node (lf 65424633159703) (lf 1990885) (lf 981902372551442467) (lf 65424633159703)) (node (lf 12685058205) (lf 69827109511255) (lf 97867541135396) (lf 12685058205))))))
set_option maxRecDepth 524288 in
private def p15678 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x162223c519088d1e9616383348f470f9c36746b581421ad23d0c1790d0100de23e8036854b0a941e3479f85a6092a3cec69d0f3712cc340448981260224244805c8f33028424d86a68e9b0fc43a6479787da1b3a27dc0dd003d0eb627d83ac849b0034126479581ba02da3c9c17702c2056a3acc0cf0eb11e461ca83828d3f1a7c130478f896a054a3c6c117017d1e2e1c383828f1305e434a478789a2092224ac4950d0a03023c2c46b01811e0e06e80c88f030f3422d477f808200fc0a2801e8efb023c0ff804c8ef70d240fc808e8ef30cf419b477787de1b023bac22701391dce08a850e8ee305dc065476f82f603023b6c17f01811dae15783e48ed305f40a9476783fa04dc11e4765886610bc1a087408ec70b4c1fd476182f61a023afc3890ea2051c12a875d856a0f920edc3ef02d6076a3adc14307c11d660b080b88e7305ec06080cf0e7202e23abc2e704bd1d5615782688ea70714076475187121bac0a38143016d1d3e160826f05ca09aa3a6c2dd05951d2e25984688e930fb416682cb05e21cf23a3c29b0e651d16218842f044a1c723a1c433085a07ec22147418402110a39fc1c3083106b61f682ca835306b411981a885b70b6c166473d86620ccc1ba473b8862110c118845a89f713ec1dd445f88be092239cc1610d011cde26d825e8e6b09dc12b473384e609a2053c0d3014d1cc6002846c8e5f0b4412c472d80e2007a395c1630d011ca613782d104ad1b8606e80b489ef13dc1bd469f8d3e0b0236fc00708d91b3623686cb896a1a020edc1db02b91a8e0b980ba8d330dfc05d468781b6069a28bc11f01b20322289c2af028e0f92053c005014d143e0bb80cc88ef0b94351402b8076000c2328477005514261f7819702bd141616982c08a0701c402544ff8712096227bc4e5058113b623084f304bd13ae0e286ca898f06fc370424d847e0932125c23f0495092611f8248814f027c053425f8482097a054c09f015100062638000896f131c25b4491898e1242243c4c7090d123e275848e895f140c25744bf8a1e12fa262c5170989123627f850488f713fc24644778a1211ea237c51308ed0dee27b837a86cf13b41b3400188de0002230c46100010b0612182c0858b090c16244fd81461a620a8c0a302a1030605080c0817f028405f426184820982266c1c50d99128e10186de845f08bc266850f09451326264822e854b0dec34384fc85430a941b682a08a370b7437343c787260f1a250c241094112a628d84a88943028425045a38126168a393c1770821142e27f850a8b470cbc2d1458d806200cc2c641538146054a12ec24104b91c961c7869c8a2b142427e446788ce145234ac0a30d2911ae000846b093d1bf605186fc8e470dec000846b09ed030e0ea811501851c860cb806c89af0904130800109ae144c23046b5893603021e3c445078d13e627c837a8d27028435a447f812600e4000869308fd1c7e0a080408e3b0d5c22d471b85660cfc1ba47198576010238bc347087d1c560e484188e270e1412a471186d20db4149470f862e0d6c15683748e1b0e541eb44a189420302385c25304ae0e14149470984ee0072383c27700351c160aa81e68e070e2412b44a58a061292261c4cd045d11ce23984c28977146c25d470180c201ea37fc38504b11bf60ea869488d311a4000414f8142053a346c07100d513be04f868c877713bc1bd43b787760df41db44d189d6134237dc3f107051ace06680fb02bd144605680e689c7000427184ff08d111d6288847489431284359825e8df30bfc13646f78686023a37ac21d01391bce0fc86f1843208f2377c6e706691bb61c480b88dcb0d5437486e48dd70ae41f246e9867a0cfc12c44cb899608ba372c2ad0dca0dd2373c2c905960fb419b46e584ea0a7a371c3eb02b91b8606281a2894f145c25346df869a023a36ec36b053d146628d851889131224240c51309011b6e11786db02c912e628b84b88db712e428b84ca8db3086410d80cc89c30224270848b8a12122a36bc1e103261b561f7815e8da70e2405d46d187ce0e0a367c39f07051b3605681fd02e91b2e0fe86c9827e08f2363c39707051b161a584428d8705c406d80b88d8305bc0ae46bf864201ea35ec32500f51aee10e80968d730e741c1444987360e0a1a8c35108911ade16e82cc89d3146c27444fb8a2213ea35ac49b017d13c6278837a890b13fc24244db89d6136a232c465000111b6000846b88da11aa238c47109411ace23884dc8d63024c0448039091211f6289847c88c70bfc03640c38142118c06146af89b613ac24f46ad87da0e0a34fc4d70a26137a267c24d08bf133c22f845d88ba0002345c0a10d3d0b0e12182c28157000434580aa8d4f028435344e589d6139227ac37b058613d4355c4ff09c5126e1bd849b0a2613c2354c4e509d612d2353c11701851a96050817b0d2b0dec34a81528d470a5c13644638936118c25881528d431a14258414f829e12c4231849b01811a7e0bd81528d3b13d41bd44938a22124a34dc6990d2a0dea34cc16302a111e628884788d2f0b74027469589ea12ce27f84b28d271424232469185ba0962347c511099d1a3605480010d17124c288845c89e7144c26b446788ce13cc1bd468985fe0b3a343c50909e51a16289849a8d07028406146818146053a33fc2630501) (q (ReplayFast.packedGroup 6 0x208e17982d7059520860f28812903f07940ae481d867a0dd23d0c1630f411ff63fe84f8882b0b940bb8415081d0f361e68412903701ec35e831b04c91afe02486bf009d1f2e27387ca8f3b028c3ce44f7848613da22fc23f08bd145628a80fe8d37027c34d4811870e204240cc0a3000107ee06e81fa8abf0e242af4731813e1cc21ecc12f07b11ff612087fc8da30e6c36844278732109a075c3f1059d03a6075823b01d11fb61ce87ec8f670d4c3d947bd87ce1ef2360c1230fb9131e1f886c088570884263422b843e10aa04dc22b01351f4612087d08f53073c3d4458b843e162a40bc3f102bd20561c4825490270fc40ae4811821602ea37ac0cb019a036c06c87e486770ac4020433986760da419c451580e21a3437a8064893b145424e480f87d6066c0ad43d987860f62215c42b06ae11622c9c30704d5109e08580fe879f01f42c943b18762109c1e7480d888a1012405c12301910eb61c883ac90130e7c2194807873e10c2402c3eb02bd200e0de81aa90031ff426e825c891707640ae42958ff60a52042c48b01091ffe1ce83d28393072420d47fd814200023fdc26b055a09b202cc09300b113863f4832f09c11fe624580888fef0cfc149469187121a423fac08102a11fce13b826a8493001c12447f185ae0bcc16444f5848613d23f7c1d102a11fb609183d2875b10dc1d6474b8e96054a214c42908b11fae0e281bd01951e9619e83530f491fa619782c48e3f006400f82bb0e3d0c4600f8019062e0aec1ba430d86220dac18647e7837e04e406280ec81370d9404d47d1847e1902031c3f100c6057c10ec6bb043a027417d87d080c70fc41118063013a1f461ac82ce8f970cbc16147c7863a0c54135475586720cdc1aa82f704d91c3e1b4837105450446088810f04791bae112835d0812116a2ebc2010e2d157e131870f04aa0d14381455784da0f4c1ea839b0f5d14fe293875507c514a6375875507c911d60b9823c802b11d400a44fb833a03321efc2e9058107ee0fd803d8382032a011c03d0fa2028c011810b0c69008e01187d1016e00f43e88387014618d20fdc0190e3213ea01ec557007a046c09087d10046048c1d083df03f608f407985288a4710f422183690682116c21944418d8608f214ac28504d507ee08483a1016e02d41c4820105220e92011c557007a048408d87d101b60314011823c829718dc14c862e81ef08ac1b2809c807b155c3e8878301ee0424083803d0192033406d823d044606740a580a30bad052e05187c70b6503f61a0844081ef1f442ab878301ee028c07f837d07320e7c1ce80b70176033406c83df007a03f431a83a50a460a54388814b013a14fa0a5c2230a7d03f6100843c81ef155c3e8814b06fa03dc05b80d90fa2052c1be80f70aae03f42af855b03f5157e0a580f706fa02ec3e8414b8aae1f440a5811b024203c4294823d004607d406280b48a531f442ab80db0a4b05c405a414b8fa2155c3e585570fa2052c06480d901ba00f20a5c0f50aae1f440a58387016e02ec06c81fb83ea08f410c80cc8297155c0a581fb01aa08f41ef821f0a2507ee2ab823907ca0f7c15787cf0a41052e07a85570fa2028c2928219029608f40fd8634829703640a54525819a155a290c5250a8614fc29045258abe149401985288abf00b429f855e8fcb048411e457982160e1c1da45678842108c2c245658ace1f942b283c50af11f961e083bf0abd162e1ab842b08ad159e2be858b0786159a3c0c2290f011f8e1b087c1844a115a38dc3cf07ae04f41f2470f8e1e0d6c381831506e916261a9871a8af7042c1c383b88ae30d7c3ba453f806200bc29f455b8176071405b452f82e2039405c452d862a0c3a011c7d10212008c35145238a4614bc1d3852c8a4f0ae41f143ab81ba14ea011c7d107120e1c11c80a30212155c1bc852707be0a4401e86350756008a2abc0a3014218522aac34506e914ee05b81fd017114de183806a8a6b0e1c1cc8109047202ec10087c083f7042407f81f503f602ec1d283890521149e06e80ca852b0e94388829507530aac15142958aae15e41d3857a85230a541b882908047008c1d4853b0a59008e2aa85350046148a1d4c3a90a6e008429343ab840e0e941a68294874b0e942b88555074e15ca1d2c3ab07520e942ae43ab8ab60eac2c447e1881a104c18c841a898712fc261424984e209223c0c3610f011f7e0e58064845f0be416741b985961de416740d58236051c0644011813e028400881b9045e03523eec39d07ad1f6e15e87d98292010238dc3170e351f5e1cc838280c7088c031835f01351f561ac809c8fa7088c1b182a10546026c156806304d51f4604f80a30bf91f3e1ce81230f9a0de4111809c8f9b0d8c1b283d683ef04fc0fb823c8a7714ec010855a8f97036c06447c984c60a7a3e3c093007614823e2c3f105951f0e1d983b504020d2c21f47c187720ecc15ac2b507c50de609180cc86ef0de41bb800308c11efe1af80988f7b112c205451387a20f5c28980c88f770fbc0ae47b987de056a3dbc0a102f21e123dac1c308351ece18a82c706151ec618083e9059507360e6841a8f5f0d74112840908ad1eb618b832500d51eae183826c8deb0d7c37a47a9864e106a23bc33f068a0b3201cc47d090200e423b805c8b3b024c0be859c8f4f033c05c4519890a) (ReplayFast.packedGroup 6 0x161429c834f087d04162b5809f0142008c051856d02b21b5403e85fb0a72074c0ff823d035e130c0c04057805a008c04f80a10462077c1138221024208a42b685470b0e01f429c86d5030a159c2fd4043808614ac098855901e600b2021c02d040a160409980f30ab100b62b1802d025e04b42c082050a5500b62b18105008614ac08c802c80a706bc01180a3014206040c1805700a60ff42bf8533039e160c200858706ba22320d8c20303fe03fc1c0815c830b0d3c04741198ac6041400880a101ee161c0c28119077a0f041e285810aee0abc42d4185804612b425484bf042606141118097013a08f402f819b06d607a429984c9037606dc2c187150ad1061625684bf042612bc28e80f70b0e15ac0c280990f7e0d8c2bf857708060f141a841858ad6028c0508051030206140d981b107fa160c29983270831084e01180a3014208cc0d7809700a2062444b4105842a084c2c380f70a8d010e02185630142041408c42058022223a021c0110086158a095c02307de0e7c0f2843301fe10c40ae815f040a06f4112823c820b158c00884a90a020cec0208577057a0a9c2c04043842e223c2c04011814204ac11c80110ac6010c295814902820e9c1e1854701ee161c10a81048787158c0508213020b041408c43a7808614ac0a485810022158c10bc3bd07820f0c2c3857705620d8415141058b02156404f84ab094e085c29c81f1020a00941d083a70ade1b142c242178ab2027c047834d069e16141d281f3020900b6016854683db06d426440438022158c01680430a8d04de0cb80c6808700442b18235013a0d8c0188576802308d4011811b023a04e409b8559112a02742a380110b0e116c22c83eb03ca15b410581ed02be066c0214011846a225408e8137027614ac09c8553013a151c2ac811b0046027c050821701f615b40f680430022203c3dd80b5004317e42fd84450bed004610b8011004214ca021c5530046027c05080430ad205bc04985cc808704ac04f80a3036a1b6a010c021008614e244bc1810ad5225609d852b026e0da42ac8239011e008429c489380e2019a1b2c36b01420d943e7835f0b0e15fc311873f87fa0ffc20185830e7e15aa448c02303be076406a84cf06f1223e15e8040911b077c0f284569117046c0644417844204f411e43238646105a441c35306e9162612b82590b120b322aac25704aa0c542aa48018442068a235c0a108d510961218424826b09044004011826a00420fdc23b03f50f661f4882a854f0a9c1ec44e38016220c16984e29107002c44144758f06048408d80f308e922260858387029f02ec0a780b6910f047411e48839106195242bc857085d22160a3852888fb0e7c23e4883847e206416988509103048c1ce83790f5e144a366c07b06de023a20ac0a30d990fe6169816307f20b0420a868090ff0e3c32b485f8116058402744d989b21374259873988e21ce2041c2e70105165e0b085968107020c16084df09ce1a1425b876102c2053442f408385ce020c345487d862a103a43dc3990be9136e17382c0848f136c27286a9048e0f7a43cc32f0cb921de1ae8452901b08fc406414f82c2033c0a74875837e0692285c3930a1511ae23586a6888321ac220487382f61a9a01cc09300711b7e11f86de8e9719d41c9867089d3028c3a542ef89d20bba438c5ef072617aa437c38f0cf11ab61cd86ac90db07543b4448581261214234408981260224234480d801611b2242c48500b9142e34e850b101921ae08486a290d30f9c1f5863a85eb002c17a486787de1122432c3ef0d9d0eae1d5878301ba1e5406580b9026e0884431c7eb0479217e3d380c08ecf1fac3b3449b8146126c42f4861843e116a42fc1790f3a1d64060485d86fe0c1c207485b86c60a8a366c1790d991d2e0bc874a90b309bc168824a90af0d0419a448f891e054a42ac30310a70a7413642a587260a92267c18704790bd611f84ce811311ec044427b85ea09ec135485189ce134c3a7824a909f05e4353484d8292051c00e409b86fe0df404d484b84821c8a3b5c1430ed521261bf837d0e8520ce4198389070a182a419c647070e180a350c6a102a5026e41986bb013610ca423c0570111211633483870c1118b622584328bff18b41c485fe899f0a2426744e3814609042714467828a0cea212c0a3065e07541c884670849210e00c8719003d138604984e088fb112c0918512806b11f401a448f8112123c25a4841896a0542292c0ed016911d629284750dc11256069849501511676176859c8dfb0e4437e483f848211b241ec0cd037e03223fcc1d10ff113860ea84e090770904000452581ca1492077c0c9019a06fc077483984e2097241bc2e904c1138e27183de8d530ba412f45a786d20dbc184459986aa1de2043c08b010d165e06780a88b231fac0ba4425886e10922c7c23d0442205a1e7c1690479020e35482c081030dfc41b407f80fe020c2c780810b31020e04183ce80ff16442d3807f0b2d20de17887c7059520d6038807300c2032c066813901dd1f7e0c687df019520ce1ac809890630df41ee811f07a51ed620987b508151e6e14d83db0aad125e054879b092d20be24c84b50ee31dc4054482d86fe103c206831b06ba0c223b8c0cf0ee21a02415c19902b520a60cb815a904f08fc04f84f9001a0002412c1630ec1))) (q (q (ReplayFast.packedGroup 6 0xf843888104818f0094011816f0046077c0ec823d00a6004405080c707e20472063c02303be076411e805300220ca4050815b023a028e16782fb05f206aa012c023004a041c084823d03be031c110816f0145031e01181df0022028407c813d016602b406386fb0239031e0c980c6827b204c0ac819302390096011802503b2035e0b5820901ae06c2012c011004602840a0802507320e1c0978143027a105c11e81df102e04720a1c02301fe077c11e8147016d05060118053047a064c37a402580220ca401180a1023a0fc4167805702620c541ba802505560adc1488389016e018c29080fb0272163a012c131011e028401286248263008c0088329014204741f882da804b028430f84370049047630d832f0c49015e1f882cc804b14f42b980250ab900861cc857a8023008c02b81d900221bdc08e802103ca008c0b78779009d04160508104825f0e1c1d9411d823a01f2034c7b10602066c407804700d10476010802300ae077c04e811d0046015c008822b0b1604a609181990199047602b80fb00ae04741ce889107a10476010802300ae07940ef81d9002203340c38337019208f4387812e805f0dbc19b40218046015c0f281df03b2004404f836906aa0d5c1ac835302520504098802d00421d5436087210066061c11e811b005e04742b287db0a4104762e8861305da1812010c05700220d541ab835906a604a40a0836d004607940ef81d903a2050c0a4823d023a00820a4c05700220d541ab8359025205040118131005a05dc0e8809f014206240c581c30b9a17e424480930aa20ffc2a5414382861f6429041318046015c0aa816900ae00441aa835706b20d4c0948141004607940ef81d903a208f40988149023a046c0104149818e050c0a485208287027c05083d50aca17da098c359027205140984141804605bc01181df03b200b407a80b5037e08f409c812f828a1482094c0110046015c0f2833880670fac0cc8412805f15142ba80330ac1008604f80a10bee008c08a8129027a04ec0a085cd025e00bc2be802107d6066c209402f813e02842fb8299005e17c429887ab004104be2a8812f0a85050604986b10aa204be1df85488233205c401881280fb027c05085f280af015c08c809f014217cc01180570242046c097823d030e01f2097c12f02da008a097c023025e04ce1f7848a825f008c4098339002104b60118167030e028a08cc02301ae05bc01140fd8eee008a010c09f0142008203ec16902b1015e008807d004603f402b839f01fe0464275809f014203242f94057804603f43ea812d00fa0ce440981bd00ae03fc0fe823d0282050c097813186aa1482097c02306720fc40dc81310f5e0f4202bc339013e02841cc839d01f2015c19b837106820cfc387812f0a4205143ec80c9074a21ea097c33706e20104098405780460fc41b6835506a60b2c2eb805706aa0db429081450fb203240974131866e1c3c29040fd80fa008c04f80a1025a064c2f9407d804604b407e822300f903f6011811902ce05ac21380a1047a041c07f837d073e0e7405b80fd028e03640978459066e0cfc3878104825f0284388835506ae041208cc8130f760ce203ec023025a109c08c807c825b205c0af83ef067101f611a8023044a01f4096833706da0d5402b412d87de1d943dd407d86d20dc403e83d7053e14a41e84119846a08c4213802301420e041cf839d01f2057c07e8225032604b419b8371067e1c3c08c412d81420db4388835502330f84082c3a50aca189a03ec3710e1e015e020852080a70364445404383d607b2016c3f102b50046011804300a601f4021802302de014c05180110046077c11e804300a600b407881670176008c1bf815a80a7004401682210046010c082823d0312014c02b410582d6035e07d80f3018b1a640ae40a382b2008a04ac02300fb07640b5815880af00b411080430022008c11e8167038615a42c183f50b0a015c0f288110879015e2a3856d00fa061429c40538442025a021c057005a0044011809f012a048c0298187033208f40ec856d0086055c100880708aa161c2b386108087008c0088057012a014c0c3823d005a03142a98199032e048c0218569036a025c01181d90ada07a405185470416132c262807d03ae14e420e820708aa159c2c34053812a015c021802d0022008c04f80a30ad604142a3820f02320764078823d0ab206bc02984c1097a129425c80d70ad207bc0b240d7835e027c05081c501ae154a08cc095020a151c02b80110ada008c0ac8119047a07fc03e8538820b015c0088023020a056408c816d047904660b48022820b008c02b856b005a048c008809f03b21aec2b8877501ee08f42bf836d06c6161c03583e30aee100c0e7858108220efc309409580ae00b40088129077a02542a381190ad6041411e85710eea03dc2bf83630b0e15dc108840304260d44239851e820b00b408285710afd0416011816d0209046602b802d002204a40168023012e1dd40cd8364820b00b4011809f0142122c1f5877501ee17e41b5873f0b0d025602b802d002204a41ce8023013e028404980950b9a04140c4823d03b215b403e853903fe080c10387bb02ba16142fd837f0842161c21b83c9076617d2082c02300ae010c01680110ad604140ec81e501e208f42ac81af00a612ec26481f303e2) (ReplayFast.packedGroup 6 0x100e19f83550669098614c839308060982236c7370a990c8613f87030642006a209c3d9033215421e5c3f1082500be1a9802f061d067e0cd83eb08da0f2c1c1418f833e063c11e455f87d20b3a071c0e3016915761cc8143097e15e22acc3ef103d155e038801a888f0fa43c8420d828e039a0c2c2070309010e1068447008515561f881970aa2056a184c36d06e60c22230c24308c1154e01685518a96205a2a6c2410429152e0fa86d90376218a0b6c16d0265152616782cd05b30bdc16c83748a8f0e240b781f702b5075e13581d704d115161f884848a870fb4242454180e2019229ec2570a730dfc1654533819e1bb2256c29d095912963f984a504d1004e237801286930d24171453182de1b8a10dc1e902de086c0ae815b0d7e014c379452b8f5220b210dc16f1051049e0938513044a03320f4c18703d1070e1b986dc806b00ec01a830a835f0fac08281af0332070c0af821b0199149e17e8429859e0b2c13687fb06aa0cf43e3837487970e04136841306c2087c1e584288a430e4c10a412d83ea04b228fc243061507de10c80bb017206fc0fb451d87120eaa22ac31f10f90926168845482af0a24124415582aa055c3a24195832a077c0ac451990d602e436480ba8a1709a41368275060a0dd2280c25504ae0aac0f744fb86c6019a0ffc26904d60aac2af408f89460d3405d81ff011d01d6135889300ce01d414242bb80e20aea0bac835009a012c3f581748577007c00c82bb050105d60ff817489f30dfc180840e89ef08e411d817489eb0bfc23944f189da17b417f865a89db0bf418085e289af1df4025447386fe11cc167406980c601a2265c519056d13260a381bf047913160fa82190e0912be18b8263095d130e0f08433044a057a260c1e3047912fe0a38526897b05740d244bb868a0acc1ba422f87d208ba10dc1f5043608f225cc0c901961bb40a082210ecd12be1568282895b0a6c1ba418383060272242c2dd0909080e038804904060282255c3930f3112a60b1860a81c3037c070823c894f0f9c1cd862c894b0d6c12a82ab0aa912861658599059d122611b81c5014112162c482ca88ff057c0ad86d903ea08f2239c26d06aa1fec16580811039064618f87a908360644035446d83362012087c10f028e0502234c0cf002511961c2825688c3100c41b445f871e085222ec39104290af617583ce826b09c409a40858126021415e445b801202aa22ac26f0e05050e0858142887b0fbc0f2815e8847079440b441f865e0f3a20cc2d10f89105e34186af04bd103612080bf0d0a0c2a1e7c243079d100e2798212879f0f3c162434f84820d3a200c2110d950ffe1cf80fb02461d121fac00501a613ba1f0c00304210f3e00084e68793033c13784a0878b0f9c1e043c3872a1e2a1e0c3970f150efe1088498802300443c243bb8022142a1d6c01110190e9e00887fc85eb004417a43a5802212121bdc011109502ae00880aa86cb004441d4351802220fa1a7c01109d90d1e00883ac86830044391433b802213d2193c0110e490c6600884f6854b0044152430b8022118216fc01108b90af60088464856f004423442af802213e2153c0110d39085e00883ba842b00441bd4213802213c2108c01108d900060088000841f004423f420b8022135a104c29904c1081600886de8113004404441f384e207c2015c011005507c6008845e83df0b7c170837483db0fac0ad41eb827e03b20f4c0db0195075e1ad830a83a71bb40fb80ba839f0d5c07541c3833206ea0dec43d08860cc41a380568377032c09c80cc836f0e5c3a241b5823e03240a3855683670f4414e84568363116c38e835d01d500ce1f5840d00660c640e441af87d620aa0c5c3170cfd062618a834706e9060e111806b01310606100843e82cb0aac147829106960eca0a4c8790ca5050e1c380b682830e2405b413d820e038c05b4131844621d204fc1c1013d04b60de86f082570e541ee87c2820b062c0b4815a81fb049c27d40d780e21c7a050c049009a0d24047409f86361c0204bc7f5058501f60928886804b190c197864c804707943bb40118022009401181e501fa01f2008c011004600941f781e5012e048408d823d030e057a008c023004a0fbc008832903ca201c100848a812f008c0088329004a0e7c0f2812b01fe04fc06440258142025c0668023012e027c0088025018a205c0ef81d9005a028408d83ce818f0e7406a83d0812f008c04f8011004a03141f88329059e1ebc050819700ae025c06385cf01261544211841f0a8215340ec8716818f027c0128610818b18441978606812f028401180c50326065c04b40c580460284062835f018e048408d809700d6032c0e5823d03b205b40ac40c7819a0282062c09d0eea13ec04c40a38fa60d8c3ba80cc814301f4012c025046e028c098808f0046059c00880a1023a00b40e080488147008c0b3812d01b603d405a40958c3e0a2430b40258046009405181d903be08f4029843f00220ca401180a1068e0252051c023014604240b580c48147008c01280110652028421f83470282025602b811c804b031c0128023012a014c0c9823d0212035a04ac0950de9009600880a1023a031c012836d00220ca401183f1059e205c1ad835d014608d41108427020a04f43ee875a827b02842b283d50c4104161b680ff073a)) (q (ReplayFast.packedGroup 6 0xe14363455780e21dfc2ab429b8df20bfc14d826b0d1a16de3d682848b4b040407f44bf83ea1a6a0dbc26f08d904663cb83ed0b0a06a40f2837f073e161425f8119036e08841d780fe897f07943cb839f07da16140408119024a12fc3cd873c8ae306a4298c79703ca078408c401183ea004226cc427098a02ea21bc07104060124026877b01fd01ae032857100d507fe0ff881487f700141a0434783ea0d1c21b82870e5e0fea183c3eb0a8e14c20dec1f50f6d067e18381bd033d020e1c484d9010509260b781950a31020e1c4808304921d5a191c3230b4910060fa8400828b155c3968145037e039a1e5c1f50d6908ae07587c5102e0f2c1ab822b08961de211dc89300e21a34111823a8aa30d64449454f83ea1e720edc1db047907de0b781f688d707d4235454b87e2161224dc1f5093507de01681f7102515260b784c7005a08640d5823703820282293c3e90a4d14f627a82ff07561a3444982230a5e069229cc375095a09e4134451b84fe17d218fc44b0f7a0c7c3da44598a96056a21dc6a1018110b63358407853219521dcc17b02f217b21cac1f50d250076140801c80cf060c033436186c2101a1aac2230fa90b360658121034d0b26085839483df0ac40f742c78ea22052139c21f08b109560ea815083eb17440fa85b7085a08fe16e825104a609dc11f82dd05ee0bfc129825904e6098c1bf85490c260dd2128c2dd0a720962121c3f1085109062398796847f0b5413a825283eb090c32f823f048207d41668255058e094412787c50c5e18142a1859906520cfc19b865d0cb60dac1ac81d50592178c44982828593024c0be848e858f0b3411f82ab85ba14f212ac2cd047e0dc41b6851a83eb08fc1558255056607d212ac23f051e0aac3df82c704aa15441b8843b0bce182c2a742ab847e09b430282dd067e0d54377428f8df20bfc135824f07720b2211fc23f0c5a0aac147462d8cfe08fc147c62d0486190c1a2828e8cff08fc31682410c820acc133462d84aa0a421a2c33f068a0b22313c3850a89181616e82c88a9f024c2a741f58ba215441278251062e1cd4131842d05ee0bfc0fa83748aa3154413485d08aa310b41ad86050aa211da302c35b06ea0bc42e8455186fe1402242c37d07021212257c2dd0aa10b362db842d05ba10b42e882f705fe0bc42a88605095e09cc1ba82cd03eb0d340fa42cd8ba2181421682f705e209cc1ba8551095e0bfc12c837f059a184e1a181f48c0b1744302842c8c1719bc21b86688c0b095c129837f08ee09a4155870a8aa309dc2fd873504a61c2c1bf8476885b090c32f42c78486197c2e882f105ee0b1c19883750e8e16da16dc39f100e154421642c787da0b6c1cf85d105ee0bf412a83ed0bee0b1c17883750b6e17ee139825305561cca2fcc669020618222fbc7430aa21cea043c087009d17d613e837486630fb416dc33105b5095612a85b7847e191212ac5d10b6e090c12a828d051617d41ba4255870a09642e8838504aa09cc12181ef0beb0bdc32f45f1851609f438945d1848219522e6c09300b516de18b831508ca08fc12187d105e2190a2dac10b0da516b61c28542859f0fb41ba873d05f60b3a2ccc3e90909029e00280a680ab16dc1c885b480270f3c02a80128b13005c26b412b82561d4a203c4070f8107d602785890095057e0af81f502b507c600581f08b1f002400185ac8b13071c40d40d981b2036c11e43df8d521ca41ef458786fa0fbc3b241e186fa0fbc0f08817102608943b2458589ea0bfc37c87970941160e3a5839110dd07f60ec81fc8b030df41e887ff08af0d8422b41fd83fa03fa071c10701c511fe1bf837d03b211fa2bfc11b0afb076411e40f186fe1e0c0b786e101e2057221ac4350ec515ee2bd872c88831d3c220457b84d2119c2ab457982c205dc01641bd833606f22bbc071014108ce0388557003e05140738233013904ee169823f027514de1b784d68477069411d8842837b14dc3d4885c836b074407f413b8002214200cc01f003204ec38c4133837a080409941b38f5e15da08fc37d047a06d408f80c9099206ca2bbc7e304d90aee41182ba877f0bf423940a7877e029a0ddc1970375153618d854c8aeb06fc0e2802c8ae70dfc0e081c702b511fe07f84eb02b90f9606a83e4820b077c082823c837706ec1bf847f0fd6056a1e6c0cd079a09b2267c133099e1ee22b7c27505e209aa2b6c7bf01320d8c136403d839600f22b5c32f0c7515a6066883d01de08d40d3456785ca016a2b2c4b10d01129e1bf837d094d12560bd849488b7040c22d44a790aa112c42b84a68ac70e2402381710d7a095a0f8c28903e1144618387ab112601c41b18182892b001424a440386b61f221dcc3550772100c19f86e6898705740fb81ec811f0e240474261848209820f9c00703e500d60018034806706640194395872a1b4a09fc13f0a210f8612083e0894b09dc25244bf87de130a25dc24108bd074e1c481d28883003412540c78236031a0c5c2ad03150ee618e84ba874f09041d343b780a611021cac14107121bfc40a85d7076e0ee41ca84be8abb157440a4227844e0884032435d86b60d741eb4367853219c201fc03f00350c4622587e082cb05941da403f86ea0c6c020803f028a0c4218cc2d106310bbe17783668ac30ac400e455186ba21822a6c33f1105) (ReplayFast.packedGroup 6 0xc2d444a3800616c20a7c14f05ba1a4425186970ac6012a166c003001616fa0fdc003001616f206ec0dd03f60b343c1451b8a4e141a286c0cf079508fe11f813287f3208421e81e502ce06ac110842686670fb4344833305fe019c165838707f201cc02381ea828306f40a0841483d702e40f580ba825f0e64085855d028604bc0a382b48a0f0fc40fb816f098e13d40ad8219035608dc2b9816f01410a1603383250286005c142414182c214ca095c10b070e16d4252812b028114163d3876c863f0bf418f44498882112417286f10bf61802224c4730d59028e25080a287170fc41d282e5085109960bf846a830f0fa41df86b882ab061c0c98449047a08040aa423f870e07da10dc053047a05ac0ec881281e303c410d41db8b060d020b6c38b10ce0fc435981870326090c178816d066208f425688308307145c0ed411f87e21acc293811e8233060c08c843c81471f1442c8264813b028c1b180fd0139023e1c484af0ade1b0c16e823f00f6023c02544f7824e0de4343880a85ab1ab43a3847305aa1d2226cc17d07490ffe0b183fe86970d2c23f43b589ea0eac37c82ff0ff60a3c1a5829508fe0ece1b582a2818f1be417f87fb018e0a8c1b1828f00e90d2e02983870732133c085853f07660ed41a58535087d133e1c3810b024613641bc431f87d20c7c165408186620202261c2430aa60b94244c177074901d63fd8074819313ac064431f87ce0c7a082c1d90209115e1f584c28397072c24442d9824215fa16ac2d505b1112636b84ce838b002c2c7413f838a04fa201c2ad080511060528042886b149c36340c790a609ac40580c7002e019a219c2110a41047e1ce811f07050f26339838f0ced0bee2e3838f0b890b3e17382e90bbd08ce10884b5104907d63b7864a820707d43b640438012040c021821d8bea170a081c0430205060e340853082070c2c2e1868501a603040bb843d0c65010e004804302060adc259821d03061e842f3421d86161a14198821d0caa0204335884f0bcd02061f68080843b0fe432a419186021ec40c887bc83070cc41cf83ed00e2208c11984d7059e03dc10e836d08661e940c141038c6600240818042846702f444983c904660bec28d43c984b602f4449854105760b94119817707910c4e16e84568103112404083ed06261122218c0e71085107611c84f70141040e410843d03ca0e7c185868502050fe61f683f8880b0b942fd43f98d120bfc038832d0666060a196c2ff11250c4e23982f70a7103462c388128087002402140ab909a14a2021c65f01a20c4c1b284e706a2010c319832d02c617e4055432d87ce141c25a85d107f21912021c41d0c6619b41a8850d096a127c1738397065a010a189c351093e0fbc1cf81e5087a0574081c17702c21a0c08a824c81a303441898669020602ac195c1630c650c4e33482a982060aa405540d181a210141c28313065510161f385d08657084425a8633104a19b2189c8670cd6182c23540d181a21912177c07d01fd09362d280aa81a3197c12682b70d560b7c34782d30881010e0bd88730ede1a2c3b0840501a2010a161c2d110bd0aa60b08558849b093432982b70d560b4c161424d8ca60ca415b86ab05be1a3c1088507096a0cb419584310c5e138c1698505104a1e7c12682a906260bba218c3ef073e07940ae843102c210d2378c17907490afe0058340802b005416f408785a20afc04346e382f61002370c1030155136e26d87290ead1b7e0b083f48dbb0bb42fd46db85a20bd2352c6a505851b660bb80108dab05ec23546cb82c6116a364c1f50f1917ee0bf83a488af17ec3a443c7822e0f1a077c4a50fe60e1444040d584ee1fcc13481d706b60dcc15140c7824603f407780d5018e115c3f646c788fe048c1c284a50ad10e5e17383ce83df0e5c162417584ee09a43f98071003605d418281ee8d8b0fb42c246bd80120d021cbc6ab054d03261cb83ef03ca10f436b87bb030e032235dc163000a1a64417421782c6085a27ec4fd0d6b084425a44eb833210f222cc3ef032e1164284447f873a202c1bc8123110a06cc1e8411f8326061c091880b08fe047a23bc1770d290ffe108882e81930ffc064842389d603fa1ffc11b07fe10e411e4217842e0a9c24984b30ee104ce1cf813310420554211431985460c642fd41b7866e11dc0db82528d6313cc10946af86ae1ed2354c21110811a9635582b683eb084424f40a783ea029a277c1f509dd116e0fa845a8a4307d4290445f83ea117a265c1f5099500d60fa8034895707d4255445d83ea1172042c1f5010902260fa8088882b07d420a46a183ea1e221ddc1f5077513a60fa84e8874b07d41d2469d83ea1bf2055c1f501551a6e0fa8818864f07d419342a583ea0a9234cc1f50e610c2e0fa830a85bf07d416f42b783ea0ada157c1f5055d0a9e0fa82a6842f07d410b421583ea0852109c1f5042508460fa8210800307d4000402b83ea00aa107c1f5041d1a560fa86948d2707d43524681877e1e5a1afc3290c090d060fa834084670514119428f851e08fa119c5410d1a0d7c11942f38cfe0fc416e86b70f8a00bc17982fb066e0dc423b834304a6140c141467f87e208fc16e86b708ee1f1417b833687f707d41fd462d870a1f5a309c3850f21182e0bb843c8beb058c1fac1f507e912560b184948ba3)))) (q (q (ReplayFast.packedGroup 6 0x192c2f6867b0146026c33b40a38c9600e413588530ff609bc142800b023e19ca04dc393057d010e02180bd0072014404d85270a91026e021805d013601ec0c3864b0c7219ec00582a48137010c05e80390a36017403d80430a4e19dc31c82170cf5017603d805d014601ec02e8043017a00e4340864b0bda19dc00583330422117c339405d87da01ec02180bd00720144049805d063e1ab41e185710232192c04d86730c720ee414882890b350176028807b008600e4340823f0c9618e433b83b900b9028e18f86c50bd901ee02180bd00720ff428380a3007201ec06e80f10c5218ec2ea82ff04d61fec429826f050a18d4005811f88ba0a243c340f1814601ec06e804307fa05ec07880391112044c17f853d00ea0a6c14a83550fe1044e2f783910bd103c6051803900f6010c06e817b0796033c0a180cf007219bc07882ff09ea01d414d80b710d602e4111810702e208f2078c17b0d3a17a206ec0a300861914319803901ba0dfc0058211082a127c0b0850481bb0e741c1800b080a11ca068c3910c8d01ee362807a81470ff402180bd0072141c3198043014603440bd8039018e0abc005869a81a318a432482db0c99031e444858280bb1a9c1d6849e8087010c13280c700ba00e4293834a80bb010c06382650072149c325867700ba00e4293867b072608541da80dd040a1722063c04305ee0902021c03907fa010c063854b01a2152401c83f107860ff423f40d1808600e406383f10786152c1fe886703c204640f48182818f010c063861d07fa0d2c01c40c78086187401c86c507da0f041cd83fd09ed010e1fe803901e2010a02ec1e90aa6064c10d40438072010c17f84f50c3a0eac02e4043814618741fe803901ba017417280430bcd0176089826c8087010c31486370c7616cc10285208087024c1fe817d09b2017400584810962010a051c3fd00721b1403d83f9007207a436b821a80f7179c12082e50c8a002c26c8632807300e4304403d85ca1d3201cc5270cda00f401c807b088219fa03dc039007a0a3c2f3807b02fe028c1728633012607541af848e814700242fd407b888219ba01cc609007a00e412d807b0a4e188c12184af09e2172400284c280f700e401e807b0cfe00f203dc3fd07e2174416a8132807318240b68039007a034403d828f086a187203dc03d0c6e188425786bb0b8d00e606880390c2a18941c980a280730ff401e80c7095e15a408a80390c7616cc34c852080730ef401c807b000a16aa01cc16300710346189803c8147075425f409d90ee073c229403d807a0274051827901a2047c2f9854b0b9e05fc299838a81a3152c2e780d1063e0eba051c0a302db149c336413180020612051c16d007a0274098823b001a152c30e85e7000217ec26982e5014508ee2a585d90c2e05fc004838a82db00f404e811f026311040b68131063e188a098c54b026105b60b68866813b00f42a5803d013a183411d82798a4e183a11dc5cf01a217cc0bf853308d5034629984c2813b00f404e80d10476003400084d304f2028c17bc2fd0cd9028e1f880a284f31104132c5270c4508ee293864a81a3027401e80d1001a04c411d82110a4219aa11dc6790bde0994312413187fa0462068c6490bb2185c22082790c99027601e825b0826090c04e84f10c960034261409d807a090c1f886b30dd605dc172809d001a0e942f583bb010217ba04ec64907761934040c79701920794068403d8c66020401e85cf0a4e183c362861103aa02742f9853304750276362861103aa1be4299809d08c605dc17b403d810204c401e833183aa13f211dc6b50d1500f60408131007a08ec198862502c6149c371867a86631b14251423b86f2202c0bb80cf02c6125a098c00d000a17642dc85110df208ec098418587220aba040c03d010206142f983310c2214cc1524331807a02040c285f3030e14cc22441858c060cc430881d50a6608440c284b50c1e054c17e83e902ee0f32198c6ad08e60efc172860f02fa002c1d24081807a0cc40408009054902060408211096a1e82198c03d072a149c0ea800904220cc43c74395807a02042938331042212d4395433182ee05f41bc862281030034002864d010216e2178c11707260e5216dc17b095506160ea8184854b075427440cd8726209a01ec0cd007a0a9429980cd007a0b6c17886210a4e19dc0bd81d505ef08443c742f187261a6c15742db8c4a19e429386d50cf50a9630a863b0c6e045c2938639054a09e414b86f90ba909e60bf84aa842f05e425540cd807a14cc066860d0bfa18441c985270c1e07540c285cf0df2027423b8462830b1ad43b440cd8a6600f41ff863b086618da03dc871042d010e325886d0c9900f6299803d0a4e010c30685fd0c1e1b542f940438086187201ec39f07da10a417b82f10b0a149c1988375007a135c3d982db0bee061421c8591009100f601e807b04f209a406685608a67002c00486028947173c02185d2841f0e943b9820e87f30fe409940f187e207dc0788506876705bc41043af8a960462103c00b0945044e3fd83b3052900e60be80390ac9033606f839f019a048407d878101c2202421782070f6610e43a0804e819b1b3c1cf80cd034e1bac11881e3085e03fc1d781128a6305ec196c3cb0eb2153a11dc09d065904c617f832d0d1a04c411d45298016) (q (ReplayFast.packedGroup 6 0x3c401a8033007a15541f8803902460e74030802f00a21f12030c03901d60d740ba40518942033201ec0f1046600ce0788035082603c401a8033007a15542f5403d81e200d4064803300c6020401e800d00a21c84172820909aa124c048405190e20dea01ec0f1006a0324019806301020fc401e811f032e20a4390881702be0b94030811703be082407084d5038a124c09b403d90e2176401e86b1041100ce01a80f100a2066411582f90332205c1ec84eb04e600ca028c03500720a8402880c901e2018c040810d05ca1f14075832900120274049808903a2204c2eb867b0cee0a642d084210b3d043600481ce80a30324028800d05da08ea028c0c905da0144086803501e2014404e803902920a8406480630126189c1b386710cea11142d04051819203c401a80510a6616b40994149806a032417680f10237002437085790749033619e833706ae1b02064c035018f00e432a4091801a0fc40cb87df026e0b6440b40818dae06c40404035806a197a028c2ed018d00d612080c9012200d4078811b0cf601442f6824b019a19da028c67b04b60144174830d04c219dc3e783390b45046e0788233023503260488035001a03c406481290276196a048c3fd006a0034078814904b60554119824b061a02420aac14907fa00d4006811b05ce107c0f7411b806a003407883ef073e10f40f2815d02aa058408d824c818f031c0784149806a003407880c90246092c0a485e304660e7409183fd03650526175850f0749032601a80f1001a05240df80c903050526006813a818f122421e4035806a190c12080350a66052401a80c7004a0e5c325410d8c92098432640c781e208cc07881e50a120b3c0b68648806b002401a865e80c3065c16c81c700d500d6078803500c20de440581af02460e74119819301c207640fe80ff02ba043428987c106c20db41f287ec80c3052407881af0436076c1c280c7047d00d607881af0292096c078803504960c34105824b04660d94273826300c1082e125823301230b9c09187cf072e082c19782970bde1fb404987db044500d60a4824301e2172412d823b05ca098c39080910cfa101c01a426385d217b2121c14905ce08ee0b6866a844716342ca41498012052210dc3ef0ba2086a0a4c2430ca608ec0788129048608ec11180f10292092e0cb83788293052432d82bd0bc5090e11d822301e204a4091839d0367202c1bc819303660f4426481d901fe043423f4241835e03c20dfc1bf0cb908fe33b84330cf508ee111866b06820e4c337422381e2088c119c6d70736048c0f2880b08461562111c22301e2190c22c85d909d6192c21e82eb0911088e07883ef0ba206bc10dc3ef03ca0e7c21e87450326148c10087ba818f000406342178c6a0e3c31b420f8c6e0e4c31d40c789ba031a0f7c16d0cf107a631d845d0c69078614c8838839f05b433b41bf886619620ddc3250505069e256850a831f00ec00a40f18c6603c4304418383060d020c3c36905ca019a0c2c663071e19820c1c87f0cb104de4148597026d01b60ce806c82ff09c42e1417d80021f2a08bc1370fbe0b6201bc117006d0356439849d01a905d602b852d01d505b614c820a823f06ec2a240df8602157a01bc003007600dc18540dd85ba1bfa06ac299078d031e27384da818b045420b40ab80060d0203fc2df069e1a3c1728419049500fe13b857b04ee00e43f9826906b6075c1b9831b06de00fa022c045023e01fc2fe8389094901fe022807f0c2a110431d811f008a03743f984a505ca0e143f4863509ca117203fc11f008a14742fe81750baa09dc134829704d60b94004820e808b011408f8277048a01fc25285930fe60e241c282e5018a031c419838f072218340558610818f110408980090de1031608f803900fe12943f9830305ca0e141c4827704d2037418c80ab0d7a03140f7407f808a047c06e84a507121fcc17286090882031c00484e7046601863f4867a808b047c0be80d5094a0e241c280450be61b2c30f405d82c61b82022c11f0fe60c0c17282770b2615b401c84a5070a0e2413480dd00c21c3c2c183a905460cd412982b110920b443848707089a0b0406f806f008e011402e84df03ba120403f816d071e12a20bec11f04ee037406a84a50b261fcc134838505ca0c0c18c80ab00c2189427085d282db17342f540d5823e187401c851d00c205d406a411f81ba047c314800b0275053e00887590801050627185e682630d24024412b810e0b1208fc0dd0c8a0b4c005869b10a102ae1bf837d007209ec253844b01f60f5c3da83d104c602aa08cc3910cdd03c600483fe81df14cc1a040dd8072197a063c0090d350186252838506fa09dc3a3826b01de0de4405812707ca11f40df8061034d028e25b873880c30de440587ed00c2119c201801a813701c420e84310396210a03dc5c70726172a02ec18f01c2032a021c6210726189201cc03900860a3c2f340398072010c1c485450072010c1c4805d0a4e01ec252809b0c7217241a586230006050204dc63300860174293803900f60d2c095828f071212940be814f0c4a16bc30f808f800604c203dc04300ba149c01c8389051e01ec33d86770c720e4c24d808f0c4501ee021805d007201ec0bf86330712031c24d407b8c3a00e4147808e80bb0c4c021c52700f6096c02184f100ba) (ReplayFast.packedGroup 6 0x2c08c838d0b06041403e80f100a206d408fc351096a05440f4411b873204660858143021b1f0c0a3875281e301f41ce81e7047a041c07f4051873a01f422880510ed60f42074c2d302f9035e00580d680c31b3435f402380460ecc01180c70c6601840118099014a002405e884500160eb414482f5097607cc168866b0b8606b407482e50de2179a074c37d07da00e415d8071032202bc05881cb01aa028411881a480c31e5c011c02300c103861038340807b0e1c01e406180c218ca06bc0930995018632f80610012191406b83b901c1035e1e2803c80c30184004864501ae19b40bd80e1911200f206bc3c50b2609bc06440cd80e204c4026408381062222030c0610cbd030e0e580ec80c3002403081410c8902462f5800b0d9101861cf8009017a024406683870216050c444855b017605dc0bd816101aa03b40308139096a1fbc2134091873e02f406683870216050c444855b0176033c0bb809102c20354061875281ab01c40358514819b026401ec03d0cd103260f88668818b21ac09e852f04790266004864481230f9c188408382f21792034c04f0092115417187a900e2169c207406183f60842025c00b029d006e24d85d880130024220801b0a860e24304401b8012110430480090132002400d804b02f601a4022838900c1012e025866c80c303842e1405780c2020200dc01b0ca9012e00483890f4500de06b80b680370354041838d0012110430480bd006e031400d83890a5e01a4048401b8012110430480690096018400d80570e050246435813d00fa08f40f1844f019a06a404840c5806e00242208609071214bc004886b027a032411e4037801211043048037018a19b201bc009088218241c4825b0da2170c21680370cd5020e04180d580121104304809980d218ca048c22d0f9a0262041c009088218241c4886b012214bc09e823d0192020a066c071044e10dc42184cd01fd006e1c4813d0b6a15742f88047049e010400d4083801211043048389010614c43324083810619b2064c1e3073e0e241f3844d101210bc374833508860dac1a985b51112072439340c58106197a061c139084e07440a884b1096a1a143c680c88123096c0864085819e0242034c3ef0199014603e83d68097061410b8083079100be1dc8888801300bc00482dd00721c0c028869105660a0c025853680b7170431780030d350146004802f07120b74381869105661664028806100af16240a1405185ba00e402b82ab04a20acc02840578e220a4c1b7834d0a060c3a028c2510fee1812025c2dd007206ec155825704a60dfc2a686b6805f002416e802f00ae1f141a982e50a8a0e14194848500721824179833706e20d0c19f829f0096094c037826f00a211b417280390cae046c276405180d20b942c181130e36024c204805b102e1fe4241402f8c12002416e8039005e018406e828b08ca0214028828306d61fc418b86ee810b002416e802f08ca037414580610072046405e81a90caa18cc0428375062e1b9a042c0850cda19bc06a866a810b0ee400482dd08ca09bc24280c30c0a0d64042867b0b3a17ba061c2e5018a0d72042c3850dca0d5c061870c805f0464017805101d202141c883fb0b8500be08c810f054e12cc078802f010a18cc1dc869c805f002401c810f042613cc16e811f06fe0b2c01786b6823f00e432a848505ba096412b826f04fa09fc12f825d05ca0a5c1a2860506ea0d5c38d842c8233002401c8599070a043c32a800905ba0fa416582f905ca06dc35b410f823219a2074c67b0b96125431d40858c6a171424a86728013002405e8085071221ac0a18061073216d408582c90516072c21f816f0f8604bc08787db00fa08f407684270642131410f841b06ea02741f983c2813b0d7420840858012029404e8668807f18bc0a584608013197c3378609001218cc0b1803f0caa17d42e180510bce05e43d0854f096212d41c884f309ca19a41c283de807f18cc022821c801319bc304803f0caa021433682e70012107a042c3eb0c5a00243348391074d00fe3378609017a021401f80e90b86034c0028339065e05f420f84ef05ca0fdc191826a810b0fac0cf862d0bce0024334832f02fa116c1618084822f19ec1c88672820b195c1c8865c81e318ec3d085ee819b05bc06640e18006053a066c54702b9028e0e581ea813b182404e80a30712041429780f110d603341c88117055e12dc070839d00fa0cb412a8177077205841018514822f0e441c48213054e13cc355862f0c72136c318410581e2045c06640f187120e840b780bb0dda033c3af81cb0a32077c0ac80f301f205dc11280c107a21a142c18212814702743048389017a03c41f986b90742160c051866e81e30e240b786ed039612940f5409d8c1203c43378105013a19aa082c38910d60e8408281178722043610a865507c2170a082c52f071204f411e839d00fa11441e8875d058d03c6304866f07121294183865f0722109405585b281c30e842c180cd01470e2404e82af0cee028c31b40cd8cf6199c32e80830c7503262e383e10cb102761c4832705e2123406780b9016e05840808346813700e40eb40918006063a044c3eb020901861c2806081031d1c28581a7053a09d42804061851a0b8412c40518066026a01ec2d305e900d616b84d68067182407880330252))) (q (q (ReplayFast.packedGroup 6 0xd40118009014a193441980650bb1006e00480350c52002c01a801b0046005c09e803900120e3400c801d021620443e1802107b6111c1408557005d006e157849b08e200242ec80170046002401b801b019e07d201ac633006a0e1c011810f057d00f61bf837d007201c404882bb0092013421b80e50ef6006c11384bd00d500d60058023002e04f401a82bf071a00f408588110f860084223802e807b008c08981790095007603c801c806b21ac0628017004602f40388037044e028400d80cf027e00d41c680ff0432145201ac3cb02f619b200ec36f0069006e06f87b1060215443bc400b8016008c01e801b070e007200dc03d002e00e40058387014a006c2ff403d80160e1c00b80390046002401e8105003205fc064403d807a05c411b8009055e121c050806f00e60004294817900b100f6011800b070e011400e80a50bfe01140058017070e00f2022c00b008a0e1c011810e808b002c011801706fe00241a082cd03aa1a4c34a81fb02ee05e42948823083613e2005c041001621ac01180bd008a083c0788235003a030c0a14045817a008c005800903d6046c3148017001600f601c801b855e016c10a84d10b66055c31a400b808202f4011800b001207ac0b0811b0032006a005c041017a21ac01181eb02c200f41c6800b0232160c078823501da02dc02886e3022d00f605e81eb02c2006e01180090079001e0038134802f008c00480bd00be006c1bf809d002e05bc0ae815b01c601dc0ef80890355005e0048023002e006c02f809d070e011431586510c9e176c032c39103aa1a82022c009002e18a400d805f008a00240118017013a0e1c0328019004a085427282c505d2190200dc05f002e008c00480c5003605bc0ef80bb0172056408580cf02ee00641e5401b8012005c3218017001218a40118009002e017c297813d018a21ac00d810b0732050c05d80cf0f86008403e842703a2086428a80690bb1006e0118009002e006400b805f00460024012821500360cec272807105a20b140c384d68037002400d405f802e008c004805f02de028c1bf838702ba056c0ef81d902ee02840e0823d020e02d400c850c80bf005c011800900be0e1c03a86510b76023c327407580be0e1c0118009002e18a400c8025055e085401e8341067612442728161059a0b140ea808680cb177421285e080bf21ac0118009002e017c31586510b7600ec00181d506161aa42378161014202e4037846880bf017c1c68009002e008c05e8019021602b202fc00901c2002400b8023004a008c00482af042a0cb401e833b092213940b0814d025500f61578341096e0954166401981a2193200bc023001202f400b816f00be038c03b801906fe05740ad81df011202740d54019802e017c0b78077004621ac06280bb0172092405081df0216033c037815902ee0f2c06b8112802f005c011803d00be005c01180c5027a0064085839901761f0c0108125084e086406a8631002e020a00cc023002e017c15f801910d6012c0bc817b0226045c032857680bf008c00b805f007b0e1c01e405f804602f40578017004600f615f86610722199a00cc63f072218f200bc009003200f40b7805f01c601dc00b837f02ba077c2be401782de01dc22b886b017209240508079002e026a02fc16f01460dfc0ae815b03b202840e0809f00c2017c03a40a382de21ac020824900c100f601e8019008a008c05e886b0082028c030811b001608441a080230226138c0f440a38032011401180bd014602be0858399015b050c0868810814700640058041068221ac02280230012160c35c80f107e61eac2c981a1055a16da034c1790875006600c816f004601a41bf838702ba056c0ef81d902ee02842b9823d020e038c05a80610fce033c264819b0b0202362c183ca80d300640b7802310d602ec05c8041020e042c067823d0492077c0ac817700d204141e5406981820f2c24f86850226091c28f406180c20282020c171039602e200cc03d003100fe1d684b4803b18d41c8863a8033006401183f307060e3415f40198146008c00480bd007e0dfc04e8019003a03cc05a842b0a5601a402680a1011a1154171401d80ee038c1bf837d015a08c405080790a561ea410c822501fe102c057830900820072056c0e3047a068c084806903f203fa03bc23700ee028200cc37f06fa05c40b980b1016602b407f8019100214aa056c4c5015a079a04ec37d00e2024402680cd086e0c541b5877511250246038837d016202cc00c8515098a03fa01fc0a3004621ac062852f012202e405d80cf021601442bb8583007d0246051852f018a04f40118065012204941148221025203cc04e80f780421f0a04ec583057d024609e809101ee042c0a187c3084e131410f80210e1a0f6c0e1829f039a0272010c3e3056a0dc40c0802081ef0afc2c18113020a11441eb82e9052e0b4c34f4091871a0e7407c80b7019e00fe048849b007d02b610f87e080cb14bc06280710342019411380f7006e02b428a812987021f8208fc36b06a61aba051c023017a047c0518387057e160c098812901e208d40288524826308dc05087a900e6070441641298472042429240a3823e02f405180b8823f008c0b0817102e604a41be838701660afc2c1810500fa03fc0e8800b023d04a60b9817102c2008c05e82bf071a) (ReplayFast.packedGroup 5 0x18740198015070a006400b401f8246109a00bc017002a007c145800d001e050c09785b50bae080438180d9050606743d64017801200541c2801f051a0a2c0408035002e00c42f98703025e16d401380470312019a018c1ff0065005e01a8015003e0a34145826f04ea0dd41828031006612e413683630b6a00543f5806d002d00c62f98015001a02140a14027860a1c2c133804709f5007e00a838504b2007c00482d1006200cc2f98027001a001430d811d0d4900c600f82c90029009e06e8014803f007c00a83850c261c4c18e8031002a1c4c006800f004e0a0a018c015071a0ae415683b0804f00541c28056803f0024017855d0029006607e8019046e005c29d401b82d208dc03980a08033145c07e823d031a03f406c80ca802f0e1c0224015821e0e3400b801f0032003401d8003002a043c00b801f0036185430f82df08f2009c08083a30052022c01586d3009e1b6c30b402b871a05840b881730d5201f40da402780060b7c23c8211096a1a6c273803b0056009c1438095006213fc0b082d105ba025c30d4031850e025440a86ed04de021200fc66b071e19a200cc12300a620f4093804b047a042407f40178066005400c8615002e187a00cc00d0066005430f85f3000a0aa40874017801a00cc00a85f3000a017200ac03d021d001e069800504e2001c00a8031081900362e1800d0c660064026803f002e0cc43044017801214ca006c03f0c12014400c805501320034122806307e200dc06380490bce024c36e830b004201fc3368481019e09bc00b801f037201bc2b340558cbe00fc0268019001214cc0748644809b00dc337403f8016006630e80370066006408583870f2a133c0264019871a00cc01b858302461e0c405812706f220f406c8177021203fc0e884c503b2074c02a8019007e054a028c0370cde0e4c335404d80f600de026803700161872026c03708ea013406d814310160bea026c037071a11d4029804b009a03fc213810905f6049c11e404d80a60484091823d0a6a0bea025c1dd098100de01b802e80930fc401c800b017a0aec44985410aea039c1068139028a1ebc0c583d4808b036408886a2807b002c01bc4410c1100d6052802f80661872016c009001603ba011c00b0c110086008879309dd007600283f50af2004200dc3ef073e006c0f2886502ba059c05982ee803705ac2454017823e08ba005c0170016131c0b7802d0432006c07180770af9006e00b800b098e05bc016821902ee07dc1c3837d07e2008c0ec80a10382027c11e806101d6041c0cd858b016a128407d80cf07ae0232005c009006a18a405e80090046005c005801b007a)) (q (ReplayFast.packedGroup 4 0x5c16f84790002139c10884b5001e16d42ae81610ac60a1c146854309ae186c168803b012e00a2008c0150066042c1c3800d0176156c009800303a20042009c053003e109c29a87e4802305840198053025a012c1bc86a9041d0026052800780661874002c009001a008c0028017000e004c00885e3007204ec2f24011801a008c00280d3037a0e3410281030022029c15b849f020211ec05f811501fe074400d8019108e0f3a00dc01b0c5e00e4318401b804600341fa8161000a034c0088177003a07b43324019801a008c0698441000a0cbc2b5867b10d20082009c007001a008c0698441000a005c32085d90072190c012801106ee00ec0094007801a008c0698005002e001c2ec81bd0c521b7401083eb0c95001e00680070045002e30d800b0882181a00bc01b0032009c0068031001e005c00581c501a6126419580a880630034007801700160714108401b8032003401380d3001e005c00581c50db2009c00c800d0dbe00c400b8015071a06540ad815906fe076400d807d047a03d41ee816507a500c600c8027001a034c007801700160714364866a804f008c00cc61d002a00c41c6801900660104029810b004e03dc05d4031870e00ca00cc0190065005e004861d002a005c1c280330082009e02983b70096048421340178012) (ReplayFast.packedGroup 2 0x1000a000c2e14005805e11d430e4001800200b2001c0ab000300040038015001a003c1c380a28003002400880050be61854006801502160004001802b102100060068017000a174c001830b09e6188402180010c2e138c005803903c21862000c015000a010c00683870006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15678 : (runProg 6 (evenMask 217) (s15678,get4 s15678 0) p15678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h52 h57 h69 h74 h85 h115 h116 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6605 u37 37) u52 52) u101 101) u116 116)
  have u80 := (R (R (R (R Z6606 u37 37) u52 52) u101 101) u116 116)
  have u64 := (R (R (R (R Z6607 u37 37) u52 52) u101 101) u116 116)
  have u128 := (R (R (R (R Z6608 u37 37) u52 52) u101 101) u116 116)
  have u6 := (R (R (R (R (R Z7010 u37 37) u52 52) u70 70) u101 101) u116 116)
  have u7 := (R (R (R (R (R Z7146 u37 37) u52 52) u71 71) u101 101) u116 116)
  have u13 := (R (R (R (R (R Z7462 u37 37) u52 52) u77 77) u101 101) u116 116)
  have u58 := (R (R (R (R (R Z7805 u37 37) u52 52) u101 101) u116 116) u122 122)
  have good : Claims4 f s15678 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u96 Z1558 96),Z3006,Z7520⟩,⟨(R u13 Z628 13),(R Z1865 u116 116),Z3424,(R u13 Z628 13)⟩,⟨Z1095,Z2231,Z3826,Z1095⟩,⟨Z1381,(R u113 Z2515 113),Z4693,Z1381⟩⟩,⟨⟨(R u6 Z261 6),(R u96 Z1603 96),Z3109,(R (R Z7608 u37 37) u101 101)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z2026 u71 71) u101 101),Z3506,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u85 Z1185 85),(R u112 Z2281 112),Z3981,(R u85 Z1185 85)⟩,⟨Z1405,Z2734,Z5291,Z1405⟩⟩,⟨⟨(R (R (R Z403 u70 70) u71 71) u80 80),(R u49 (R u1 Z1675 1) 49),(R Z3208 u128 128),(R (R Z7733 u37 37) u101 101)⟩,⟨(R (R Z960 u3 3) u51 51),(R (R Z2107 u9 9) u57 57),Z3577,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1241 96),(R u112 Z2377 112),Z4209,(R u96 Z1241 96)⟩,⟨(R u96 Z1445 96),Z2796,(R (R Z6848 u37 37) u101 101),(R u96 Z1445 96)⟩⟩,⟨⟨Z548,(R (R Z1791 u3 3) u51 51),Z3319,(R (R Z7798 u37 37) u101 101)⟩,⟨Z1023,(R u74 Z2180 74),Z3701,Z1023⟩,⟨Z1307,(R u112 Z2435 112),Z4397,Z1307⟩,⟨Z1505,(R Z2890 u128 128),Z7361,Z1505⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1570,Z3044,(R (R (R (R Z7540 u37 37) u52 52) u101 101) u116 116)⟩,⟨(R u13 (R (R Z644 u5 5) u9 9) 13),(R u6 Z1943 6),Z3443,(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u85 Z1126 85),Z2237,Z3854,(R u85 Z1126 85)⟩,⟨Z1389,(R u113 Z2558 113),Z4713,Z1389⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),(R u96 Z1607 96),Z3146,(R (R Z7689 u37 37) u101 101)⟩,⟨(R Z907 u50 50),(R u48 Z2041 48),Z3536,(R Z907 u50 50)⟩,⟨(R Z1199 u71 71),Z2295,Z4017,(R Z1199 u71 71)⟩,⟨Z1410,Z2750,Z6769,Z1410⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z1735 u50 50),(R Z3236 u64 64),(R (R Z7744 u37 37) u101 101)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z2131 u73 73) u97 97),Z3614,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1247 96),(R u112 Z2387 112),Z4237,(R u96 Z1247 96)⟩,⟨(R u96 Z1452 96),Z2822,(R (R Z6861 u37 37) u101 101),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z561 u73 73),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3323,(R (R (R (R Z7803 u37 37) u52 52) u101 101) u116 116)⟩,⟨(R Z1038 u116 116),Z2204,Z3716,(R Z1038 u116 116)⟩,⟨(R u74 Z1336 74),(R u112 Z2472 112),Z4449,(R u74 Z1336 74)⟩,⟨Z1519,(R u113 Z2933 113),(R (R Z7372 u37 37) u101 101),Z1519⟩⟩⟩,⟨⟨⟨Z158,(R u32 Z1579 32),(R Z3050 u115 115),(R (R Z7545 u37 37) u101 101)⟩,⟨Z724,(R (R Z1973 u70 70) u101 101),Z3449,Z724⟩,⟨Z1139,Z2241,Z3866,Z1139⟩,⟨Z1396,(R u49 Z2686 49),Z5116,Z1396⟩⟩,⟨⟨(R u7 Z310 7),(R u96 Z1643 96),Z3156,(R (R Z7705 u37 37) u101 101)⟩,⟨Z924,(R u112 Z2065 112),Z3555,Z924⟩,⟨(R u32 Z1215 32),Z2327,Z4045,(R u32 Z1215 32)⟩,⟨(R u32 Z1419 32),Z2781,Z6829,(R u32 Z1419 32)⟩⟩,⟨⟨Z512,Z1750,Z3255,Z7753⟩,⟨Z990,Z2136,Z3639,Z990⟩,⟨(R (R Z1279 u9 9) u57 57),(R u48 Z2409 48),Z4249,(R (R Z1279 u9 9) u57 57)⟩,⟨Z1466,(R Z2835 u115 115),Z7316,Z1466⟩⟩,⟨⟨(R u74 Z593 74),Z1822,Z3328,(R (R Z7808 u37 37) u101 101)⟩,⟨(R u85 Z1070 85),Z2217,Z3767,(R u85 Z1070 85)⟩,⟨(R u74 Z1347 74),(R u112 Z2478 112),Z4605,(R u74 Z1347 74)⟩,⟨(R u32 Z1533 32),(R u113 Z2939 113),Z7492,(R u32 Z1533 32)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u96 Z1599 96),(R (R Z3101 u122 122) u128 128),(R (R Z7597 u37 37) u101 101)⟩,⟨(R (R (R Z772 u71 71) u77 77) u80 80),(R u7 Z1996 7),Z3495,(R (R (R Z772 u71 71) u77 77) u80 80)⟩,⟨(R Z1170 u21 21),(R u112 Z2274 112),Z3880,(R Z1170 u21 21)⟩,⟨Z1401,(R u113 (R u85 Z2714 85) 113),Z5242,Z1401⟩⟩,⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),(R u96 Z1649 96),Z3193,(R (R Z7710 u37 37) u101 101)⟩,⟨(R (R Z933 u66 66) u81 81),(R u112 Z2073 112),Z3564,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1232 96),(R (R Z2346 u77 77) u101 101),Z4169,(R u96 Z1232 96)⟩,⟨(R u32 Z1430 32),Z2785,(R (R Z6840 u37 37) u101 101),(R u32 Z1430 32)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z1763 u66 66) u97 97),(R Z3261 u128 128),(R (R Z7772 u37 37) u101 101)⟩,⟨Z1016,Z2167,Z3647,Z1016⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2431 112),Z4349,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u85 Z1497 85),(R (R Z2865 u52 52) u64 64),(R (R Z7354 u37 37) u101 101),(R u85 Z1497 85)⟩⟩,⟨⟨(R u74 Z606 74),Z1851,Z3372,(R (R Z7814 u37 37) u101 101)⟩,⟨(R u85 (R u69 Z1078 69) 85),Z2227,Z3774,(R u85 (R u69 Z1078 69) 85)⟩,⟨Z1374,(R u49 Z2501 49),Z4633,Z1374⟩,⟨(R u96 Z1548 96),(R u58 (R (R Z2970 u50 50) u57 57) 58),Z7499,(R u96 Z1548 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1559 96),Z3018,(R (R Z7523 u37 37) u101 101)⟩,⟨(R u13 Z634 13),(R Z1869 u116 116),Z3425,(R u13 Z634 13)⟩,⟨(R u6 Z1114 6),Z2232,Z3830,(R u6 Z1114 6)⟩,⟨Z1382,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z4697,Z1382⟩⟩,⟨⟨(R u6 Z262 6),(R u96 Z1604 96),Z3121,(R (R Z7610 u37 37) u101 101)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z2027 u71 71) u101 101),Z3510,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u85 Z1187 85),(R u112 Z2285 112),Z3989,(R u85 Z1187 85)⟩,⟨Z1407,Z2744,Z5298,Z1407⟩⟩,⟨⟨(R u74 Z497 74),(R u49 (R u1 Z1679 1) 49),(R (R Z3210 u122 122) u128 128),(R (R Z7741 u37 37) u101 101)⟩,⟨(R (R Z962 u3 3) u51 51),(R (R Z2108 u9 9) u57 57),Z3579,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1242 96),(R u112 Z2378 112),Z4221,(R u96 Z1242 96)⟩,⟨(R u96 Z1446 96),Z2797,(R (R (R (R Z6857 u37 37) u52 52) u101 101) u116 116),(R u96 Z1446 96)⟩⟩,⟨⟨Z557,Z1796,Z3320,(R (R Z7799 u37 37) u101 101)⟩,⟨Z1027,(R Z2183 u122 122),Z3703,Z1027⟩,⟨(R u58 Z1316 58),(R u112 Z2436 112),Z4401,(R u58 Z1316 58)⟩,⟨(R u85 Z1507 85),(R (R Z2891 u116 116) u128 128),(R (R Z7362 u37 37) u101 101),(R u85 Z1507 85)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1575 32),(R Z3046 u115 115),(R (R Z7541 u37 37) u101 101)⟩,⟨Z671,Z1962,Z3445,Z671⟩,⟨(R u85 Z1128 85),Z2238,Z3855,(R u85 Z1128 85)⟩,⟨Z1390,(R (R Z2574 u116 116) u122 122),Z4717,Z1390⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),(R u96 Z1608 96),Z3147,Z7690⟩,⟨(R Z908 u50 50),(R u112 Z2058 112),Z3538,(R Z908 u50 50)⟩,⟨Z1201,(R u13 Z2302 13),Z4029,Z1201⟩,⟨Z1411,Z2754,(R (R Z6771 u37 37) u101 101),Z1411⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z1736 u50 50),Z3248,(R (R Z7746 u37 37) u101 101)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z2133 u73 73) u97 97),Z3615,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1250,(R u112 Z2388 112),Z4241,Z1250⟩,⟨(R u96 Z1456 96),Z2827,(R (R Z6862 u37 37) u101 101),(R u96 Z1456 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z1815 u67 67) u97 97) u115 115),Z3325,(R (R (R (R Z7804 u37 37) u52 52) u101 101) u116 116)⟩,⟨(R Z1039 u116 116),Z2205,Z3756,(R Z1039 u116 116)⟩,⟨Z1338,(R u112 Z2473 112),Z4493,Z1338⟩,⟨(R u32 Z1520 32),(R u113 Z2934 113),(R (R Z7373 u37 37) u101 101),(R u32 Z1520 32)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R u32 Z1580 32),(R Z3051 u115 115),Z7562⟩,⟨(R u13 (R u7 Z735 7) 13),(R (R Z1974 u70 70) u101 101),Z3488,(R u13 (R u7 Z735 7) 13)⟩,⟨(R Z1147 u70 70),(R u48 Z2247 48),Z3868,(R Z1147 u70 70)⟩,⟨Z1397,(R u49 Z2692 49),Z5122,Z1397⟩⟩,⟨⟨(R u7 Z320 7),(R u96 Z1644 96),Z3157,(R (R (R (R Z7706 u37 37) u52 52) u101 101) u116 116)⟩,⟨Z927,(R u112 Z2067 112),Z3559,Z927⟩,⟨(R u32 Z1216 32),Z2333,Z4101,(R u32 Z1216 32)⟩,⟨(R u32 Z1420 32),Z2782,(R (R Z6831 u37 37) u101 101),(R u32 Z1420 32)⟩⟩,⟨⟨Z518,(R (R Z1760 u66 66) u97 97),(R Z3258 u128 128),(R (R Z7769 u37 37) u101 101)⟩,⟨Z992,(R u58 Z2144 58),Z3641,Z992⟩,⟨(R (R Z1280 u9 9) u57 57),(R u112 Z2428 112),Z4293,(R (R Z1280 u9 9) u57 57)⟩,⟨(R u13 Z1476 13),(R Z2836 u115 115),(R (R Z7324 u37 37) u101 101),(R u13 Z1476 13)⟩⟩,⟨⟨(R u74 Z594 74),Z1845,Z3339,(R (R Z7810 u37 37) u101 101)⟩,⟨(R u85 (R u69 Z1071 69) 85),Z2219,Z3769,(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u74 Z1350 74),(R u112 Z2481 112),Z4613,(R u74 Z1350 74)⟩,⟨(R u32 Z1534 32),(R Z2942 u122 122),(R (R Z7493 u37 37) u101 101),(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1600 96),(R (R (R Z3104 u116 116) u122 122) u128 128),(R (R Z7605 u37 37) u101 101)⟩,⟨(R (R Z773 u77 77) u80 80),Z2009,Z3500,(R (R Z773 u77 77) u80 80)⟩,⟨(R u85 Z1175 85),(R u112 Z2275 112),Z3881,(R u85 Z1175 85)⟩,⟨Z1402,(R u113 Z2718 113),Z5249,Z1402⟩⟩,⟨⟨(R u7 (R u6 Z354 6) 7),(R u96 Z1652 96),(R (R Z3205 u122 122) u128 128),(R (R Z7711 u37 37) u101 101)⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2074 112),Z3572,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1235 96),(R (R Z2347 u77 77) u101 101),Z4173,(R u96 Z1235 96)⟩,⟨(R u32 Z1432 32),Z2786,Z6841,(R u32 Z1432 32)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z1765,(R Z3262 u128 128),(R (R Z7774 u37 37) u101 101)⟩,⟨Z1017,(R u74 Z2169 74),Z3649,Z1017⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2432 112),Z4353,(R (R Z1304 u73 73) u81 81)⟩,⟨Z1499,Z2869,Z7355,Z1499⟩⟩,⟨⟨(R Z616 u80 80),Z1853,Z3375,(R (R Z7817 u37 37) u101 101)⟩,⟨(R u85 (R u69 Z1082 69) 85),Z2228,Z3810,(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1375,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4641,Z1375⟩,⟨(R u96 Z1549 96),(R u58 (R (R Z2971 u50 50) u57 57) 58),Z7500,(R u96 Z1549 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u96 Z1560 96),(R (R Z3025 u51 51) u57 57),Z7535⟩,⟨(R u13 (R (R Z640 u5 5) u9 9) 13),(R Z1870 u116 116),Z3427,(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R Z1117 u21 21),Z2233,Z3847,(R Z1117 u21 21)⟩,⟨Z1386,(R u113 Z2554 113),Z4701,Z1386⟩⟩,⟨⟨(R u6 Z267 6),(R u96 Z1605 96),(R Z3130 u57 57),(R (R Z7611 u37 37) u101 101)⟩,⟨Z883,(R (R Z2029 u71 71) u101 101),Z3512,Z883⟩,⟨(R u85 Z1189 85),(R u112 Z2286 112),Z3993,(R u85 Z1189 85)⟩,⟨Z1408,Z2748,Z5409,Z1408⟩⟩,⟨⟨(R u74 Z498 74),Z1712,Z3222,(R (R (R (R Z7742 u37 37) u52 52) u101 101) u116 116)⟩,⟨Z967,(R (R Z2109 u9 9) u57 57),Z3591,Z967⟩,⟨(R u96 Z1244 96),(R u112 Z2385 112),Z4229,(R u96 Z1244 96)⟩,⟨(R u96 Z1450 96),Z2807,(R (R Z6858 u37 37) u101 101),(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z1812 u97 97) u115 115),Z3321,(R (R Z7801 u37 37) u101 101)⟩,⟨Z1029,Z2189,Z3704,Z1029⟩,⟨(R Z1328 u10 10),(R u112 Z2437 112),Z4405,(R Z1328 u10 10)⟩,⟨(R u85 Z1510 85),(R (R Z2892 u116 116) u128 128),(R (R Z7370 u37 37) u101 101),(R u85 Z1510 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1576 32),(R Z3047 u115 115),(R (R Z7542 u37 37) u101 101)⟩,⟨(R u74 Z716 74),Z1967,Z3446,(R u74 Z716 74)⟩,⟨(R u85 Z1130 85),Z2239,Z3856,(R u85 Z1130 85)⟩,⟨Z1394,Z2681,Z4778,Z1394⟩⟩,⟨⟨(R u7 Z308 7),Z1624,Z3152,(R (R Z7691 u52 52) u116 116)⟩,⟨Z920,(R u112 Z2061 112),Z3539,Z920⟩,⟨(R u32 Z1209 32),(R u13 Z2308 13),Z4033,(R u32 Z1209 32)⟩,⟨Z1412,(R Z2759 u50 50),Z6796,Z1412⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z1737 u50 50),Z3250,(R (R Z7747 u37 37) u101 101)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z2134 u73 73) u97 97),Z3616,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1255,(R u112 Z2389 112),Z4245,Z1255⟩,⟨(R u96 Z1457 96),Z2833,Z7307,(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3326,(R (R (R (R Z7806 u37 37) u52 52) u101 101) u116 116)⟩,⟨(R Z1040 u116 116),Z2209,Z3758,(R Z1040 u116 116)⟩,⟨(R u74 Z1339 74),(R u112 Z2474 112),Z4533,(R u74 Z1339 74)⟩,⟨(R u32 Z1521 32),(R u113 Z2936 113),(R (R Z7375 u37 37) u101 101),(R u32 Z1521 32)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u32 Z1581 32),Z3052,(R (R Z7580 u37 37) u101 101)⟩,⟨(R u13 (R u7 Z738 7) 13),(R (R Z1975 u70 70) u101 101),Z3489,(R u13 (R u7 Z738 7) 13)⟩,⟨Z1148,(R u112 Z2269 112),Z3869,Z1148⟩,⟨Z1398,(R u113 Z2708 113),Z5229,Z1398⟩⟩,⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),(R u96 Z1645 96),Z3158,(R (R Z7707 u37 37) u101 101)⟩,⟨(R (R Z930 u66 66) u81 81),(R u112 Z2070 112),Z3560,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1218 32),(R (R Z2343 u77 77) u101 101),Z4129,(R u32 Z1218 32)⟩,⟨(R u32 Z1424 32),Z2783,Z6834,(R u32 Z1424 32)⟩⟩,⟨⟨Z522,(R (R Z1761 u66 66) u97 97),(R Z3259 u128 128),(R (R (R (R Z7770 u37 37) u52 52) u101 101) u116 116)⟩,⟨Z1010,Z2164,Z3642,Z1010⟩,⟨Z1281,(R u112 Z2429 112),Z4333,Z1281⟩,⟨(R u13 Z1485 13),(R Z2838 u115 115),(R (R Z7345 u37 37) u101 101),(R u13 Z1485 13)⟩⟩,⟨⟨(R u74 Z595 74),Z1846,Z3351,(R (R Z7811 u37 37) u101 101)⟩,⟨(R u85 (R u69 Z1076 69) 85),Z2223,Z3771,(R u85 (R u69 Z1076 69) 85)⟩,⟨(R Z1355 u122 122),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4625,(R Z1355 u122 122)⟩,⟨(R u96 Z1546 96),(R u58 Z2959 58),Z7496,(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1601 96),Z3105,(R (R (R (R Z7606 u37 37) u52 52) u101 101) u116 116)⟩,⟨(R (R (R Z774 u71 71) u77 77) u80 80),Z2020,Z3501,(R (R (R Z774 u71 71) u77 77) u80 80)⟩,⟨(R u85 Z1178 85),(R u112 Z2279 112),Z3884,(R u85 Z1178 85)⟩,⟨Z1403,(R u113 (R u85 Z2720 85) 113),Z5252,Z1403⟩⟩,⟨⟨(R (R (R Z400 u70 70) u71 71) u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z3206 u122 122) u128 128),Z7713⟩,⟨Z936,(R u112 Z2076 112),Z3574,Z936⟩,⟨(R u96 Z1236 96),(R u112 Z2375 112),Z4181,(R u96 Z1236 96)⟩,⟨(R u96 Z1440 96),Z2787,Z6846,(R u96 Z1440 96)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z1788 u3 3) u51 51),Z3317,(R (R Z7775 u37 37) u101 101)⟩,⟨Z1018,(R u74 Z2171 74),Z3651,Z1018⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2433 112),Z4361,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u85 Z1501 85),Z2870,Z7357,(R u85 Z1501 85)⟩⟩,⟨⟨(R u13 Z621 13),Z1857,Z3384,(R (R Z7838 u52 52) u116 116)⟩,⟨(R u85 Z1083 85),Z2229,Z3821,(R u85 Z1083 85)⟩,⟨Z1376,(R u113 Z2507 113),Z4645,Z1376⟩,⟨(R u96 Z1556 96),Z2999,(R (R Z7514 u37 37) u101 101),(R u96 Z1556 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u96 Z1561 96),Z3038,(R (R Z7539 u37 37) u101 101)⟩,⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z1924,Z3430,(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u85 Z1122 85),Z2235,Z3848,(R u85 Z1122 85)⟩,⟨Z1388,(R u113 Z2555 113),Z4705,Z1388⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),(R u96 Z1606 96),Z3132,Z7623⟩,⟨(R Z906 u50 50),(R u48 Z2038 48),Z3528,(R Z906 u50 50)⟩,⟨Z1192,(R u112 Z2287 112),Z4013,Z1192⟩,⟨Z1409,Z2749,Z5603,Z1409⟩⟩,⟨⟨(R u74 Z501 74),Z1727,(R Z3235 u64 64),(R (R Z7743 u37 37) u101 101)⟩,⟨(R (R Z983 u67 67) u81 81),Z2110,Z3613,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1245 96),(R u112 Z2386 112),Z4233,(R u96 Z1245 96)⟩,⟨(R u96 Z1451 96),(R Z2813 u51 51),(R (R Z6859 u37 37) u101 101),(R u96 Z1451 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z1813 u67 67) u97 97),Z3322,(R (R Z7802 u37 37) u101 101)⟩,⟨(R Z1037 u116 116),Z2203,Z3706,(R Z1037 u116 116)⟩,⟨Z1335,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4417,Z1335⟩,⟨(R Z1515 u77 77),(R u113 Z2930 113),(R (R (R (R Z7371 u37 37) u52 52) u101 101) u116 116),(R Z1515 u77 77)⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1578 32),(R Z3049 u115 115),(R (R Z7544 u37 37) u101 101)⟩,⟨(R (R (R Z721 u70 70) u77 77) u80 80),(R (R Z1972 u70 70) u101 101),Z3447,(R (R (R Z721 u70 70) u77 77) u80 80)⟩,⟨Z1134,Z2240,Z3861,Z1134⟩,⟨Z1395,(R u49 Z2682 49),Z5060,Z1395⟩⟩,⟨⟨(R u7 Z309 7),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3153,(R (R Z7697 u37 37) u101 101)⟩,⟨Z922,(R u112 Z2064 112),Z3540,Z922⟩,⟨(R u32 Z1210 32),(R u13 Z2314 13),Z4041,(R u32 Z1210 32)⟩,⟨Z1413,Z2778,(R (R Z6810 u37 37) u101 101),Z1413⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1749,Z3252,Z7749⟩,⟨Z989,(R (R Z2135 u73 73) u97 97),Z3632,Z989⟩,⟨(R (R Z1278 u9 9) u57 57),(R u112 Z2390 112),Z4247,(R (R Z1278 u9 9) u57 57)⟩,⟨(R u96 Z1458 96),(R Z2834 u115 115),(R (R Z7312 u37 37) u101 101),(R u96 Z1458 96)⟩⟩,⟨⟨Z565,Z1818,Z3327,(R (R (R (R Z7807 u37 37) u52 52) u101 101) u116 116)⟩,⟨(R Z1041 u116 116),Z2214,Z3765,(R Z1041 u116 116)⟩,⟨(R u74 Z1341 74),(R u112 Z2477 112),Z4601,(R u74 Z1341 74)⟩,⟨(R u32 Z1530 32),(R u113 Z2937 113),(R (R Z7376 u37 37) u101 101),(R u32 Z1530 32)⟩⟩⟩,⟨⟨⟨Z187,(R u32 Z1582 32),(R (R (R Z3099 u116 116) u122 122) u128 128),(R (R Z7589 u37 37) u101 101)⟩,⟨(R (R (R Z771 u71 71) u77 77) u80 80),Z1977,Z3493,(R (R (R Z771 u71 71) u77 77) u80 80)⟩,⟨(R u7 Z1167 7),(R u112 Z2273 112),Z3875,(R u7 Z1167 7)⟩,⟨Z1400,(R u113 Z2712 113),Z5236,Z1400⟩⟩,⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),(R u96 Z1648 96),(R u58 Z3163 58),(R (R Z7708 u37 37) u101 101)⟩,⟨(R (R Z932 u66 66) u81 81),(R u112 Z2071 112),Z3561,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1229 96),(R (R Z2345 u77 77) u101 101),Z4153,(R u96 Z1229 96)⟩,⟨(R u32 Z1425 32),Z2784,Z6838,(R u32 Z1425 32)⟩⟩,⟨⟨Z531,(R (R Z1762 u66 66) u97 97),(R Z3260 u128 128),(R (R Z7771 u37 37) u101 101)⟩,⟨(R Z1011 u52 52),(R u74 Z2166 74),Z3644,(R Z1011 u52 52)⟩,⟨Z1284,(R u112 Z2430 112),Z4337,Z1284⟩,⟨(R Z1488 u21 21),(R Z2839 u115 115),(R (R Z7347 u52 52) u116 116),(R Z1488 u21 21)⟩⟩,⟨⟨(R u74 Z605 74),Z1848,Z3352,(R (R Z7813 u37 37) u101 101)⟩,⟨(R u85 Z1077 85),Z2226,Z3773,(R u85 Z1077 85)⟩,⟨Z1360,(R u49 Z2500 49),Z4629,Z1360⟩,⟨(R u96 Z1547 96),(R u58 Z2962 58),Z7497,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1602 96),Z3108,(R (R Z7607 u37 37) u101 101)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z2025 u71 71) u101 101),Z3505,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1181,(R u112 Z2280 112),Z3886,Z1181⟩,⟨Z1404,(R u113 (R u85 Z2725 85) 113),Z5290,Z1404⟩⟩,⟨⟨(R (R (R Z401 u70 70) u71 71) u80 80),(R u49 (R u1 Z1669 1) 49),(R (R Z3207 u122 122) u128 128),Z7717⟩,⟨(R (R Z959 u3 3) u51 51),Z2084,Z3575,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1238 96),(R u112 Z2376 112),Z4197,(R u96 Z1238 96)⟩,⟨(R u96 Z1444 96),Z2795,Z6847,(R u96 Z1444 96)⟩⟩,⟨⟨Z544,(R (R Z1789 u3 3) u51 51),Z3318,(R (R (R (R Z7797 u37 37) u52 52) u101 101) u116 116)⟩,⟨Z1021,(R u74 Z2177 74),Z3699,Z1021⟩,⟨(R (R Z1306 u73 73) u81 81),(R u112 Z2434 112),Z4389,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u85 Z1503 85),(R (R Z2888 u116 116) u128 128),Z7360,(R u85 Z1503 85)⟩⟩,⟨⟨(R u13 Z622 13),Z1859,Z3385,(R u13 Z622 13)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z2230,Z3823,(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1380,(R u113 Z2508 113),Z4673,Z1380⟩,⟨(R u96 Z1557 96),Z3005,(R (R Z7516 u52 52) u116 116),(R u96 Z1557 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15678 ok15678)
