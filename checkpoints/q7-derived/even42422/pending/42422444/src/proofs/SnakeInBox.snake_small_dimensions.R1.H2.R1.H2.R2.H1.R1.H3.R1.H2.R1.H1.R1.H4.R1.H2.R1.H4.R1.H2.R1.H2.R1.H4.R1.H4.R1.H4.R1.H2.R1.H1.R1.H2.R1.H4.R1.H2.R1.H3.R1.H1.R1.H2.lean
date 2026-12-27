import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s40028 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3457359) (lf 1171593) (lf 1171593)) (node (lf 128655344107691) (lf 9298122870339612098590) (lf 128655344107691) (lf 128655344107691)) (node (lf 1026937276964864197) (lf 111061479817290) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070927) (lf 747687708029386772) (lf 14967070927) (lf 14967070927))) (node (node (lf 9346855575561) (lf 9297861653864642740240) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 9298140896832749518900) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 909818393321357320) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930605) (lf 6567806584643981230102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107210760) (lf 8043492068447412797464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 1157540562351046668) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 6272631652368769122316) (lf 119311307530437) (lf 119311307530437)) (node (lf 16711868599) (lf 1098962979259252762) (lf 16711868599) (lf 16711868599))) (node (node (lf 86441664369572614550765582) (lf 7822257242551085383708) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094009373) (lf 945844442769276954) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195851) (lf 7231817309306648477710) (lf 67626341195851) (lf 67626341195851)) (node (lf 2089211) (lf 134151559610476) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 97318390292645) (lf 6862999537914772619308) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101460473106039078920) (lf 9002641686692668473352) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 7231889370199221420052) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7674566190327676371080) (lf 7527046280379342618640) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 29140480991253) (lf 88520216551438) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 9002812823478508863496) (lf 5436465229) (lf 5436465229)) (node (lf 139654084772014) (lf 9002920917566147346454) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 50031738724379) (lf 7379517368183718068248) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 882794047180668942) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 6567806579146423091212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16711884985) (lf 9002776810074652622884) (lf 16711884985) (lf 16711884985))) (node (node (lf 1319071) (lf 8043744272225569259548) (lf 1319071) (lf 1319071)) (node (lf 8523341883) (lf 90168611405860) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 909818393724010510) (lf 138003676356819) (lf 138003676356819)) (node (lf 3547567) (lf 9002920928561263624234) (lf 3547567) (lf 3547567)))) (node (node (node (lf 41783321034765) (lf 3506557) (lf 41783321034765) (lf 41783321034765)) (node (lf 1360121175547961358) (lf 7896107278036934131756) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 120410416455883) (lf 666607518889443336) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 9002920916466635718676) (lf 1925349) (lf 1925349))) (node (node (lf 98966516727957) (lf 7527109330774125920272) (lf 98966516727957) (lf 98966516727957)) (node (lf 134702591025317) (lf 765686706262515720) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 747675612864430092) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 801732003472228378) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944730714125) (lf 7600770212876601507868) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 1157518572655034388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430134423) (lf 7748542315054057996300) (lf 14430134423) (lf 14430134423)) (node (lf 140204578791643) (lf 9224281854147646013476) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 125356406571173) (lf 7527055295275178770462) (lf 125356406571173) (lf 125356406571173)) (node (lf 17114325151) (lf 134151559979124) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 9002812826777043746830) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 9224281861844227407922) (lf 3473693) (lf 3473693)))) (node (node (node (lf 25290780835855) (lf 8043465042451602014224) (lf 25290780835855) (lf 25290780835855)) (node (lf 7583703087) (lf 7379508373079091216430) (lf 7583703087) (lf 7583703087)) (node (lf 59928820162629) (lf 7453178234893030866952) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081609) (lf 6272631657866327261206) (lf 16712081609) (lf 16712081609))) (node (node (lf 118208171548823) (lf 9298122862643030704144) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 666609719321985036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9002677717688710758412) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 7748434236359582302234) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572181645) (lf 8043555121041219354652) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109979) (lf 909815645481811990) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 666610817424326670) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 945853789423419442) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121808009) (lf 7896044219945569435678) (lf 97318121808009) (lf 97318121808009)) (node (lf 1515697) (lf 1098971778372239402) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 9224470993237368012814) (lf 16980353229) (lf 16980353229)) (node (lf 3522871) (lf 9224471022924181962820) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1368207) (lf 3359063) (lf 1368207) (lf 1368207)) (node (lf 26941055131661) (lf 9371927861033094037534) (lf 26941055131661) (lf 26941055131661)) (node (lf 125358554316997) (lf 1126010968322555978) (lf 125358554316997) (lf 125358554316997)) (node (lf 17114587351) (lf 7748371182666264117268) (lf 17114587351) (lf 17114587351))) (node (node (lf 44533509398537) (lf 7379409277394614468624) (lf 44533509398537) (lf 44533509398537)) (node (lf 3892756531) (lf 8043699252721969889338) (lf 3892756531) (lf 3892756531)) (node (lf 6375989323) (lf 1125991175435534344) (lf 6375989323) (lf 6375989323)) (node (lf 61579966644268) (lf 765694407273168918) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 119307280507029) (lf 6641602569237720039448) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 1098966829160628236) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206611) (lf 7748371178268217606156) (lf 134705007206611) (lf 134705007206611)) (node (lf 139654621708502) (lf 801732004143317028) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 105014032031887) (lf 9150422815860589019164) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107357) (lf 1098966830100152346) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 747687707626733582) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114587327) (lf 7453286339975785627690) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13490135177) (lf 3482023) (lf 13490135177) (lf 13490135177)) (node (lf 103915460059277) (lf 7822230229749414133804) (lf 103915460059277) (lf 103915460059277)) (node (lf 119310502109321) (lf 6272532570977943535624) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 9002776801278559600660) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 8043555114444149587984) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 137449759055994) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 7748542312855034740744) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 1125982378402873366) (lf 1974385) (lf 1974385))) (node (node (lf 49481915793435) (lf 8043699234030272217112) (lf 49481915793435) (lf 49481915793435)) (node (lf 67624059232283) (lf 1098966829294845966) (lf 67624059232283) (lf 67624059232283)) (node (lf 9003002018649834291348) (lf 765688909715030028) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827377979451) (lf 7748434241857140441124) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1351717) (lf 9371927859933582409756) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 97867675353121) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 1125991175838187534) (lf 138003676356763) (lf 138003676356763)) (node (lf 3457297) (lf 9224317886243199926314) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 9298059827641410191404) (lf 11879702695) (lf 11879702695)) (node (lf 119860593524939) (lf 6051207670890045292552) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007269) (lf 9224317874148572020756) (lf 2007269) (lf 2007269))) (node (node (lf 954862087519273109) (lf 7527172381168909221904) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 134702322458773) (lf 801715509120090120) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 639588120148426764) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 91269800755226) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51129237069837) (lf 8855148809891132719132) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393267) (lf 945844442366623764) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 945832894810177548) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 1098968476817391652) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12282355879) (lf 7600869293167915466782) (lf 12282355879) (lf 12282355879)) (node (lf 1056825) (lf 137450094862458) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 882783599538503694) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1098976173398786098) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10671497359) (lf 6346382602065745772560) (lf 10671497359) (lf 10671497359)) (node (lf 7583703081) (lf 7600959373956556062766) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114947084) (lf 747687707224080392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355549839560) (lf 7748371183765775745046) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 14429708439) (lf 5829873772398985314328) (lf 14429708439) (lf 14429708439)) (node (lf 12416639127) (lf 738678858970333196) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158341) (lf 6272568601973985820684) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 7453367395972985421850) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615890572) (lf 7527055294175667142684) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 1125988427595989014) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 6051207674188580175886) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 909834888009039940) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11342749833) (lf 9297996769550045495326) (lf 11342749833) (lf 11342749833)) (node (lf 2105521) (lf 909824992068845618) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 6567716511551922028564) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 1098989367538319434) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 6641602578033813061672) (lf 59926403964941) (lf 59926403964941)) (node (lf 712783) (lf 1098993768604794962) (lf 712783) (lf 712783)) (node (lf 17114587295) (lf 801732003069575188) (lf 17114587295) (lf 17114587295))) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376620331187) (lf 8043744288718243676218) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448523) (lf 7748398197666958622728) (lf 14027448523) (lf 14027448523)) (node (lf 16175161519) (lf 7453286328980669349910) (lf 16175161519) (lf 16175161519))) (node (node (lf 6789122479188201341064) (lf 7527055291976643887128) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639145) (lf 725164211931660302) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319253) (lf 765703205513674764) (lf 134704470319253) (lf 134704470319253)) (node (lf 139654218825910) (lf 91270471843876) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 8191210140627843104918) (lf 8043681221830785957916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091061) (lf 801730904430362660) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 7453223274187839537166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056881) (lf 9224173771055123808298) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580123812) (lf 9150395803058917769260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 972891882211803272) (lf 7748272096877392019464) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105565) (lf 7748434233061047418900) (lf 2105565) (lf 2105565))) (node (node (lf 46732801187861) (lf 9371720687753653223440) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025331) (lf 666607520298729480) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965201) (lf 945830695786921992) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 6567779565245240213530) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073885339) (lf 9298113859841822457880) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 693635715132768276) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839151127) (lf 7453286323483111211020) (lf 5839151127) (lf 5839151127)) (node (lf 68177976049722) (lf 7453367401470543560740) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3490021413) (lf 6420241643651337650206) (lf 3490021413) (lf 3490021413)) (node (lf 12819325103) (lf 107763280912452) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 7748398200965493506062) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408153) (lf 7453367409167124955186) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112161729937549) (lf 3539327) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819226795) (lf 8043708252224643252268) (lf 12819226795) (lf 12819226795)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 6272586621870053474326) (lf 16443547813) (lf 16443547813))) (node (node (lf 47832447000599) (lf 7896125277042280857616) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 909801900177178632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6040502355) (lf 6051198665889813790732) (lf 6040502355) (lf 6040502355)) (node (lf 68177774944340) (lf 7231889373497756303386) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 85837127663781805736280076) (lf 6862945485923151052828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911276715) (lf 725164212468531222) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 9224470992137856385036) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 882798996593606698) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31338833158153) (lf 6863008537417445982238) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564857) (lf 882798990016725025) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 909805197302775822) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 909834884116725828) (lf 3522847) (lf 3522847)))) (node (node (node (lf 113810124972175) (lf 6862891436130552741904) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 9297996781644673400884) (lf 11879702673) (lf 11879702673)) (node (lf 112713566560397) (lf 7453223270889304653832) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549610152) (lf 765703206184763414) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 1253401) (lf 1253401)) (node (lf 12282388647) (lf 141298385387532) (lf 12282388647) (lf 12282388647)) (node (lf 48933972254741) (lf 747682209934295052) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 9224254827052323602458) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 52228882915351) (lf 7600869292068403839004) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548349) (lf 91269800927258) (lf 1548349) (lf 1548349)) (node (lf 9150562459341049888920) (lf 7231799294908138962958) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513900345000124) (lf 1126007670123216964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3087368235) (lf 8043681222930297585694) (lf 3087368235) (lf 3087368235)) (node (lf 46734412161093) (lf 1125997774183022642) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 747682210471165972) (lf 6376054863) (lf 6376054863)) (node (lf 3506497) (lf 1126015363751706706) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 21991843299337) (lf 3408225) (lf 21991843299337) (lf 21991843299337)) (node (lf 59927477723173) (lf 6641611587432091074604) (lf 59927477723173) (lf 59927477723173)) (node (lf 5973286981) (lf 747674513084350472) (lf 5973286981) (lf 5973286981)) (node (lf 1056863) (lf 91269398102036) (lf 1056863) (lf 1056863))) (node (node (lf 97316510998665) (lf 6641602564839673528336) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 9298140900131284402234) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 7231925392399170682888) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114685647) (lf 9224173760060007530518) (lf 17114685647) (lf 17114685647))) (node (node (lf 7969822190145161560200) (lf 7822230218754297856024) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 765700456868823054) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 945847190608822284) (lf 134705007206597) (lf 134705007206597)) (node (lf 2040053) (lf 7231889378995314442276) (lf 2040053) (lf 2040053))) (node (node (lf 270367) (lf 7822347314543632957468) (lf 270367) (lf 270367)) (node (lf 9298010295745849426076) (lf 909817289648668705) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139083) (lf 9224110705267177717774) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 9002893906963499352106) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 846773498580074636) (lf 7527109346167288709164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 49483258363979) (lf 6051198663690790535176) (lf 49483258363979) (lf 49483258363979)) (node (lf 1777825) (lf 882786898073387028) (lf 1777825) (lf 1777825))) (node (node (lf 46182978256917) (lf 7600869285471334072336) (lf 46182978256917) (lf 46182978256917)) (node (lf 99517816152213) (lf 91268592181256) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448465) (lf 1125974681821478920) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 738675008532152346) (lf 16443662515) (lf 16443662515))) (node (node (lf 981886983952629915) (lf 6641539521041959993372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67623924949035) (lf 91269398274068) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311441748119) (lf 9224173754562449391628) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140443) (lf 9224254832549881741348) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 98967590600869) (lf 7600833264370896437278) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819292319) (lf 115459862044754) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 7231925395697705566222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522841) (lf 9224254840246463135794) (lf 3522841) (lf 3522841)))) (node (node (node (lf 25840603766799) (lf 6862873421732043227152) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 9298122878036193493036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551710789) (lf 6051225685288554807304) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175112361) (lf 693636813235109910) (lf 16175112361) (lf 16175112361))) (node (node (lf 47282624069655) (lf 9371864802941729341456) (lf 47282624069655) (lf 47282624069655)) (node (lf 31339772796951) (lf 1098953084527083528) (lf 31339772796951) (lf 31339772796951)) (node (lf 119861130461395) (lf 7231790286609372577804) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641320661) (lf 9002776804577094483994) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506572230805) (lf 7379472334386467536924) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001528610987) (lf 765694402843910166) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 6272559595874242691086) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084829) (lf 1098971778707783722) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 101716168335525) (lf 7379535385880762466334) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548473) (lf 945849385739436065) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 9002956941965119864846) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 9002956971651933814852) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13892968591) (lf 7822122127965194256400) (lf 13892968591) (lf 13892968591)) (node (lf 16174686381) (lf 7822347327737772490804) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769924) (lf 9224110701968642834440) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846250187) (lf 945847191279910934) (lf 16846250187) (lf 16846250187))) (node (node (lf 31337759285257) (lf 6862900447727854010392) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282290327) (lf 882782501436162060) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 693631315676971020) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712098007) (lf 9224281848650087874586) (lf 16712098007) (lf 16712098007))) (node (node (lf 34636696838159) (lf 6863008536317934354460) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107771) (lf 801729254693158938) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 6051225688587089690638) (lf 67626206978075) (lf 67626206978075)) (node (lf 1720445434923532350) (lf 1126010968658100298) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 129205167038635) (lf 8043708244528061857822) (lf 129205167038635) (lf 129205167038635)) (node (lf 5637734469) (lf 1098986072023400516) (lf 5637734469) (lf 5637734469)) (node (lf 6375989279) (lf 7748326146669990330388) (lf 6375989279) (lf 6375989279)) (lf 3457353))))) (node (node (node (node (node (lf 1237129) (lf 3391829) (lf 1237129) (lf 1237129)) (node (lf 128655344124075) (lf 8855419026968287068190) (lf 128655344124075) (lf 128655344124075)) (node (lf 116561924391109) (lf 1098989367538040865) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587355) (lf 6272631656766815633428) (lf 17114587355) (lf 17114587355))) (node (node (lf 26939175854093) (lf 9371648630159615164432) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284441139) (lf 8043618185729653817398) (lf 32439284441139) (lf 32439284441139)) (node (lf 990906280989720716) (lf 945847190340386824) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68726792233005) (lf 7231889371298733047830) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107194376) (lf 9297870665461944008728) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 76973061971980) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 6567779557548658819084) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114751191) (lf 1125984577426128922) (lf 17114751191) (lf 17114751191))) (node (node (lf 87421577519247) (lf 7896044218846057807900) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107741) (lf 945840592800858138) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 693632415188598798) (lf 67626341195803) (lf 67626341195803)) (node (lf 17114816703) (lf 137450094542956) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11342585993) (lf 3539297) (lf 11342585993) (lf 11342585993)) (node (lf 97318390292621) (lf 7379508371979579588652) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 5460875831733246869512) (lf 14027399365) (lf 14027399365)) (node (lf 1827037) (lf 7453250299084138692628) (lf 1827037) (lf 1827037))) (node (node (lf 7674638256168252850316) (lf 7600833256674315042832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 88520753422358) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 9224173752363426136072) (lf 5436465225) (lf 5436465225)) (node (lf 131957100495022) (lf 9224281846451064619030) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 50031738740763) (lf 7527109335172172431384) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064487963) (lf 909815644944941070) (lf 33539064487963) (lf 33539064487963)) (node (lf 8117540287063797563540) (lf 7231889365801174908940) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114393) (lf 9224137738959569895460) (lf 16712114393) (lf 16712114393))) (node (node (lf 1319069) (lf 8855419025868775440412) (lf 1319069) (lf 1319069)) (node (lf 4228309039) (lf 93469628776481) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 945847190743040014) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 9224281857446180896810) (lf 3383707) (lf 3383707)))) (node (node (node (lf 41784394776589) (lf 3539325) (lf 41784394776589) (lf 41784394776589)) (node (lf 97318524510375) (lf 8043681230626878980140) (lf 97318524510375) (lf 97318524510375)) (node (lf 129207314784459) (lf 9002677715489687502856) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990885) (lf 9224281845351552991252) (lf 1990885) (lf 1990885))) (node (node (lf 116558702772373) (lf 8043618164838932889616) (lf 116558702772373) (lf 116558702772373)) (node (lf 134702591025301) (lf 765686712101060616) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 6272532573176966791180) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 882796796765044762) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537051025429) (lf 7822131141761518780444) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 801729254290505748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967038103) (lf 909804097791148044) (lf 14967038103) (lf 14967038103)) (node (lf 140204578791611) (lf 945846088949710884) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 516153) (lf 134151559716980) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 9224173755661961019406) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 945853785531105330) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42882966880271) (lf 9297843639466133225488) (lf 42882966880271) (lf 42882966880271)) (node (lf 3288703017) (lf 8043618181331607306286) (lf 3288703017) (lf 3288703017)) (node (lf 59929625468997) (lf 7748326140072920563720) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712081577) (lf 6567779563046216957974) (lf 16712081577) (lf 16712081577))) (node (node (lf 12282175639) (lf 9298140877041540218896) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957911) (lf 725162012774154252) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369477) (lf 9224038646573628030988) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 801725403315453978) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117288054694580748428) (lf 9371720694350722990108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260044443) (lf 945844442500841494) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384921) (lf 9002677718788222386190) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 97867675828274) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11879653541) (lf 8043618172535514284062) (lf 11879653541) (lf 11879653541)) (node (lf 1515681) (lf 1125993376136511530) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 6051207677487115059220) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 945866979670638666) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1368215) (lf 3424599) (lf 1368215) (lf 1368215)) (node (lf 33538124898341) (lf 9298239963929923944478) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839118409) (lf 115455969345569) (lf 5839118409) (lf 5839118409)) (node (lf 14967038111) (lf 738671709997269012) (lf 14967038111) (lf 14967038111))) (node (node (lf 82209907356971112272592904) (lf 7526983229984559317008) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619602099) (lf 8043708259921224646714) (lf 102816619602099) (lf 102816619602099)) (node (lf 5302214671) (lf 6567806576947399835656) (lf 5302214671) (lf 5302214671)) (node (lf 68177036410924) (lf 9002776802378071228438) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 101715094446217) (lf 6862963498122637312024) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 1125988426924900364) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785941) (lf 738667311950757900) (lf 121510330785941) (lf 121510330785941)) (node (lf 139654621708470) (lf 882796797436133412) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 122606218076303) (lf 9297996768450533867548) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091067) (lf 1125988427864424474) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 6272631653468280750094) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 7748434245155675324458) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390243469) (lf 7896017206044386557996) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 6567680476157833232392) (lf 13490495625) (lf 13490495625)) (node (lf 1826977) (lf 9224137730163476873236) (lf 1826977) (lf 1826977))) (node (node (lf 29139004497941) (lf 8855211853688846254096) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 725156514947497992) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 909801898767892488) (lf 5436448785) (lf 5436448785)) (node (lf 1657395039200477232) (lf 9224470997635414523926) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 49481915809819) (lf 9298077831044803428376) (lf 49481915809819) (lf 49481915809819)) (node (lf 34638576115755) (lf 1125988427059118094) (lf 34638576115755) (lf 34638576115755)) (node (lf 1761367) (lf 9002776796880513089548) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 801730900873592868) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29140078370853) (lf 9298275991627431346204) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 97867676262450) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 6567806580245934718990) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 1098971775352274986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 7600977387255553949740) (lf 11879702671) (lf 11879702671)) (node (lf 128656686547147) (lf 747680010642571272) (lf 128656686547147) (lf 128656686547147)) (node (lf 1876165) (lf 1098959680724369428) (lf 1876165) (lf 1876165))) (node (node (lf 1237015) (lf 7600959357463881646096) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 882794046778015752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 50033618231379) (lf 9002650696090946486284) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 1098969578879221786) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51129237020685) (lf 9150296715071022415900) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 88520619032596) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401673) (lf 9002956940865608237068) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 1125990074984267812) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 100067236446375) (lf 7822230222052832739358) (lf 100067236446375) (lf 100067236446375)) (node (lf 1056817) (lf 137450094600314) (lf 1056817) (lf 1056817)) (node (lf 8389369941) (lf 9002893891570336563214) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 1125997771565662258) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11745239183) (lf 6420169578360718196752) (lf 11745239183) (lf 11745239183)) (node (lf 7583703057) (lf 7822239241346715402292) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082885) (lf 6272631650169745866760) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549839528) (lf 738672809508896790) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 118209782210711) (lf 6198808653873847435288) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 738667313360044044) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734814781461) (lf 6567716507153875517452) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 7748515301152875118618) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 7600842270470639566876) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 738678859909857306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 747680011045224462) (lf 16711885001) (lf 16711885001)) (node (lf 139105067049149) (lf 945863685028069444) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6789194545579406164104) (lf 9371783745845017919518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2105505) (lf 945853783786012705) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 9002686729286012026900) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 1126010965705195594) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 7379508369780556333096) (lf 26941055082509) (lf 26941055082509)) (node (lf 5772001352) (lf 1126015366369067090) (lf 5772001352) (lf 5772001352)) (node (lf 778333) (lf 882796796362391572) (lf 778333) (lf 778333))) (node (node (lf 79724190736521) (lf 9297870661063897497616) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053122248883) (lf 9298122885732774887482) (lf 133053122248883) (lf 133053122248883)) (node (lf 114912858300559) (lf 765686710691774472) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734799) (lf 7748434234160559046678) (lf 17114734799) (lf 17114734799))) (node (node (lf 7969714099905612644488) (lf 6862999526919656341528) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639129) (lf 738678859104550926) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 801732002532704268) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 1098969579550310436) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 7600977378459460927516) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12684992669) (lf 882795691481792545) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 7748371179367729233934) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105599) (lf 7453367404769078444074) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 792728653582860428) (lf 9297969755648862617644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 639585921125171208) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 801722104780570644) (lf 1810593) (lf 1810593))) (node (node (lf 28589181566997) (lf 7379481334988652527632) (lf 28589181566997) (lf 28589181566997)) (node (lf 103915996995749) (lf 725162012505718792) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448525) (lf 9002956938666584981512) (lf 14027448525) (lf 14027448525)) (node (lf 2007283) (lf 7231862351899992031258) (lf 2007283) (lf 2007283))) (node (node (lf 120409073901723) (lf 6198817663272125448220) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624193450027) (lf 738678859507204116) (lf 67624193450027) (lf 67624193450027)) (node (lf 6376054807) (lf 7748434228663000907788) (lf 6376054807) (lf 6376054807)) (node (lf 69277487677498) (lf 7748515306650433257508) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 99517413531813) (lf 6641602572536254922782) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 111061815795786) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 765690009226657806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 7748515314347014651954) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112161730035853) (lf 5756068777307456864272) (lf 112161730035853) (lf 112161730035853)) (node (lf 11745452175) (lf 9298086849239174463532) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921925) (lf 675614718144200712) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 6567734527049943171094) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447049751) (lf 8043699229632225706000) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 945844441561317384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410953392339) (lf 747678911399362572) (lf 120410953392339) (lf 120410953392339)) (node (lf 68177774944308) (lf 7453250302382673575962) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 85837127663781805736230924) (lf 8043537106642709839900) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911276699) (lf 738678859641421846) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 5534689832924518449166) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 909820594357878826) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1333096279248805896) (lf 7379517371482252951582) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1564849) (lf 882798996258062378) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 9002920913168100835342) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 9002920942854914785348) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113811198713999) (lf 7379400270195359711248) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 121509793849485) (lf 7748371176069194350600) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056427) (lf 801732003203792918) (lf 2056427) (lf 2056427))) (node (node (lf 13745439023113) (lf 8043483061248158040088) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388631) (lf 765700456734605324) (lf 12282388631) (lf 12282388631)) (node (lf 64327672045637) (lf 6272586616372495335436) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150688575524852891828) (lf 7748542322750639390746) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 34636696870927) (lf 7822230220953321111580) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124085) (lf 141298385502234) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 7453160223793056235534) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 945866983562952778) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3892674603) (lf 7600977379558972555294) (lf 3892674603) (lf 3892674603)) (node (lf 46184589230149) (lf 909834887673495620) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604055) (lf 6272586620770541846548) (lf 8523604055) (lf 8523604055)) (node (lf 3522881) (lf 9224471030620763357266) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 39584029343753) (lf 3440993) (lf 39584029343753) (lf 39584029343753)) (node (lf 59926403915789) (lf 7527055302971760164908) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 6272523563778688778248) (lf 4899512329) (lf 4899512329)) (node (lf 761945) (lf 1098969578476568596) (lf 761945) (lf 761945))) (node (node (lf 114908697043081) (lf 6715389541134645952528) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 9371927876426256826426) (lf 31339638579237) (lf 31339638579237)) (node (lf 13893197967) (lf 7453286321284087955464) (lf 13893197967) (lf 13893197967)) (node (lf 17114685615) (lf 882787997585014806) (lf 17114685615) (lf 17114685615))) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 801718802353233934) (lf 12416524441) (lf 12416524441)) (node (lf 121510330671253) (lf 91268861231116) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114361) (lf 7453250307880231714852) (lf 16712114361) (lf 16712114361))) (node (node (lf 270365) (lf 8043708243428550230044) (lf 270365) (lf 270365)) (node (lf 4228341815) (lf 909817295487451172) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 765703205647892494) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 9224254835848416624682) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 8043618180232095678508) (lf 1433647) (lf 1433647)) (node (lf 5235114059) (lf 747678911130927112) (lf 5235114059) (lf 5235114059)) (node (lf 2105553) (lf 9002893894868871446548) (lf 2105553) (lf 2105553))) (node (node (lf 117108525703317) (lf 7822230214356251344912) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 91270270746632) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 9224470989938833129480) (lf 14027432137) (lf 14027432137)) (node (lf 2056435) (lf 9002749782979330211866) (lf 2056435) (lf 2056435))) (node (node (lf 119859250954395) (lf 6862900449926877265948) (lf 119859250954395) (lf 119859250954395)) (node (lf 67623924949019) (lf 141298385453076) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384919) (lf 7453367388276404027404) (lf 14564384919) (lf 14564384919)) (node (lf 139105067229403) (lf 7748542328248197529636) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1026919682631073957) (lf 8043555122140730982430) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325175) (lf 141301338390610) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 7453286324582622838798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 7748542335944778924082) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43432789811215) (lf 7526956208386795044880) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 8855419034664868462636) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 747682209665859592) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711983305) (lf 9002704744784033169430) (lf 16711983305) (lf 16711983305))) (node (node (lf 47282624118807) (lf 7822347307946563190800) (lf 47282624118807) (lf 47282624118807)) (node (lf 34638307680279) (lf 1125988426656464904) (lf 34638307680279) (lf 34638307680279)) (node (lf 133055269994707) (lf 7453151215494289850380) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641320629) (lf 9224137733462011756570) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 103914386186381) (lf 7527046286976412385308) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001528610971) (lf 765700457405693974) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 6567707501054132387854) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084797) (lf 1125993376472055850) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11342766245) (lf 7527109338470707314718) (lf 11342766245) (lf 11342766245)) (node (lf 1548465) (lf 945849391041364010) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 9224317870850037137422) (lf 14832804045) (lf 14832804045)) (node (lf 3457327) (lf 9224317900536851087428) (lf 3457327) (lf 3457327)))) (node (node (node (lf 113811198828687) (lf 7895909104260166680592) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 9150539922645040398388) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 765703205245239304) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250155) (lf 91269532319766) (lf 16846250155) (lf 16846250155))) (node (node (lf 48929945329673) (lf 7379409281792660979736) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 1157532865769537548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 9002704739286475030540) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712097975) (lf 945840591391571994) (lf 16712097975) (lf 16712097975))) (node (node (lf 52228882882575) (lf 8043600157037493141532) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094074925) (lf 882794047985975322) (lf 4094074925) (lf 4094074925)) (node (lf 52232909905995) (lf 747682210068512782) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093889002893577273406) (lf 115459861872722) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 102266259734699) (lf 9298086841542593069086) (lf 102266259734699) (lf 102266259734699)) (node (lf 5637767237) (lf 1126007669787672644) (lf 5637767237) (lf 5637767237)) (node (lf 8523603999) (lf 693635713723482132) (lf 8523603999) (lf 8523603999)) (lf 3490121))))) (node (node (node (node (node (lf 1368201) (lf 3424597) (lf 1368201) (lf 1368201)) (node (lf 1417261) (lf 9150566932148176764958) (lf 1417261) (lf 1417261)) (node (lf 125358017413317) (lf 1098989370558283850) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967070879) (lf 7231862348601457147924) (lf 14967070879) (lf 14967070879))) (node (node (lf 26939175837705) (lf 6346391609265000529936) (lf 26939175837705) (lf 26939175837705)) (node (lf 3624304691) (lf 7896107283534492270646) (lf 3624304691) (lf 3624304691)) (node (lf 1695823) (lf 91268592795656) (lf 1695823) (lf 1695823)) (node (lf 68177238007884) (lf 7453250300183650320406) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 84122774184073) (lf 6862945483724127797272) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 88520082161676) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530389) (lf 7231862344203410636812) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114751159) (lf 9224470999834437779482) (lf 17114751159) (lf 17114751159))) (node (node (lf 105014032031895) (lf 8043618171436002656284) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107381) (lf 1157540563290570778) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 9002704740385986658318) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089183) (lf 1126034058402283636) (lf 2089183) (lf 2089183)))) (node (node (node (lf 13490069641) (lf 3408241) (lf 13490069641) (lf 13490069641)) (node (lf 103915460059301) (lf 7527082324569524437036) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 6051171642093026263048) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 7748398204264028389396) (lf 1827033) (lf 1827033))) (node (node (lf 7674638256168252850312) (lf 7822194185559232315408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 93469293944874) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965263) (lf 9002893888271801679880) (lf 7583965263) (lf 7583965263)) (node (lf 139654084542638) (lf 945838392368316438) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 31887850700827) (lf 8043618169236979400728) (lf 31887850700827) (lf 31887850700827)) (node (lf 67624059232307) (lf 945844441963970574) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002018649834406036) (lf 7453250294686092181516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 7231925407792333471780) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 9150566931048665137180) (lf 1319065) (lf 1319065)) (node (lf 4228309023) (lf 93469629751338) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 91268995448846) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408145) (lf 945849387484594218) (lf 3408145) (lf 3408145)))) (node (node (node (lf 41784394874893) (lf 3359103) (lf 41784394874893) (lf 41784394874893)) (node (lf 97318524510351) (lf 8855337969871575646252) (lf 97318524510351) (lf 97318524510351)) (node (lf 129207314800843) (lf 9224038644374604775432) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990891) (lf 945837292856688660) (lf 1990891) (lf 1990891))) (node (node (lf 116560313385109) (lf 9297996761853464100880) (lf 116560313385109) (lf 116560313385109)) (node (lf 103915996881045) (lf 801715503818350600) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948497) (lf 6567680478356856487948) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 909818394529316890) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237069845) (lf 7895918118056491204636) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648939) (lf 882794047583322132) (lf 103916399648939) (lf 103916399648939)) (node (lf 999917878962176150) (lf 9002920912068589207564) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204578660539) (lf 9002956954059747770404) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11745435815) (lf 9297942726354516951070) (lf 11745435815) (lf 11745435815)) (node (lf 516145) (lf 141303620092020) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 7453367389375915655182) (lf 8389369947) (lf 8389369947)) (node (lf 3522845) (lf 9002956961756329164850) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42884040622095) (lf 5829873768000938803216) (lf 42884040622095) (lf 42884040622095)) (node (lf 3288702993) (lf 9297996778346138517550) (lf 3288702993) (lf 3288702993)) (node (lf 59928551661581) (lf 693629116653715464) (lf 59928551661581) (lf 59928551661581)) (node (lf 16174882985) (lf 7231862349700968775702) (lf 16174882985) (lf 16174882985))) (node (node (lf 14429659287) (lf 9371927853336512643088) (lf 14429659287) (lf 14429659287)) (node (lf 12416639155) (lf 725164211797442572) (lf 12416639155) (lf 12416639155)) (node (lf 64327403610195) (lf 6051207673089068548108) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205941) (lf 9002812833374113513498) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117414157133615939732) (lf 6715398554930970476572) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7010609527555859234970) (lf 88520753250326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368585) (lf 9224038647673139658766) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 1098976176754294834) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168319113) (lf 8855274911780210950174) (lf 101716168319113) (lf 101716168319113)) (node (lf 2105529) (lf 882803394304573490) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 747680011447877652) (lf 16980353181) (lf 16980353181)) (node (lf 3391803) (lf 9002956974950468698186) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 91269532598408) (lf 3539287) (lf 91269532598408) (lf 91269532598408)) (node (lf 24741897609229) (lf 9298275992726942973982) (lf 24741897609229) (lf 24741897609229)) (node (lf 647241) (lf 115459526328402) (lf 647241) (lf 647241)) (node (lf 17114587343) (lf 9224110708565712601108) (lf 17114587343) (lf 17114587343))) (node (node (lf 82209907429036952849072140) (lf 7600770206279531741200) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213615283) (lf 9298086856935755857978) (lf 133603213615283) (lf 133603213615283)) (node (lf 6375989263) (lf 7231889363602151653384) (lf 6375989263) (lf 6375989263)) (node (lf 17114734827) (lf 9224137731262988501014) (lf 17114734827) (lf 17114734827))) (node (node (lf 119307280490633) (lf 7527046284777389129752) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639513) (lf 725160913396727822) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 9002749775282748817420) (lf 134704470319301) (lf 134704470319301)) (node (lf 136355683942582) (lf 909818395200405540) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 7010483411371519295630) (lf 9371783744745506291740) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685058221) (lf 91270472278052) (lf 12685058221) (lf 12685058221)) (node (lf 104575551798932480008470554) (lf 6567779558648170446862) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056893) (lf 801734199408476202) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187435657) (lf 3375481) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 8043591158634331406380) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 7231763262812585050120) (lf 14027399305) (lf 14027399305)) (node (lf 1810649) (lf 7231925398996240449556) (lf 1810649) (lf 1810649))) (node (node (lf 46731190542357) (lf 9150359758868735950864) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 725157614459142152) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 9002920909869565952008) (lf 7583965257) (lf 7583965257)) (node (lf 1974481) (lf 747687708432039962) (lf 1974481) (lf 1974481))) (node (node (lf 102815008792731) (lf 7822347312344609701912) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576115739) (lf 725162013311025172) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106587159) (lf 9224137725765430362124) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 9002812838871671652388) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2953117733) (lf 6862945487022662680606) (lf 2953117733) (lf 2953117733)) (node (lf 8523341855) (lf 97867676000306) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 7231889366900686536718) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522833) (lf 1125993373519151146) (lf 3522833) (lf 3522833)))) (node (node (node (lf 94568470151309) (lf 3473791) (lf 94568470151309) (lf 94568470151309)) (node (lf 11745452199) (lf 8043699245025388494892) (lf 11745452199) (lf 11745452199)) (node (lf 128657491853515) (lf 6272568599774962565128) (lf 128657491853515) (lf 128657491853515)) (node (lf 1876133) (lf 9224470996535902896148) (lf 1876133) (lf 1876133))) (node (node (lf 30238650343447) (lf 7600977371862391160848) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 909801896485855240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5772050515) (lf 9224011624975863758860) (lf 5772050515) (lf 5772050515)) (node (lf 66528305913909) (lf 1125991176643493914) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85835946946058649289785356) (lf 9297870667660967264284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 1098966829697499156) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 1098955282677858316) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 9224471005331995918372) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1384489) (lf 7896017198347805163550) (lf 1384489) (lf 1384489)) (node (lf 96718788214909369626001440) (lf 141304022745210) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 9224254820455253835790) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 9224471013028577312818) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13892722831) (lf 6641530507245635469328) (lf 13892722831) (lf 13892722831)) (node (lf 11879702701) (lf 7822257255745224917044) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 6567779555349635563528) (lf 114912724082829) (lf 114912724082829)) (node (lf 131956697792680) (lf 9002749780780306956310) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14429905047) (lf 6346382606463792283672) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841239) (lf 1157515273583230988) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135158293) (lf 9002686724887965515788) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 882790196608270362) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044242358287) (lf 8043564128240474112028) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 91269800140826) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 6272568603073497448462) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975708) (lf 107763280478276) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1400875) (lf 7600959365160463040542) (lf 1400875) (lf 1400875)) (node (lf 9445588753034933305504) (lf 945853789087875122) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 9224047658170929299476) (lf 8523604059) (lf 8523604059)) (node (lf 3440961) (lf 9224471026222716846154) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 40134926016521) (lf 3539291) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416805) (lf 8043618178033072422952) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 134151224066156) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 909818394126663700) (lf 778329) (lf 778329))) (node (node (lf 97316511015053) (lf 7527028265980833103888) (lf 97316511015053) (lf 97316511015053)) (node (lf 133053390684339) (lf 8855419042361449857082) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448463) (lf 9002776794681489833992) (lf 14027448463) (lf 14027448463)) (node (lf 17114734767) (lf 801723204292198422) (lf 17114734767) (lf 17114734767))) (node (node (lf 7969822190145161576596) (lf 7379508360984463310872) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 91270270795790) (lf 12416622761) (lf 12416622761)) (node (lf 119311307415701) (lf 882796795825520652) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872528070710125068344) (lf 1125991177314582564) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8191210140627843072142) (lf 8043699236229295472668) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 882795697723179044) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 738668411462385678) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 7748515309948968140842) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 9371756731943835041836) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 50033081294923) (lf 9002650693891923230728) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 9002812830075578630164) (lf 1777873) (lf 1777873))) (node (node (lf 46181367611413) (lf 7527055287578597376016) (lf 46181367611413) (lf 46181367611413)) (node (lf 103915996995733) (lf 725164211529007112) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448521) (lf 9224317867551502254088) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 7453223280784909303834) (lf 16846332147) (lf 16846332147))) (node (node (lf 102265185861787) (lf 6346391615862070296604) (lf 102265185861787) (lf 102265185861787)) (node (lf 67624193450011) (lf 91269397487636) (lf 67624193450011) (lf 67624193450011)) (node (lf 12617996333166656897046) (lf 801717706734059532) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204713140467) (lf 882795694166409252) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 125905692598437) (lf 6862963501421172195358) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 115459861659681) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 9002776797980024717326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3473689) (lf 882803390747803698) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918828892453732493) (lf 5829855753602429288464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921869) (lf 9002686722688942260232) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081637) (lf 7231817313704694988822) (lf 16712081637) (lf 16712081637))) (node (node (lf 29688827412503) (lf 9150503874056812068880) (lf 29688827412503) (lf 29688827412503)) (node (lf 9002857885867424645268) (lf 1098953083653988360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133605361361107) (lf 6272559594774731063308) (lf 133605361361107) (lf 133605361361107)) (node (lf 65978550091828) (lf 7748398207562563272730) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 86322065875085) (lf 6641602571436743295004) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001528610995) (lf 91270270861334) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 6051198666989325418510) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 945849391376908330) (lf 2072701) (lf 2072701))) (node (node (lf 10920724719606218129416) (lf 8043600158137004769310) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1564833) (lf 909820594022334506) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 9224281842053018107918) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 9224281871739832057924) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11745353871) (lf 7526974222785304559632) (lf 11745353871) (lf 11745353871)) (node (lf 11879686313) (lf 9150485879449511854132) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 738665112927502344) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925323) (lf 882796796496609302) (lf 1925323) (lf 1925323))) (node (node (lf 31337759301653) (lf 6198817661073102192664) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292327) (lf 801729253753634828) (lf 12819292327) (lf 12819292327)) (node (lf 51132995510293) (lf 6567734521552385032204) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298262528114529304756) (lf 909811794372542490) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52228882915343) (lf 9150395794262824747036) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124077) (lf 765700457674129434) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978131) (lf 675618016679084046) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609204125884) (lf 111061815361610) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3892690987) (lf 8043699237328807100446) (lf 3892690987) (lf 3892690987)) (node (lf 46184589230149) (lf 945863684692525124) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376054815) (lf 6567734525950431543316) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1126034055449444460) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 39585103085577) (lf 3473761) (lf 39585103085577) (lf 39585103085577)) (node (lf 59927477723149) (lf 7600842279266732589100) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416009) (lf 6567671468958578475016) (lf 5436416009) (lf 5436416009)) (node (lf 761937) (lf 1125991176240840724) (lf 761937) (lf 761937))) (node (node (lf 114910844559501) (lf 6862963493724590800912) (lf 114910844559501) (lf 114910844559501)) (node (lf 33538661834789) (lf 9298140910026889052236) (lf 33538661834789) (lf 33538661834789)) (node (lf 999913480378728590) (lf 7748434226463977652232) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114456239) (lf 9224254824853300346902) (lf 17114456239) (lf 17114456239))) (node (node (lf 32437673631771) (lf 9150395792063801491480) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 801729253887852558) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206549) (lf 1098969577939697676) (lf 134705007206549) (lf 134705007206549)) (node (lf 2040025) (lf 7748398213060121411620) (lf 2040025) (lf 2040025))) (node (node (lf 270361) (lf 9150539909450900865052) (lf 270361) (lf 270361)) (node (lf 4228341807) (lf 945846092506480676) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139035) (lf 801732002666921998) (lf 138003542139035) (lf 138003542139035)) (node (lf 3482023) (lf 7748542331546732412970) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349391) (lf 8855274919476792344620) (lf 26941189349391) (lf 26941189349391)) (node (lf 6040420427) (lf 6272559592575707807752) (lf 6040420427) (lf 6040420427)) (node (lf 1712289) (lf 7748542319452104507412) (lf 1712289) (lf 1712289))) (node (node (lf 117110136316053) (lf 9297969740255699828752) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 91268592967688) (lf 134702322573461) (lf 134702322573461)) (node (lf 16174948557) (lf 5682236762817187397644) (lf 16174948557) (lf 16174948557)) (node (lf 1990867) (lf 9224110711864247484442) (lf 1990867) (lf 1990867))) (node (node (lf 119859250970779) (lf 7379409283991684235292) (lf 119859250970779) (lf 119859250970779)) (node (lf 67623924883483) (lf 765693303332282388) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038163) (lf 882782500026875916) (lf 14967038163) (lf 14967038163)) (node (lf 139105067163867) (lf 909817291930681380) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 125355869667493) (lf 6862972508620426952734) (lf 125355869667493) (lf 125355869667493)) (node (lf 12819226783) (lf 11140956193) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 7748434229762512535566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 909824988512075826) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43433863553039) (lf 7600743184681767469072) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719401) (lf 9150666019036560490540) (lf 3288719401) (lf 3288719401)) (node (lf 51132458688525) (lf 6272586614173472079880) (lf 51132458688525) (lf 51132458688525)) (node (lf 16711983273) (lf 9224065673668950442006) (lf 16711983273) (lf 16711983273))) (node (node (lf 10671562903) (lf 9298086833846011674640) (lf 10671562903) (lf 10671562903)) (node (lf 11437260579666835947542) (lf 725157614727577612) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 133055538430163) (lf 7748299120674179547148) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576213) (lf 7231925402294775332890) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 7600833263271384809500) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816351084699) (lf 801729254424723478) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 7231790287708884205582) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019293) (lf 882803394640117810) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11879653543) (lf 7600896314765679738910) (lf 11879653543) (lf 11879653543)) (node (lf 1548449) (lf 945849388893880362) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 1098956382189486094) (lf 16980353237) (lf 16980353237)) (node (lf 3522863) (lf 1098986069003436100) (lf 3522863) (lf 3522863)))) (node (node (node (lf 927837191354318991) (lf 8043483056850111528976) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686377) (lf 9298113875234985246772) (lf 16174686377) (lf 16174686377)) (node (lf 936861435992506508) (lf 801732002264268808) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772246187) (lf 1098969578610786326) (lf 15772246187) (lf 15772246187))) (node (node (lf 48932092846101) (lf 7526983234382605828120) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655861) (lf 909815644810723340) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 9224065668171392303116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800343) (lf 9002956948562189631514) (lf 17114800343) (lf 17114800343))) (node (node (lf 86441664369572614550798358) (lf 7527109337371195686940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074909) (lf 909815645750247450) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195859) (lf 6272586617472006963214) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002893577273406) (lf 1098993768940339282) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1053944579064430763) (lf 8043735266125826129950) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117111747322053) (lf 1126007667640188996) (lf 117111747322053) (lf 117111747322053)) (node (lf 4649007398023202455582) (lf 9002704743684521541652) (lf 4649007398023202455582) (lf 4649007398023202455582)) (lf 3391821))))) (node (node (node (node (node (lf 1237135) (lf 3539285) (lf 1237135) (lf 1237135)) (node (lf 26941055131685) (lf 9298140884738121613342) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554284229) (lf 1098989368410800202) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967038159) (lf 7453223277486374420500) (lf 14967038159) (lf 14967038159))) (node (node (lf 44531361882121) (lf 6862900443329807499280) (lf 44531361882121) (lf 44531361882121)) (node (lf 3892740147) (lf 8043681238323460374586) (lf 3892740147) (lf 3892740147)) (node (lf 5436465167) (lf 1098969577671262216) (lf 5436465167) (lf 5436465167)) (node (lf 68177238007852) (lf 7748398205363540017174) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 101715094462613) (lf 8043537104443686584344) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 76974471872524) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 7453223273088327909388) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114521783) (lf 765703207124287524) (lf 17114521783) (lf 17114521783))) (node (node (lf 122606218076311) (lf 8855274910680699322396) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107373) (lf 88521021685786) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 9224065669270903930894) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089151) (lf 7231925411090868355114) (lf 2089151) (lf 2089151)))) (node (node (node (lf 11342651529) (lf 3457393) (lf 11342651529) (lf 11342651529)) (node (lf 95119232770189) (lf 7600869300864496861228) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 747675612595994632) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 765693307761541140) (lf 1827025) (lf 1827025))) (node (node (lf 7674638256168252833928) (lf 7895981161854204739600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64325255864341) (lf 107762945105988) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465169) (lf 9224254817156718952456) (lf 5436465169) (lf 5436465169)) (node (lf 139653681889454) (lf 1098960780235997206) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 49480036745243) (lf 7896107267041817853976) (lf 49480036745243) (lf 49480036745243)) (node (lf 33539064422427) (lf 88520216379406) (lf 33539064422427) (lf 33539064422427)) (node (lf 9002984002601856041108) (lf 7748398199865981878284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69827377979483) (lf 7453286336677250744356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 9298140883638609985564) (lf 1319057) (lf 1319057)) (node (lf 8523341879) (lf 141298654036010) (lf 8523341879) (lf 8523341879)) (node (lf 122610245001371) (lf 1098969578073915406) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440913) (lf 9002956957358282653738) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 9150485875051465343020) (lf 11879702699) (lf 11879702699)) (node (lf 1053962173398221003) (lf 5682272789415183171592) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16242262244) (lf 9002956945263654748180) (lf 16242262244) (lf 16242262244))) (node (node (lf 116560313417877) (lf 9371783738148436525072) (lf 116560313417877) (lf 116560313417877)) (node (lf 134702859460773) (lf 801729253485199368) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855378520966094717072) (lf 7231763265011608305676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 945847191548346394) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 8043492070646436053020) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648923) (lf 909815645347594260) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 9224281840953506480140) (lf 1777753) (lf 1777753)) (node (lf 138004481663163) (lf 9224317882944665042980) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12282306727) (lf 6862999530218191224862) (lf 12282306727) (lf 12282306727)) (node (lf 466993) (lf 137450094542881) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 7748515294555805351950) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 9224317890641246437426) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42884040736783) (lf 6198808649475800924176) (lf 42884040736783) (lf 42884040736783)) (node (lf 3288670225) (lf 9371783754641110941742) (lf 3288670225) (lf 3288670225)) (node (lf 100344237589254090412032012) (lf 9002704737087451774984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16711753897) (lf 7453223278585886048278) (lf 16711753897) (lf 16711753897))) (node (node (lf 12282224791) (lf 9372080975723843518480) (lf 12282224791) (lf 12282224791)) (node (lf 12416639143) (lf 738667307118895116) (lf 12416639143) (lf 12416639143)) (node (lf 51132995625029) (lf 747680010911006732) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641074869) (lf 9224173762259030786074) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939724) (lf 6862972507520915324956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029098) (lf 1098966829831716886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885013) (lf 5682272792713718054926) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 1125997774518566962) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416524453) (lf 9150422816960100646942) (lf 12416524453) (lf 12416524453)) (node (lf 1450145) (lf 909824986230177825) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 6272568606372032331796) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 9224317903835385970762) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 9372080983420424912926) (lf 59926403964965) (lf 59926403964965)) (node (lf 712777) (lf 115457378844754) (lf 712777) (lf 712777)) (node (lf 14966972575) (lf 765703206050545684) (lf 14966972575) (lf 14966972575))) (node (node (lf 82209907429036952849072136) (lf 7822131135164449013776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 102266796671155) (lf 8043735281518988918842) (lf 102266796671155) (lf 102266796671155)) (node (lf 12322848423588720623630) (lf 7453250292487068925960) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16175161551) (lf 7231925400095752077334) (lf 16175161551) (lf 16175161551))) (node (node (lf 119309428007061) (lf 7822194189957278826520) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 725162012908371982) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 9224110704167666089996) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654621479094) (lf 945847192219435044) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 8191075032088930599054) (lf 7527172387765978988572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685058205) (lf 765702107411333156) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 7231862345302922264590) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 9002812842170206535722) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 6936768500368374268044) (lf 8855247897879028072492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270217) (lf 7453124191697502322696) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 7453286327881157722132) (lf 1810641) (lf 1810641))) (node (node (lf 46732801155093) (lf 9297933711458680799248) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 725160912994074632) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436416017) (lf 9224281838754483224584) (lf 5436416017) (lf 5436416017)) (node (lf 1974449) (lf 6272631660065350516762) (lf 1974449) (lf 1974449))) (node (node (lf 120407194837147) (lf 9150539907251877609496) (lf 120407194837147) (lf 120407194837147)) (node (lf 67624193450035) (lf 725164212334313492) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232641470487) (lf 7231925394598193938444) (lf 52232641470487) (lf 52232641470487)) (node (lf 69277555056698) (lf 9224173767756588924964) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 3489988645) (lf 8043537107742221467678) (lf 3489988645) (lf 3489988645)) (node (lf 12819325111) (lf 141299190906930) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 7453250295785603809294) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375385) (lf 9224471008630530801706) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112160656195725) (lf 3506559) (lf 112160656195725) (lf 112160656195725)) (node (lf 105015105904783) (lf 9298077842039919706156) (lf 105015105904783) (lf 105015105904783)) (node (lf 128657491869899) (lf 6567716504954852261896) (lf 128657491869899) (lf 128657491869899)) (node (lf 16443547845) (lf 747682210605383702) (lf 16443547845) (lf 16443547845))) (node (node (lf 47830836387863) (lf 7822338300747308433424) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 909815644542287880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6040485971) (lf 5682263784414951669772) (lf 6040485971) (lf 6040485971)) (node (lf 68727329169461) (lf 6567806586843004485658) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 9371657643955939688476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 1125988427461771284) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401625) (lf 1125976880844734476) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 801734203300790314) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 26940786647049) (lf 8043591150937750011934) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564861) (lf 801734202965245994) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 7748542316153569624078) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 7748542345840383574084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 96217938927759) (lf 6715317483540607893520) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849541) (lf 7231862342004387381256) (lf 121509793849541) (lf 121509793849541)) (node (lf 136354744303784) (lf 9224110709665224228886) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 963870386419859607) (lf 6862891440528599253016) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292339) (lf 91270270779404) (lf 12819292339) (lf 12819292339)) (node (lf 64327403610181) (lf 6051225687487578062860) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513108) (lf 9002893898167406329882) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 34636696870935) (lf 6862999529118679597084) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 91270270894106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 6567716508253387145230) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 1098986072358944836) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 32438747504683) (lf 7896107270340352737310) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613893) (lf 1125997771565187105) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 6051225691885624573972) (lf 6376087583) (lf 6376087583)) (node (lf 3473729) (lf 1098993765584830546) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 9298077839840896450600) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 137449758998636) (lf 5436416069) (lf 5436416069)) (node (lf 778321) (lf 945847191145693204) (lf 778321) (lf 778321))) (node (node (lf 114908697059469) (lf 6420241635954756255760) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053390700723) (lf 9150566947541339553850) (lf 133053390700723) (lf 133053390700723)) (node (lf 14966972619) (lf 9224137723566407106568) (lf 14966972619) (lf 14966972619)) (node (lf 16174932143) (lf 9002812831175090257942) (lf 16174932143) (lf 16174932143))) (node (node (lf 7969822190145161576584) (lf 7600869289869380583448) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 141298385403918) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771093) (lf 909818393589792780) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693423836756377656) (lf 6567806592340562624548) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1318945) (lf 9298077833243826683932) (lf 1318945) (lf 1318945)) (node (lf 16980091037) (lf 882795695575695396) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439131) (lf 9002749776382260445198) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 882798992701292586) (lf 2105593) (lf 2105593)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 7379535393577343860780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 49483258363979) (lf 9224011622776840503304) (lf 49483258363979) (lf 49483258363979)) (node (lf 2105561) (lf 9224173758960495902740) (lf 2105561) (lf 2105561))) (node (node (lf 46182978224149) (lf 7379508356586416799760) (lf 46182978224149) (lf 46182978224149)) (node (lf 134702859460787) (lf 738678858701897736) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948559) (lf 1098953083654602760) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 7748371185964799000602) (lf 16443662547) (lf 16443662547))) (node (node (lf 119857371906203) (lf 6420178592157042720796) (lf 119857371906203) (lf 119857371906203)) (node (lf 32439015923739) (lf 91270270844948) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384979) (lf 9002812825677532119052) (lf 14564384979) (lf 14564384979)) (node (lf 140204713140459) (lf 9002893903664964468772) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 125906229502117) (lf 7527046288075924013086) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 115459862306898) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 9224137726864941989902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490073) (lf 9002893911361545863218) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171471) (lf 6346364587667236257808) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 9298113870836938735660) (lf 12819226767) (lf 12819226767)) (node (lf 51132458688581) (lf 9224047651573859532808) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175112393) (lf 7453178242589612261398) (lf 16175112393) (lf 16175112393))) (node (node (lf 47281013456919) (lf 9298077826646756917264) (lf 47281013456919) (lf 47281013456919)) (node (lf 1499191) (lf 1098966828892192776) (lf 1499191) (lf 1499191)) (node (lf 1089990970954121427) (lf 6567707499954620760076) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68177573347380) (lf 765696606296424474) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 103914386186389) (lf 6862963500321660567580) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911211163) (lf 141298385469462) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 747678911533580302) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 93469629317162) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97318121824421) (lf 9297978755151535980574) (lf 97318121824421) (lf 97318121824421)) (node (lf 2105535) (lf 909820591874850858) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 945833994321805326) (lf 16980353243) (lf 16980353243)) (node (lf 3506473) (lf 945863681135755332) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13892837519) (lf 7600761199080276983824) (lf 13892837519) (lf 13892837519)) (node (lf 11879686289) (lf 7822338320538517733428) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 9002749773083725561864) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925291) (lf 909818394260881430) (lf 1925291) (lf 1925291))) (node (node (lf 48929945346069) (lf 6641539518842936737816) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292311) (lf 882794047046451212) (lf 12819292311) (lf 12819292311)) (node (lf 64327672045589) (lf 7453178237092054122508) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114800371) (lf 9002920919765170602010) (lf 17114800371) (lf 17114800371))) (node (node (lf 52231030431771) (lf 9297969746852769595420) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124061) (lf 765696607705710618) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278171) (lf 9002686725987477143566) (lf 51133398278171) (lf 51133398278171)) (node (lf 2089087) (lf 1098989370893828170) (lf 2089087) (lf 2089087))) (node (node (lf 102816082665643) (lf 9298077834343338311710) (lf 102816082665643) (lf 102816082665643)) (node (lf 5100863557) (lf 107762944933956) (lf 5100863557) (lf 5100863557)) (node (lf 8523604047) (lf 7453178241490100633620) (lf 8523604047) (lf 8523604047)) (lf 3424585)))) (node (node (node (node (lf 39585103151113) (lf 3490145) (lf 39585103151113) (lf 39585103151113)) (node (lf 90673421238059478307651596) (lf 6715425585324827770924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286921) (lf 630578721870413832) (lf 5973286921) (lf 5973286921)) (node (lf 1056857) (lf 6567806583544469602324) (lf 1056857) (lf 1056857))) (node (node (lf 6493974569610265067656) (lf 7379472327789397770256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64325524299827) (lf 88520082333708) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 801715507710803976) (lf 1712209) (lf 1712209)) (node (lf 139654084772046) (lf 909809595349286934) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 50029859676187) (lf 9297969744653746339864) (lf 50029859676187) (lf 50029859676187)) (node (lf 9150418326558640242840) (lf 801718807654973454) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134704470204565) (lf 1125991175703969804) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039993) (lf 765702103854563364) (lf 2039993) (lf 2039993))) (node (node (lf 270353) (lf 9298113862040845713436) (lf 270353) (lf 270353)) (node (lf 4228341791) (lf 90170758889508) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 882796795959738382) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 909820590465564714) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24191134990349) (lf 3473789) (lf 24191134990349) (lf 24191134990349)) (node (lf 34637770743823) (lf 7527172396562072010796) (lf 34637770743823) (lf 34637770743823)) (node (lf 6040436811) (lf 6567707497755597504520) (lf 6040436811) (lf 6040436811)) (node (lf 9445732885817342951584) (lf 909808495837659156) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 117110136348821) (lf 7527091316375616405520) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 141298385354760) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 6051171644292049518604) (lf 14027432081) (lf 14027432081)) (node (lf 1990835) (lf 765703206453198874) (lf 1990835) (lf 1990835))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 765700457271476244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 9002893890470824935436) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067032763) (lf 9002920925262728740900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125356406538405) (lf 7379481342685233922078) (lf 125356406538405) (lf 125356406538405)) (node (lf 17114325167) (lf 11141128300) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 801718806245687310) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 9002920932959310135346) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43433863667727) (lf 7822104113566684741648) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 9298276000423524368428) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710733) (lf 6567734519353361776648) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369576617) (lf 747687708163604502) (lf 15369576617) (lf 15369576617))) (node (node (lf 100615985504407) (lf 9298113855443775946768) (lf 100615985504407) (lf 100615985504407)) (node (lf 1396149973103861782) (lf 725160913262510092) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 133055538446547) (lf 666609717912698892) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664576181) (lf 7453286331179692605466) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386137229) (lf 7822194192156302082076) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001260109995) (lf 882794047717539862) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564384969) (lf 7748299121773691174926) (lf 14564384969) (lf 14564384969)) (node (lf 68727732019261) (lf 909824992404389938) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416524455) (lf 7822257243650597011486) (lf 12416524455) (lf 12416524455)) (node (lf 2105533) (lf 93469293772842) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1125977980356362254) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 1126007667170312260) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187857) (lf 9150287701274697891856) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 9371900851529957670964) (lf 16174686353) (lf 16174686353)) (node (lf 990906280989769868) (lf 882796795557085192) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930637) (lf 1125991176375058454) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252200188107210772) (lf 7600770210677578252312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 945844441829752844) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 747687707492515852) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114800311) (lf 9224317877447106904090) (lf 17114800311) (lf 17114800311))) (node (node (lf 86441664369572614550798350) (lf 7600896313666168111132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107765) (lf 945840589646340122) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 6567734522651896659982) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720445434923302974) (lf 1126015366704611410) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 128654538801323) (lf 8043744273325080887326) (lf 128654538801323) (lf 128654538801323)) (node (lf 125908377247941) (lf 945866983227408458) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 9224065672569438814228) (lf 14967070935) (lf 14967070935)) (lf 3539277))))))
set_option maxRecDepth 524288 in
private def p40028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c7fd913d0c8619a420a8baf090a0c84209852b0e1e2eee16b828887d715cc226411787d60f5c80486bd0b5a0d7414b82f3022d2dce3cb87930c6e18a41f283d705f6151438746318cee18a47fc87970f2a18c41ef83d7227640248828baf16e62eec5e2913d0d760da45e685b7201544f63cb879307ca0f5c385870901da0bea805c33b0b122a5c8058a98a2771e4c3cc86770d3e1a84129823b090a3fe43cb8ffb0d8a1c2c1798b1716ae44c45b94ffb8f2e1e4c31b86290d7e3fec38551398b5a113a89bc58b087d44d60a0803e92af255c01c889c916b22d4466805f111544ce02d805d1385232e4df88caa26305b4033512f833602b41848102a25b1b743748646a25709dc0514117827a137c3058194804f009c08b5129898a09fc0525127872e1dca850c4b32141449625d85d50c7d1aae3c886aaa24706940708194a243130c0514169834605a2874c6bf09bd1d961c18764a1b3192c86c47eb8c46189c23f45cb8abe181c25a863e87471884874818086ff0dfc3c6825b0d060e8c3f585caa23f066c1bb8121029d439e31986230766439a88ec54f019e03fa3b3c19f0072173c0a945cb8f1a172c3678766a2371adc28884dc8f530c342ad86210f5203fa88cc5630229445e18581d4a22b11c40275113815a1734870511185f61afc384510f90561eae41087aaa21b09ac258808c88cf170c233510b8b5a1132884c20500a5441e28f8406a20b1acc881c6490c8d440631d86290939405e328901695371744875876710821f0e41087c293531acc323498d8d72191a3f5c83b0fd5258e3278646929f258c4d4898d0246253a4b1c96313d6047c54d50ff8ca208e23e8c3fd09051e863d087d092c7048408e8a0891630cf40f9488392c6220c01e88b092c700e401d89628f7b066c3de50fd8aa6066c18680ad0f7b040c3de814ea1f7194c20450f98ca6101a87bc19d0ba202ac87547d590521f52870c19d21c143d61e681010fda1ece41987b2a1e71fb41e650978f321e4c31d90970d4943c60ce8103012243be3d988330f4d43b633a844c8fc320e416f87a10fc11f7e42387dea117066c08f85ef211605423dbc8210f6d43ae1c18152a1d31f1c40b47a98f6620cc40d479d8f3a1ea2873c0010329439635e84dc8f8f211c3e350e38052037482850e182061ef40a950df8ca206fa86ec2c90ca2030401381bea1b71e643cb83e907ca07ac33550858a3e421286cc42b08091eb63d087ac9ff319dc7fc50d78c9a1e643cb81db0cd51ef63de883d0f61209e3ce88268ff320a43fc50d5815214a2869c1e9037920ee41e883a8f731e843dc50d1800e4142867c6c5052d43363618361052d432e1b08134a19303cc00f50c7855606c2862c585099d430e3c9860d0c7d0e8e1d182fd079943062e385e9217542fe13a81b303d542f61e687170f361fb2856c4bb215942ee8458152a12f18a43c99096a173192c204481f8c42207c27f50ab8f161704396877b8c4242ac3bd50b78c4240c4855d079102d21160d185d921551e8e3d18845206141ee83d877ea16b068c1c483af07d920c61db883093db27b42da50b38ca606fa858c64d037d42be1368234a15b0ff4218508784de013409a83b1210d42ae300863ea153159429250a7896a18048518a690c7e11042b2840895f72bdc57d83eca14b18a431583ec88f70ff42ed847aa147174c2ea8408a143110424e509f8fd60f3284ec22d038129a625a849c93db136426d86c10b7126fe4f6805d00b626fa4f6c9ed00b229a284dc77b20f741ec1e6509986321c3a84bc49d0cea1a8284ad09305f520c641890938d7e0a52848c6bb0e11423e19c8288a11b1534845507f8f42208a418c1c305f50e9e1d3907e8f371e6c418508b8c421ef441e8818a11341840a647d9907a1f62843c1f7038a0962842c6490811420e0d185e30096059a40fc819100720f4401479f8f3e207c31050818c4a127283fc2fd20fb0f34818907b8fd241e64238844a0ef3d1c2c38f40a0eb0cec7c35073867a23e2838c64b080d41be32981c095db2bb457483eca0db0e1c14a506b8d76191a834c6b52099419e0d99065871a0b32831c65308f104460d28110831b06840c650618f860f343cf87f096772cdc59d83eca0bf1e0c3504ba7974a2e9c1f6505d857e07640df505981824164063505b863641662b49050a0af0ae40604b41967e2d041f650558d86191a829c1a50ada045a828c1a5022d413e0d083b30319413633d8646a07b1aec81e504b8cfa191a824c6770c8d411e33e844ea08b19e422750438d8640ea3f1c8470fc5410633a844ea07f19dc1af8202a07b194c81dc6730c8d40e635e902aa06f1e043884467886a119a81ac7810ce61a7a819c45108791dfe3c585f70efd1a1e8168686a0631e2c3bf502f907a1ef2816c7910d560f3441388290fdd40ae28784dca0531af426f5027844e0132812c2050099408e3288646a0431afc323501f857a407635f82929013211c404501b8d7e1c3280cc6bf052d405e16481c0a0131af4804501582da04aa809c6c10c8d40462388408a01f13a4267500d828204a2805c6cb050d40263cb879307ca0f5c384870b0a820bea803c141017140161518286a007143c063500188b210f27ffc21b08be3ff60a080449ff71c2417985449ff31e643c9824d0d413fde25682690d55) (ReplayFast.packedGroup 6 0x435c118462980f22afc31487990f2e2d5e33581c5212d2afe0f6862907d20f5c12c87990f264402314c0790f2e1e4c31b86290012001c00090db03822d5c888854510461af438582b905ae2afa86dc07921b52d5e00380090a56444255fc3e907ca0f7c1eb8b57157e45d459d5101a2021a92922c1ed00f21e643cb83e907ae425c12c9243838a19aa920c20f035948fe35d903aa47b19ec90551118f2e1e4c1f283d722221c3a90cca99023a269a03cc6410f321e4c350869f243218ec3148078a477047c4db52398b0e133a91bc79b103148d627483f8a467055402952318ae61cc2917c58909a148a614c908aa433045c32087990f2648a43c986410f321a843cb87930c8648624e8c9e113a2034447c522d88e2112a915c483089948a690b86a0a44f1d5c5275225844e06f2911c17d0f421882910c52b09a1487e2b9843ea43b0aac0d7521b8b0a10f290cc1c90e1501e603c849ca42f1e643c983e907ae096424d869ea42b0ce40fa52138a52136a908c1cd0359483e41d8816a41b114421d520b86c6080a904c4410b65481e1ae8202a40b161426843c7833e206c40c879d0f66023c1e3810282c7058c0b3838f0189480e2e985b8a3ff080c225807b23fd48061c98234a3ff0ef40c951fd80620c6c08c51fb8d8216bc26e51f9837a47de10281f2a3eb0b5c8cc51f3827e04ea8f8c45907f647be21e91bb89c246ea8f6c4e10dad47ae3268646a3d316bc8cf51e7814a01428f2c38d04da0fb28f1c7530e96175c8de4b0196022bfc1f64b85970a2e041f6505f8ce6095482f51e18d6a1bb43a851df89d21b5a8eec4e91c35476e22f84591a2947668cc81bea3af36e420d8c2aa3ab194c0e08295040a45a28e9c2bb052547460f382c121bd473e09f8044a39b13848e5c573099d472625f9118a38f13e48e051c58422010a8e1c41520e1470622c83faa37f1d4c3a4838b0ee946f61c88774a36746cc02751bb8ae613728dcc41b22bd46de16b8284a36b15cc81951b3872608c28d8c57309ba46be27083faa35b142c26e51ab8c9e143420451a98d82469e339917aa34b16542d0863ea347193c20251a18a1a136a8cfc6c109bd467604a804ca28b055488e81370186031c1a7835b034245128cdc6732319466614c8284a32f0d8488e4401882a10028cac3210511464e3398962a3230c8488e518f826e068c0ae863ea31b1ad4881518b8b0e10fa8c4c42308fd461e21590708e9f0c343f9474d8e9e19143a6518580d203740ca48019002206a8c1c2a30361460622884e1081145fe3259071080a15742ed863ea2fb083c8aa517b8c96191a8bcc573087945de10781b0a2eb03cc06c5173904e1aaa8b7c34f22dd45c625f80a4a2df0d6c1f6516d8ade03128b5c2c5038145a619081f2a2cf20bc41d8762a2cb194c8b1c477081145861dc8194a2bf11641fb515d85320a1a8adc4e105321bca8acc4eb07f5455e16b90cca2ab07cc0d890ab864242aa8a9c3950ee945461508284a29f13b4266514d847607c28a5c4eb099945260408042a28f0a8c1425145862e0fb24b1c6b512c5450e15081b0a2830cdc89fc28703e60a6410281c0a27b19cc890513b870e08d2897c79f109d1a163aa86a90d0944ae5d784e50c411f6e12087db0fdd44a6108845f0d15449e36183610529448e3678286a2431ad4811511d82aa04ea889c45f087543f60b5813ca1d71a9c2b98485087d430614c81b0a177161c26850ab85320a52845c155018d42260cd90baa013066c8444b738336430254dc3a121551ea60ce87a8908f066c54d483d8b8e422a418c311106120ce2aa91129053173487e4823a0122dca410c555225d009e18d8026903b067488e47658f1a1d923fac19b21d51c5e3c7871682a3066c0a8414f8336053a0a6c19b0299054e0cd81528efb1e2c3be47798f161de2045c19f01151c563c787148123067c048408d833e0232081c19d020503fe0ce80fe8203067408047638f1a1d8a3f3c7f50fcd1f763fa87dc8f8b1fd43e248139042204a3fdc8210ff51f3e41087ce900320a440047db90521f6a405c8331015201641988048fef20cc3fb4811907a20423fec83d0ff91f9641e87e4901f211c40746219046188240dc81d0c41206640d8620902f206431047f1902e18821e6c7f107991fbe3f783cc82fb06640be417f833205fa047c19f011d06060cc8180a23f182c89150a18c0242823cac795224d44660d3912aa21b069c89050bf834a4462856c19f2219420e2e3911ea0ff15948565067862a42fa23dc4bb08f5402e18a9066814f069c05340a1834e028204fc1a7013d02960d380a482cb068c0b240a3834e028a0b1c1a302c5059e0d18166832b06840ca4191834206427fbc7911fed04660d28118822706940894115834a04523bac7950ee9063e0d0818e832706840c947738f2a1dca3b8c7950ee11dbe3ca876e8edb1e543b64ffb834e44a27fcc39321051fb60e983cd0fda1f4e41987d28fe70f34310907f0fe51fa61e683410fc61fa25e6c7e907992ebe1e687f50fe52c5e049805095e30724101463186761cca08bc7990f2e1e4c31d862907d20f947fc86770d3e1a84242823b04a6127431881171ff62dcc58b913d0c8619ac5d78201000607ac55f822715e22f160408064975f1e5c7fc87930f3219dc35082530c761a7c314849d0c62)) (q (ReplayFast.packedGroup 6 0x49a9c1c317017a15a408c53818cee1a8a9bfc5d902cd4df62a585f10c414dee33e844aa6f309dc05345198ad21482289c5130a320db29bbc20f03e54dd633b825304054dce22684b3089d4dc63b8838b05660a529b7d11f0ac603841e88114a6db175423f536b88be10f231dc6530c754da605c8121050d4a361ae82b9051e0a543228643240e08040df826d076e0894946536789c2031a9b2c35d25214d8e89c85ad049f191426f4245849e09141695361852a0c3c14b535f88e211229aec2a103620a1c102832104014d6e33c91bea5a3111422092d0a5330ebc0e0929921bd49ce25986c1231e1b048cf927309b94d662809070a6af13ac26753558a0a14e426c535386aa0bbc14b520b8cf6094c905535183b619b29a7c1a7009d4d3631e863308f24cba9a5c36302694d2610d81aca68f0934351534587ba0f9c1189330a687068c0d083dd07aa49fa9a0c53109a14cfe31e863322f6120a99ec1a70342094c99dc49b00f94ce61908134a66f03045a453358eae13e415586d6a6670f8c1ee83e707aa2c042d68ae4a663069c0d1804ca65f069c0d1804ea65b0a84143532b8e321bc2994c6bd0c8d4c9e35e917aa64b069c0d081a300fa11040275323829e05f43e387baa6430f8c1ee83e707aa2c042758af6a63f1ecc879531d8bf60eb40bf531b87061d8a98cc6490e3219ba98bc20503614c5635c8292a6270e741e6531189c20a64064530f8d860d243a552e989724ba2986c2b921614c2e09a85d902d108de33583190db61afc167423384660f6c11b5309891610ea983c26b09621aaa877c30d0ab60404877808ea60b18440ca40eb8d8a03ac14b904fa09e0ecc0c9853f260903ae36283b901d6064c982c60509bd4c0e2c484cea60317642db52ff845608b416952fd8cf241aa97dc6750936112a97cc53109994bde27080c2a5eb089c10052f38bae1dca977c22125dd4bc60ed864d063206fa977c22503b619340fb81cb075e06fc18782d28903193424052c3844e4b0a976c64d24754bae32889a8a58707fc10091e525854ba6138807301454b9e27483faa5cb089c24152e38cfa0efe1df83b504054b8633e83b7075e080a96fc74d0ea61ad43ba52dd8ca619f495d81c1037a08041c292c6a5b70e2c10052d98cfa4b5e968844aa5ab17fc1b6855f0aba43e2969c5cb0c0e43e42ae836ca5a3194c87d844d080a159430085d3096a0db294fc5ff253d4b3e22d83f6a587089c91292b725860702966c7570dad483e9078762a58b08040ff81bd03824aec1c292c4a5870e1496152cb8cee07fa964c36302754b1e33e929103fe4b161d892c384de0b4a960c5e302d14afe2288040a57b177c0b452bb83820c540de52b983ca06fa95bc227244a0c540e0401d8102007295ac5db06d94ace162924ca56306f41c681be8903076c0de447d890218bc23e52af88360fda956c4b901494aae2c2843ea553180430384dea54f080c1c381fea54b090c13c81fea54719dc10052a18cee1a9a94fc55f0c7d4a7633d824d24154a6e1a68200a5330c44947529784064a3c0ff40eb877203ac94ac60b03294a4e33b824d252649dc1d9800b032949de33b9276a527183c30886a6a52319f4100528f84ea0e1c169528d86220b4a945c4f907f14a260ed866ea50f0014559528596de050459b52838342068c1ae8134a0af068c0d29056a5030d7c2db527f86ce04d293ec009175549ee0d181a5018549e636284daa4ef093410152758c16063a939c55d24e3181c1b6526f8f021c22936c745052d49ae3618294a4d3116421d5267876618140998190962f0aec148409381262c5c027926587260592931c27103fd498633c844ca4bf150492ec6bd09b50bf61cd82fd213d496e06f811492b30e543b9487390e600e401e889e90e7256401d8872a4b315bc08a52578cbe191a32bc6570d22191a92ac7730ce646343ba524d82be0302293c1150232436429385290a821af42e984de8dbf1b7c1c886470ce61dca921c4270cdd485e2d5844ca3cb07fc1d88200a34b18bc31686230012151435e918f22fe17642ef84dca31f17542ed84dca2ff014c0278277014945be3168161228b142c892c0c701860c5c82850b59d2613a4747407980f24792853c0792289211603c917e8f3301e48c7479780f246923c9c07922dd18fe03c91248b9701e42e543ed80f2429a1ebc07910890dbe03c90b486db01e431f42d380f20fb2168c36d079e0dba08bc2d307b20b4203cc3d7249a191408b87990f261a8490b879700f2490a1f5c45107d5494e90c8a0692ef29f448f80ad12ed494608f898aa49f0cec538524d87ae01e4533c6750c8d29965328a670e4e298a925c47121b1492610881f0a48f17ec1d6877aa48b1b04826523b8d764132544c99513ea047454451d58b5e04da888ca3912b604744db5101a476256a86dc935137604844da4a8185462a0286bc05b0875425e33d836304012d5e2e88152957f0544411d0ad0f3a1f0231bc0f50fe518a6186855b0e2e1aac413883487d31b1414a43e583e61a0c39843df867a07d21ebc0790f321e5c1f483e507be0f5c3148117174e00245ab46298c5208148a686368c77143c2044637a48a00040038abf0c521e643c986a10c8a07b41ef83e9046201e43cc87970c7618dc3358669036610c48ea8822957f07b41ef83e90c52) (q (ReplayFast.packedGroup 6 0x23cc04483e3032e068c1ee833f135e004413383090786253c4048a030f2212c43af839b13aa1bfc502880b21e2024405480ab0f4e273c3cd87d30e2a445c36381a905a9202e1848267002206840d183dd07ce00d401b814121b6040c11c87b503521f5488b475f8612099c00883cd0ebe1eac4054809834e068444881970d261a544fc807d1386129c899839d15424e6a1e1c8f30612069c0d0811d1122099c0088377032e1e2c1d0875f175e0f340a088510f56024430b877c867f068416e811d034e22444798089032e068c1ee863310120cfc1e18301061a0c1c4ea8a05139e198c50184b10dfe253c38089ff0be61df4427879f12020fd63718774867f0b7408e8809034223cc0d1833f078a0e741cd83a1138627544a786951406254c34d890107ea27c4382925692a70f74319877310871b943ba48078cf61d421fac1a70342224434e89f907ea1ed4376c827260d0fd60d381a1112212bc0cb88390f5a4df438389fe867f0b7408e8809034e06844488089032e068c1ee8633067e097c13589c314061a4433286970d2a27c44fc894f25be12bc2fb87730efa2404897433f85ba047440481a7034222441bb88f3032e43cc1e687b30f5620e44f8833f0cce281219fc2dd023a06841fa89cf11e6069c448819710120ddc87987b3079a1eac41c89f10cca280c3e18bcd0fc62ebc403884307ba18cc19f87750d8e1bb44fe85cd10f90fd60cb82dd023a20241bb90f30f6623cc05583f5020521f6056876707ee13fa19fc2dd06ee047404481a103460f741f38901140e1d943b186cb0d021b1c4e790db201606cc140823103da0cfa41cc013095e2036081880b82820242404c1a10f221e3c501866314090fd60d082dd023a0f7431983f50f1a495450343f585ba068408e88f3034e224400989f101560ddc0448639032e068c31e8633175e43cc1e688070f661f0c07f8767151220244fe83f507fa2fec23c865f0cf2191c8c686c10a41202631e86330b9a054c01a848307de4d0427d475f8022099c98f810285bb068c16e89a70ebb18cc1ee92548dcb1cdc88242dd8342068c4a3839f11e60de416e89a5061a156c3c681a3034e21f404481a1032e1c5c416883920f22ebc12f826b12da268c34a8779129d160e35f8579852e1c1c87442dd8eaa23cc16e874d0112068c0d3887d0342251c2bc8adb002600444c8866712a515e60008003165605b45b443358066004456d42dd8342068c4a388f30112069437f86fd12f60a4607780cd0f022da2044c1a103460f7431981a50e4a1dcc53282dd0dee1bfc37e80ef01120cd419d833d11e615e408e9219134225ec06982908af306840d280ef0c660f743928773140e27544ff80d105232d945ae8b5b0eae0a4433b86e516cd0cd60d081a501de18cc1ee87250ee6278c54c8a911506034c5b287570e322d9a044c7250c660f743b981a1032e06942bc85890b060cd43ac88f90f1a022408f875d13a227842a785359032202c29a40898f1a06840d280ef034e065c0d1893b10e225e44c180cd06020e942a7853516ca2034404875f0f722f343f8808902010cd60d081a313350b76532863307ba1c943b981a103460b7419a899b82460484395894c866b069c0d18965066a1d7408f88710962129c4c3869312fd0cd619a87589313069c0d0888704d627924b2c1a10346279c08f898891f306840d192508ebb069c0d088870962129c4f2869313b91d660d081a3034a23bc08f88f8866b160c2bc8197246d0ca6856814101fd0b763928a650c660f743b981a10346494c19d8329066a1d6416e89a5023a281216ec8f3034e065c0d1878f061a156c38b882d106a20e43ef8827175e1d7491b939d023a17e42fa817110fa266c4d082dd04be1a743838964a73b069c0d08891260e097c501869513851d760d381a10eba04744489307094e280c34989f88ebb069c0d1887d260e129c4d1869313351d6619e863307ba1c943b981a1034624044d387590eba30545ef93998cee4412480c11d0ba2281a479c1a103460694480811d11e548de3c7830d0ab648dc38b5253834e06840cb81a3034a278c4618a99130a249454b878d0ba20c342ad8717106a20dc4139307152a1a4c54585f9094e1e7a532c63307ba1c943b981a70342065c0d181a5129e1e2c929939913c6230c54c8985124a17ec2e8939d04d6099c12f8a95142a299433186650d2e2a5c5438a8b0ab6004c257805b10360f1c3ce814101154e760d189850c660f743928773153217441c181a113c617ec1d6878b032e41f40d089e30bf6069449281a711861e2c0cb8309061a285454b8663152a12c433386ab150e20ac2ac879ea737023c3ce87eea4a706840d1872d0e52494a9ccc1a103461c9c928d25113d14e5e0d381a307ba0f9c0278238a72b2df4572845f170d4c3e17886bf05261afc17886730f024c3c385903706324e649ca874906aa4e5c9cd46e58dca191a9cdc5ff063215840e5800b0492191c2a282d30dca134c93d864d05a94e66339878105e21afc9ca8355261e1c2c371939703960924169863323794e5e17886bf0f021c2c339865d0c8d4e561789018a61f0d24987839105214e4e1368238a55b014c027800504464ab29c8c5d902c94e3e2ec9264a71b0d1c14a538b868a0a529c4c20d03594e1e0ce81990a62035a9c2c19b0332) (ReplayFast.packedGroup 6 0x52449e801308420fbc0b9894b0cc600cc56d81758f021d320b9c6c7034206940d188e90c7218cc18686c9020643544a141498d8e051c0d081a30eba25340d38865034a23a41f183dd0cc219944a58933061a1b2c0088267222e24e408181a901520b520a3c1a1034a068c47485590ab624f4330894a828b02340d08143024604840d1875d129a0de43c681a710ca06944748089032e185c25384af128224f434986970cc2253c49b894b0742097c186909a811b050c04481a70342065c0d183dd0c661d640a3893b110e0ca40a48965061a023430b84b1094e27944ee86930d2e49544a789bd11f20eac12f8383213502360a18759029225942ad830d065206840d181471276171c0d388870112065c046894f0bda1e7c310884f0f5a1ee40a2877d078a20e40ea89d9002219944d6408d8652050c3ac814912ca156c0d081a3028e24ec2e3819702ea18843dc87ad0f3e20dc18681a7110e05cc4ee83350d2a1d744de871511f2097c02e86c9107202344ef82dd13b10cd60d081470652050c3ac814912ca156c0d1893b0b8e065c0ba879f105627944c486aa83ab1ee43d6880c82eb051c0d081430bd627740b9c693028b051c4c481a113ca050c3ac814912ca156c18681a31276171c0d3888701121d7498388f9105620941c187ab0f8620ec0a287650d8e1b24365867f0d02277c4e389db03aa436a0a4c3290342051c0a181a302ea05240b985e90bda278437e894e865306840a3808903460f74319878b0f1a2aa44a7884313d105260d0814702861d642aa855913be276416e8661131206844f28175034e221c33389ad002202443d5814885bb06840d38887034624ec31e8633006a00e43e889da82eb06840d38887096212bc4f2866113b105ce0a181a10346051c49d85c7034e221c3ac81970f3e205c31088410fae40bc40187ad0f7205cc4f286630cc226b44ec8267061220e20b9c1430342068c0a3893b0b8e069c443875901120f7431e86330d5209ac0b986c70eea23e43b2867f0d02276c86d817513be07544e3830721ee20e401a87d113b107560d081a312760e0c0d3888707c60f740ea803516ae0244054801105aa06cc4d641d587ba18f431983e70472120c32681b307fa19b20bac1a1034e221c0d1893b07ba0f9c05686cf0fea271c01a8239035206cc4d68011061207520b9c1a1034e221c0d1893b07ba18cc98d89e90eea1b8437189df138e0c1c1be883910f9051e0d381a30286047c4388175130e12c413581a102e6253c0a385ef01120a463be9173109905de1ee86330ce64b7a0bac1a1034605cc4a7878b028e069c0a1811f10e217bc3ac8089034a1d743be88f90e9a212c42788510b8a305c3cd817512ca198c330833512a105d60d381a310e2065c186855b0e2a1e7c3b084a7175e25fc12f869712cd05ce0d381a30286047c4388089034205cc4c386950d26259c03e80590f022caa0b9c1a30286047c3ac8089034206940b989650dfe1bf4148897882e7069c0d1811f10e212c413587910bde1d640cb855b02e6068c1ee86330b8a262c3b9873703460f7431985c50b82262c4c0912d0ee905ce3cf814990561aaa0a3c1a70346050c08f88710eb202240d083c5075a05cc0b783a9074a253c4b389790d2a1bfc4c38965096243bc008895103861e045e441438342068c16e89e302862a540a383ad0752253c34a8a62828f068c16e89850342278c0a18a950eba48641c185d1034a249419f8a970ab60c341e181a7118602240cb8147129e17ec3be884f10a21e7c5d784a704be2a2c34b8a62828f069c46181a113c6065c34a869314c62a2c12f85f9094e1fca0a2d1670e29050e0d282dd124a0cfc54b855b061a0f0c0d18985034e230c0d089e3032e0f7431983e704d612c40bb92190ee61dd435a8149028a0df41c08143028e29bc51d90f10dd6004450a81b3209a08c20a4c1a113c6068c1d686e5129d05160ba84b104d61fcc1e6814502921eac3db90ad02da03fa0bac26b02e905de135855b061a0e0c1fa817582ee05d40b883cd0f561edc19443f587061744258826b0ab60c343f9862102e605bc3d690ad02821ea219fc3c305ba069449281a3130a069c46181a113c602240cb83dd0c660fd419f830906020c1c50a8a8314de198c37f8a95129e12c42fd86150eea199c90c8a870ba215649234615834a24940d189850342278c0cb86c70dce1b8c54792190b9a155490743c385ba06844f1808903460f74319878b0f1a2aa44a7884324310cfe16e87a707ea0cfc0d28925034626140d388c30342278c044819707ba18cc1f383cd213e43cc3d587b70c2a20ec3e98a870ebe28540088821151e0f0c3ba92190cc217443b281d5152a06a42588681012228ec01a82388ebf0b743d383f5067e1d7a3d3c1a113c6068c1d683a5129e1bfc54143f583460b744c281a113c60f74319837d070629bc1fa92188ebf069449281a3130a069c4618197079a18543338a868c2b1edc3d5855910710f0e36386e1243217443b1433f834e230c133826b142a198c54a42dd8112069c0d08197034623cc16e811d06ee224419f86150c3e153c2ac855b13fe27c450283c30dfa253c3af87a7175e099c13589af0cca280a3d3c1a10612199c4d7475f90a21df21e1c1a103460e6c1d089d50dfe253a19fc1a105ba04740d3889106ee)))) (q (q (ReplayFast.packedGroup 6 0x13fc40187b0867f1cb419f454f8ab60c3487a446984a601f21fac4ab0072205c3fe8468867f0e843be43358f021d4a0bac69d0e9905ce0d381a3115200e44b04149891610fa0a2c49b208102362ad874e8113068c04681a7204a0234997817307ba0f9c0ba8231028a02240d081a30272069c31981490ee62e2c19a833f07ea1cac39388c687eb231439688e6867f0cd404481a1034604e45c5863307ba1dcc0a2817316ea2e1c19f81a70d7e1acc5bc8b8906721d5c462433f828a02240d081a3027205cc5ba8b870c72069c31981a5067e2e243ab8881118a218c19c8b7920ae15e45978525015a237a19fc3e307ba18f431983e707aa1944323867516fa11e42c28b850a1a1bbc37e84d6866b02240d081a302722e2c31983dd0ee605140b98b75170e069c46188e306721ca43ab8b7911ca2e2435c865105762c5c37f86f0865303349914175828a02240d081a30272069c44e88a9029205d2046c145011206840d1813902e62dd45c381a707ba18f431983e715ca08d4108808d08fe4e54450408d8342068c09c8089028a05cc1f383dd046a2e1c5ba8ae50422069c44e88a902ea1c9443483770b8e02342f7839f034a215c1f184330cf2164440a87e70f8a0d040a78281015202ac0568899114a47841674175834e0f74319877317161cac4574145811206840d18139028a05d45be845121d905d622881a7034610cc0279394828b06840d1813901122e1c0b98b75034e051404481a1034604e4046817516fa435c1fa41d5802628da0bac1a1034604e4044817316ea05d458881f1034e068411d933a82eb02240d081a3027205cc5ba808d00b207c20b9c335065206840d18139011205d40b981a707ba18cc102805515ca0cfc01b899512fa0754392872b0ee6265a19fc1a1034604e40448329034e05d40b988c111a607540d383dd0c661c94395877311ad07560d081a30272022419481a7170e081402a8ae504362dac0ea83dd0c66171219ac1d50342068c09c8089170e05d40b9833f17160cd440343f5962200245b7433f8cee06840d18139011205d40b981d506520cfc5b583f50c660f7439287730a9e293c50b81b50c8d153e0ea81a1034604e40448b870eae408c5c443f5811206840d1813902ea069c8138ae5065207540b983dd0c66069402183f5124624a42a785c5971619ec40391210ee9153e1ee8633034a1c94395877312550fd600883c5956a00145b7433f83520ca40ea81a1034604e4044817502e60cfc4038b8b272e2934527872b14710f0e32487190cd10df632487190cd50cfe0d081a3027202245c3817502e60cd63aa868a865318cc0ba863d08f20ca432781d520910ca60d1863d0c6605d423f81a7009a08140d0813901122e1c0ea817307ba1dd45c4880717160b763ab868a83ab06840d18139011205d40b98b7d170e0f8c0d383dd0c7a18cc1f383d50d761acc35f86bd0ee62e2c5c48b79170a1d5c2c28a9d08fe409c5b582cd150105de102820082eb19f410181a1034604e4044824d16dd05ce0d381a308a24e5402a9027272d051e228932e828b0814108804d15c9050e186855b217902360a187810119050e0bb808d8342068c09c808917162e1c046875717120514340867f07ba18f431983e7028605cc4f189db136a26f4393814713d505ce0d083dd0c7a18cc1f3872b0e5227d44dd89c31412051e34d869d0d66191c327865108f2411c11841438342068c09c808917162e1c04687571712051434081a707ba0f9c11d81730e561ca444889bb1412050c0a389f882e708ec0d081a3027202245c58b87011a1d5c5c481450d02069c1ee83e713c6221c4da8727028627ac4ee81478d321acc3238651040608c2046c1a1034604e40448b8b0c660f743b98145011a0f8c1f383d5140e27a43968377141e05cc0a3839d07360cbc19989c513ae2de45ba869d0e0e43a48238b850b0a2df20a3c1a1034e051c4494173834a06844818301061a275c37f8a0c828708ec0d381a1090a050a0a2c0890342068c09c81a707ba18cc0a48773171605cc0ba8a0713d2224c3968a0f0d2a1a4c0a28143138905d60d0863307ba05243b98089034604e45c58173170e1d5c5c481d513c61c9c0ba89ea83ab06843958729141205d6346910482e72794501872b141505263c08176828b0684349875d13f5050e03e8142824702a40a7408d834606840448139011a048c4a6414380ba2c42091c63307ba1dcc3398775034606840d288e902e644b449c8943019202bc597408d8342068c4a3893b027202243aa872b02ea2e2a044c1a70342068c0448143011a048c0908865028a252413584b1029207544a783a1052107560a481a30286023409181a7034204844328145129212c43c8819707ba18cc0ea930710561e7c2e285c1129a250c3b987750e6e44b20eac1a303420694474854f0ab6251437e894a8293068c0a1808d0242048c0d083dd0c6605241bc8373129a24e43ba81738dd61b7a0a4c08d0286048c09081a1034617b44a785eb12821a7449b839d034a23a42f489450dfa252c18681a710ca05144a48147896209ac0cb902c828b050c0468121024606840d181450bda17ac4a78693128105160a1808d024604840a381450342068c3ae894d06f217143c681a710ca06944748089032e1e7c310881910821f5c3dc87f70ec6) (q (ReplayFast.packedGroup 6 0x14a24ffc62f0c6a14a23a4c7810e91273632081950eca0ef4353418f8c0a063a48dc9ff139a033448d4a03862604524ffc0d301a223da4eec4db13ba137a404c005101127f6089891893f3190c0ca8765077a1c2c32e81ca93e30ef40ca49eb8a16058406349e9834a068c06049e384e202924e8c9d11ac60a846e049dd8ba614a24edc7850a7a1c220a1c4c7028600141bcc9371869071e0e6818d85ae072a0a1c18d0286131c4cd81c706f1259e4ed836d098612ec0284379937a259c1bc83ef269a002c32183f9082a1b54389870d0e1614dc4ed81cb03ba077c013924d0f0e0b4a4edc1c50d2a19c24c2c1cd0395259e00282d706f20a144b0c3ef12ce475c1f9437985460de20e3c99b000a26f40e382a3130a25824d6c53713120db24c2c64107f60fe4228844d08961f5c4ec92ad083630cc61b87571312261453e49798a6e0db24b0c2a307f60fe422887d713b625e20e3c3ef23ae0fe20c6c9dd12fa27742638143133606344de89d112c2230c0e3496193a20dbe38986d4838f001400586430e1a071c29b8112838f001400583ef0c861c34385853710121d942948a771232272c53580cd12c106364de89d10392071c36a8713031a19043d889e30f0214f4356849d0d4d06361f789bd13a21b5438981c703920b9c17a864313c61ab4357818d231e11e20c6c1c9000a002c320836f135a4d340c649e38c821a8c35086710f0a29a20c6c18d02b60b4a4d6c641009e45fc7fd84b90d450dbe0e4888713c2080c1b7934f05a50e6635684bb0ce106360c682d713a2190c16889e309ba137c044855d05a614a42ee85df135a0e624f1c9e30b7e188c316862f0ba6045424e8a7709b624644e58a790e0212842fc886314f527662eb876c935b27646b08d65135a356a4f3c1350b71278e2dc86250bfe484a4ecc39522a227646df49e1849a4a9a4efc34513be090c16949dd898e050c4cd864313ba358c6ee88e5134637846e082a1129e1b7c4f08db493bb131c0a1899b137a27724f0c64113c1277632189e311ca27746df89e59bbe250c6d949e393a2190412689e1a62e07fa4efc34503fe088c16949dd93a2230c4edc641089a442c2c982d10eda27644ed937706720cdc6c349db9b6e35f43ab924e93b30b446bf8dc31b561d5c19e8a7093af1ddc38549d5840a0c8494849d185460aac6ad4979883630ca0a1c4c702860fe420d80051861050e263899b12f2231c0a149c7866e0a1a4e2c7810e15050e4be86431346002c0a1837905460a1436a82d70e26190c386870b0aba271a1bcc96707f5050e84589c5054640140d781b10daa477c142837904c61c4c3c782d70736050c48c89cf8c861c343858563138f18242a249c59b76259c4bf8d7e9387190422891cb089926f632189a2935f002c6bb4979898e266c0058978935b253c6ac497992f24be46a9497992f2269e97c8d7692f3452c4d3897907f5269e2988d74934b1e0447149a385e20a4a4d0c4cd081e0fe24cdc3f90836001461249979b2e13a46c949958ad203024c8c5d30bb6113221bc459086d24ee2708b2909f224ea4c5c0f101892626248846d089514e629c84da930f0d7c1f449858a0a0f5a4c1c5ab0fae49cc227497d92fa374a4bfc587087925f68e08ddc92f70d7414a49798556431c34191de898f131c4ac89788fb336f44a59182843f1f6410f49798c8636846d18da508b247bc4a9496da2f213724acc9591b4d259e6dd896588b236fa4b0cd7308b235d24acc4e912a736848e08da492a3376c6eb894f86724dda4a6c3372009252e4748db0927706940d180c91619220632186410d3e195438544c7927622043218d89162a369c6d188e51296138427c925f1aae136c06280c70a7a14dc006802102c20db4014849108da1ab426348e58f0223924a5cd9d054636a49668da492933fe44a3c20123ca0da24a2c2d70fa5250e151893d86720a1a471c6430c82238c226493b9b4e13a443e8d6b000624e6613893788360fe2371c2290dc524ce11d86a6925711cc1b649258b6e0222491c2a311e5240629584cc91f30b5c8a348f386760a1a474c20f1bad239e6af84f91bb123962d587d711c711cc9ad48df841e431a469c8c30895231e32088c5899e15cc22688c388a20fea460c4e909d6358a440c8811b3636243219155041e3692440c641110e2202449c4510899224609f910891031a043218d6b162a22046d183e905260d441a282e505a5221e111824703fd22066d3887d89d24be21fac19f07e902360ce808c874f1e2c1d3454f833a153a0a1c19d0285149e2b4852690e317b454d4863833a48da423c4a326f9210e36293709083194494c42fd86e60bf241cc67d23fd1ea63c787a8902b0e0c423480d8d6e4682405c64b2485202600591a488cf128423345c58ab61712403c5d12635200e32791068ffb19dc9a347f7884e4d623fac31324b51f9e32692888faf19e490b47d38d7640da3d8c6bb24dd1eae12692a08f4f0d7409e4027834a009a3cac67d08991d961e093048ec30c7492c475f8bc225623aec67d04051d662b691fc8e9f194c20247378bca1e52393c5730a56137a375c6b923a51b9e1ca86e58bba1dca371c67b25351b7e1268db48b7b0d1412245bb8b7a188c2dd46818d7e0bcc149467f8aae1c5a30bc26d04b1185613086aa8b8b0c3438b45798206) (ReplayFast.packedGroup 6 0x376e10d90c69aef0e4c1004d7388ca0fda5b5c4eb16d5357e1508ce09aa713b497c4c2385460a847144c179eae086c6884b6b89d238a25abc4eb13412cae13a8238962f0a944e34af1841e3dea56dc71d151d2ad62d8844e955319247ee4aa19f363bc419b8fb8953b0a848bb4a9b8c92192c71d41e583ca0afc0dc4a978eae477a180c62101ae036c3dc8300952b0ce40f94a9181ae036c180c30102052a3e29d87b095170a9405b4a898852100a543d369099d2a0620d928a94ef14c485d4a63883648d250bc41b09d60fe250ac35f0401283e2749238940f13b426749f9855613e405b49e585e21c324efc55d0a45273e321938a935b188c3168544934f013402885e302c9266e1118200932f0b4c85286390a8925f60aa80c292db4c5c1f949678a4249ea4b0c62f0bb645fa47cc3b50d4d239e2628670916f190c3208351052e0edc10147d9868a0e3410043f3809a45c4029431f871a08c2175c2cd071e030a0a1c14305d60c7a1bcc31711f10bae17583f30fb20014461864306f2138426d8809001613742ff88b711ce0b3418b8319061e030c0aa893b0b71239e15788e702aa030c47cc56320a1239e2ff930f0b7122de17587d90c860de427084db10124d1426e85ff0c8226b21f9c7d90c860de427084db09ba045c2ff86430a6e0bc4867838505aa0f841f181df063208c40e5870b1012259a175c7d906f20fbc32184e109b6190417588b7000a202447c83f311cd0bae27088b711ce49ec175494b827e04a21f9c2af12950de61bc897d06f20a6400288c3133625b41668319061e239c4b0893b07e627924b6c00505324c3c1f9893718650fce9668dd5186e116420d83f29297277c57890ce91f318f40d1865e91cb0e1486748c3871e0e3453188c2916f045c32089e112d90de600283790fb2239400286430c8223e49a289891186252c16683e1116e08c4052804d017e136c26e85ff0a6e24aa4a5c0050c82262446186411306002c17890cf12960dac2d6913902aa04dc24b89f89297190412a8915876a072c32c86a091f3239447386431296281a472c7d907de23943218641268a00144c188f90c5e4dcc2d68a1691f3045c46182d507a20f8417088b7219e11cc1b585ad09ba230426f48c387b60e3c1c680a5009923062ae85288fb3230c4cb8a77118237644cb8a0f0fb2239e32089e111f123062748299134e239c00589151182138450a8155000a030c8db89ce85d70abc321864113be4a4414b820305d601e253bc8c3150224544cb86430c82283c4738a771b624ddc4a78321098e376a507cb2511820a643218641055e0bc414b89df141e06c2541c44d089618042db4a81918613a448a89970c8619044d388e714ee36d49bb894f0642131c6f04a7791ce0a6453e824d236e0b344e1c1df0395269e27488c11652190c32082af05e20a5c4ef8a0f22aa36d2461c8c30016269c6eb91c11b9d269e97c8d75238235ca4cdcd9123823652471c2f10395230e4618dd90016269a461c8c313364c3c3c086430c82478c47183850b620b341e883649337230c32186e311f2252e1af8a77207d230e4cd829900160014461894b1bae4be46ba494b9386252c0d849c3a59a30dc20d89c307e5230e4618a0714fa23e616681df061e23e253ec38d070a4a42503c2990c8619041578a07164e277c1018a7783920a5a503c641259a2cac93b89df86a2277a461c8e5022e190450382d507c200144c488c3116d281e321838505e20a5a472c11711ca25b616a81df05c223e612681ca91cb0d141c69290863f0c7c47c88e492b312fc23c49538eae1cc247cc8f909c236846d284590c8625b247cc4e10c86136c26e85ff0b26190458a89ac91cb254c18f8143053236946d3864311ca23e218fc31f1b4613a46d3493b8c86271218fc31f12b2368a47cc6d70eae36a2463c3b700f1131e3c091e2863f231c6d14143898e0c7c0a1416182c2014a18fc93b09c2190c18f908b11f2136c26e80c7018a27ac0af87750ac617fc1b686431346281a539c33703e526f60af8229009923e648a899709c20c7c84588f9000a28542748dcf237230c247cc4e1018a002c00289bd11ce29cc47c89cf939e29d638e871f20a129ce3208dd91aee30d4538c531083629be5348a6b88a20fda534c44d14c315cc2684a37881a10ea50acdd91ba63614509c45912fd283e48a894b041e13a46da49159bae13a46ee48e79b7a13a46e048b78462479a18fca3711ce26f418f48818c6a197e23c917e863f2304270864309b6202450a84e10c86230426d85410a6e274426e85ff12760db45098005141e044c20d91b7093e1ab444086fd0f0e197c0e583990ce20c7c12484c305a6056c027465f8cbe071448a8a7514c229cc13086289103190c38588810cba196c25c88b69427138432188c109b613744e88a15127614dc2ff836d0a8216e40028a0f0226106c8db86410d5a1e0444086a1096a12e40e288b7922a284c00888b694cb12d43384a0b8262282a531c053097e0132526c3af05a524ae236892a946f2304270864309ba164c2d684db0bfe24ec320853706da285e236844b0972013c9328050942b370427c8d5a941f308c27c8c3491cf365c27c8d54918323044734a0b87120592504c44f26e649c2503c6430c82262435685b90f02417c350874b049a0d92502c6230c4a))) (q (ReplayFast.packedGroup 6 0x50bc2dd54338d7e0bc438844c78d86131c9354d779aee04d2a18d1dd1ed63dbc2768e12a3bb50c48ee8e16a86313e42758f7ca85b0fa4935942d285f16dc2ea937aa85b0fa493585baa857433c14b86c30b7550a609a942787720a5aa12c2250566080432081c0a837075ca0d54238d8a0a4a0b2c5df02c9508622c8f0aa8370884a0d864103791f763ee8850a83f1afc824541d84fe028aa0dc221048607faa0cc6b905760a4c4208294a82f1adc26d864f2805505635b84dc838b1c6435981c9038a1c2c34a837c84e70edc13982d2a827076c8585411809e12e4036917ea81f03cc05b540d8c9648faa05c55d14111d263398748a813174c2ae85ff06d9500ea018406a2db45b4379540786ce0ecc09b5405a53e11bc2e5844ea807102494f84dca56b101c202855d256950062388404a4a313a4928498d8c9226329ffc6bf23d54ff60f4930ca7f7193491f53f98c9a4a629fbc2c921bd4f9627488c4a7bb01dc09e53cd82aa0fca1d3c5f3074d08de3218236930719e44c148158f1a2052995c64926554f1e32493c693c319dc4f053a58d7a268a50ac67b142912962528614931319d44c4499582aa2654845537182aa04d29adc31705992b662b9813c931703644c5828495ab16c488e49c589c24e92123c24705a524ce126875c8aff04fc9f244e78ae6405220bc48b23150c0618084e70e321acc32492f909c24d6c14c828505ae2712180c4e7082e0c04359864914ee14c497c84d109c216249ad8fa30532271a273c417060229dc29893cd25f2139c2748fa1195a0cdc20d8413090a07d43c086731265139e53b853125f2134427485891fd9105e20b84e70c920c049e6857f08360fe427086b326b60a641438a6f864249da2bfc64914ee15fc91d8cae8aff4e8c0048c2e89cf4f34180841710fa002453b8531195a374c20d93a31fda104c24287810f550c0618084e70c9a4bf443e93af22824f247d744e78602139c32493cd10fa29bc2bf8c7694df14c420d864114dd15fe64a9173196d139e97e93cd275e21f429884e708360fdc26884510ae6104c2428675088d139e9178cba8603105c33e9105279a002429893f926e2138c27384eb27c214c456c8ad5186a05b426893f70afe0c029e6c005082d4ebe33a9104a51712149e6441794ee105c32486b325164ebc7a992f9066e13849ee53afa5164ebc20b537d890a4df29e0c4c10abe10c29d7c6b30c921b1c29892f909a213842c4935b05324bf49d7528b882e1acc324904b03da29dc29884d10b124a2c8824177864205dc0d84417882e21f49e08a770a62321c20d84d107ee15cc2288413090a4e8422353f988364fda4c5c29913154fde268926f07ed105e20b887d25f213ac29892f909c200047ac8e1b1b4e0cdc0b6812501ae04fc07880c2882f105c9e0c87d14ee3dda20bc00f0002105a5e1d2ed1e25105e29893712782134427484e709c615cc2bf9387208e12145e18da7082605b4180c41706014fd63249068a7e719e48c653f18c9a4a6a9f7c64d20914fb63268a66a7d708ec99d53e9a0a218b40b353e7a2e63e029f2c299018d4f8e24b9040a7c313a49b853df83d242c29e6c57320814ebe9e693aea7bb45749ad532b8d664caa9edc67b25354f667fc844ca46f19e491b4ab58cf22ad29ebc55d0e194f5633b8f52a7a706fc0e081d925fd4f460e6866ca79f161480053cd866e0a1c7c2829927154f2e33a89a8a79316249a053c78d661c6437753c58d6641229e1c6bf20954f06275937187f611449b884cea77f0aec0e053bd84f602929ddc45b1a354ee62da8088a7571acc9d549fd89f202a4065800f01e627f29dbc33b1f594ed622d843c924b0f5431983dd06d224929d9c5871ef14ec615288f2a75f0a1c9d6c33b1eb5404e339901293ab275414353ab8e324d6c37885dd0a454ea614c81aea74f05b406d53a585324d6a9d1c589273d4e8633a8f76a5872ecc68b92c31ea54e7e19d9014a4df15cc93749d785ae275a8b5c22522d54e7616b9194a7370da404453958ce63de29c5c6b326b54df62b9845108914dc62b98794a6b71c64379535982ba45fa953c227202d4a6694c92a6a69f089c0e053478d661c64384533b8cf6080a98fc58b08794c6e27c92cc8dcf1bcc37386f0a0ab19e482a5305837e4ac416752df854a4b32956c67b22414a9e33b92c2a5431784241529ba5864a661139330a5173de433d8f52a5130cdc19d8f22a4e719e48095271890a11449bd526f88a21e52932c6491e25496e3248e7ca4b30e14167525789c20fe292ac62708f1494e10781f0a4a313e4712524f8c923772923c3d30461490e102914ca46f16c42265219827e03221fac5cf07e927e607989f8a42f0e543a55213a0c21d9a907c6491eb147fe23291fd843645228f7c4f907f5479e1d98190a3bf19247c751d3854a0a1a8d2cda70c9e367a554c64b155146863128194a2e7083c53951718f1a1e3c3695167891644c28a8c6490c963f4a8a5c64d0c9239b2899c64d0c923aea2e2c79b0b89445e3248f8089fb201427e51098c923a9a883c6491fd143de3248f20946f28dc1fb50f5842207ca878c20d036143be7eb864f1fdd435e10d81b0a1ab192c7ca50bd8c92192c7ec50a58c923fba84dc4650436011282fc46f26b5413612e87eca06f0aac7e45025841a431a811c46507f5) (q (ReplayFast.packedGroup 6 0x2b5a8cac4d10ae646540444bc192d6002c5e0496ba64a06840d186b3026a04dc4b58747220525ae0d081a3264a04dc140862b0c6625ac2d9936d8cfa4412992c2810c92249497e906915ad471e2b98136982b06840d18afb826a2aae1908286949f06840d18973139604741434975834e068c040814110d9259e31c863312cd25ae9a189258c56249248ec975015a2472493c997037a249c91f81a10c5618cc0d192e5026e16cc09a863d132e069c026936d0ae60f743b9892120ae18e40e082bb051625ac269840915562bec4cb8bd5180a302457e8bf304221d5c2328a4e95f70f8c1ee83e707aa4dac56f8b09238e2bea555cc01169630545828bf708b647ba542c70b0d1a19a24b5c9dd0e1a199c2024897980a2d1c8f78bf290d7069c0d0896b150a21ac01e888500be225a435c1a70342068c435805f10c92a160d081a30076016c01c893492d7228c01c896a9147069c0d188a3007a21da4f7c3e307ba0f9c1ea8aab08362bea490c6bf1241274e31581a1034618cca494997a91a19340d381a103460f741f3923f25ca04dc2b98235009e114421e8997047608140f88bd4932f52344cb81db0c9a238c493d23f13cd248635e86bb264923ee0d081a513a6248447d80d3124d274e4f78a85019e274a4f7c0d1019a27baa4acbe9168e0a9460254938b6604daa47cacf01e62d1aa16c1db03954ee621a84d0a69b122c58a521186c216bc0444997a69a001c90889e70ce6265c9dc8ad6932f0f8c1ea82fb07ba0f9c93f89970fa548465d282050342068c908942d25c9484633986c3242150b68b48134a7731b04908534d97662c54245934c92d706840d1896b00b225029a6c3dd07ce10ec228932f04694b9631583dd0c660f5497253258c560f7431983d506ce16cc0444ad78c560f7431983d515ad49fe0d081a307ba0f548ea927ea5cb0dac2dc8088a42352341ee83e70c8e08d4329934c93cf18ac0d081a307ba18cc1ea836713ce0222890c62b0342068c3198137026a0d8c2d94ad786ca4ee255bc14102491d163a2820508a22adc563c1a7034a0fdc20a921100652ade1f7863d0c6644849728b8d000a1d1689083ef0c7a18cc97283dd07ce08e4a4a8ad7088244841f7863d0c664b9422882050c5606840d18745264a07dc09a92af156e523c56381b1053250b2a47c1b105320a84a4947458ae64abc55d800b15661d1433e913926822b4a3a2c24d0e8950be14c89e88e8b19f431581a107ba0f543ae86a70e8a50bc1b4941f286a1a8c0068659291d52561f794878c7a18cc23c4ad78342068c8908089026e07e41f7863d0c664b941029491156e521c56b81b105320aaca49c9e9155d524622892aea91f0f741ea88e306d11d2635d8748a90f0f741ea919b131a0da2a42caf315ea2b8c5729483866e40528acc2c913d122260d381a11111448636d83dd07ce08d24dfc1350b6d22ce1b2905722411b6ea4686db07de4d3445984510c7206840d183dd0c660f544df9159290a0224a4191d506ca4486a1e91210a51520e04486390c5606841ee863d07aa520aa42c3ef269a08141ee83d50b5a16ac1b594850d8a0fa40db8646a90b0fbc9a685ab0b5a15cca428bdf179e2dd45f1833b12a64bac5f05485a90a29cc54a8b8aa90b2de44588bf0a2b31144a4683ef269a22cc36d89bf0346069482b89e90186521c0db84d50c8d26fe1f789bf176e45641f183dd07ce0f5459d49bf8c72068c31981a513d2030c16485208db752341f7934d116626fc00286390c7a10c40ed864d037e191c31c83e303460f7431981a50fce1b6c29086bf01860b3a4dfd48d07de4d3445988cb8c9a4ca2459c6390c5606841ee863d07aa110c33c9484911326fc46588b300be2222465c1a70342232aa46c3dd07ce08c2a45c43d03e652262b983210111521e31c862b03420f7431e83d501121e641b254858112520e3cc836aa903042428b80c2a8ff145428d836c8fc31f8438b547d821e0312a3dc3b506d551e62ed8524a8eb07641569475037d51de325866ea8eb190c149547388b60feaa13c6c50766509aa38d46b0229239617888e5274916563b787750b2a1774a1e546f8ede4bcc2848772a8db0c5ca11546b8ac615a426d54458ad251124d1c6bf134551a613d80a6a8cf0cf419c8eb0a1a7193486954658aba17741b654638bee1e2c135907ca347148c8d1852486930d249355461886a170c40b88110b21517e21a8590a83b0004a0e43938ca606f2023c393008e517c3178166a8bf011c88c545d800606522f2c5e50ee95076262941ca8b7089c0fd54598442515e0f081bca40309d490054558bbe149281fc28b287a02fc09d4a4d871e05a250ac38f25791426284941482c34cc41b6892b02c1273e1878a4c918f0c3c50a88c7207d1f6632087d9139d514e17282af0525514627080c4a89f030406285df02cd513635c8294a897192c211866ca893174c301836ca88f09240ee81caa88b02f408a42518cf61d4a123c251048d510e33b92a50d4141de83b8ebd1d6e161475a5077a0ee162c2c48f3aa8832304a1e543f9eea3da42328d16a7674ecc7bf8ec70b163dca9d9d3b30b12161476253b3a7663b32a1ec6c509b9502e4c8940aa5a350ec968920321f550ee2ea84410b7150e633e81fea86f0ab41729422a86b497c2a082f30d02000c9c180eea85f) (ReplayFast.packedGroup 6 0x2d4c36283e90ca6070411a81f922f503e600b89e9165a03e415282ab16ba2d4c32981c1075a0814571885f16a2050400b803f074b020446440f98302138400b89e9165a03e45ae83a515c6217c45cd00716a1217e00b8ae313d22cb41ee83e725062d6c8128b530ca608d40e043a5802e0eb45a981b1040a4cc207cc0570302138400b89e9165a2a8c31581a70342068c31e81a501f2217c5719115075a2d8424e8b53091606c44e48917117225c4142838104ca0e942a786d490bf005c0d081a3200e2bec5a840f9802e27a4596818109c20a14545828701f203ec1cd87e10da90eb60d181a7222a194c0e09027132d060600b88f516c627a4596818110be2d741d682a5161e286c8c38ab31176005c0d381a3222a16b4571897516a122ee00b8b0f0c56068c31e81a516c212742458917015a25c242fc6c703460fa4a119279287a1c0442f88bb0d9a02c436789aa9177068c0d289770d92247242fc3dd0c661cfc3b843ad8302005c47a8b6313d22cb40d081a3034a2d7415285fb10be02b447b83ad1225217e0d1896f26ea210e00b8b5d16b649fc19b8b508bf7005c4cc4181802e210c0c08b5d155606844e581a312e6005c53683ad823a04d45a84181802e27a45968843034a24640d089cb1176217c47a8b630d8a508c93c943d0e0e1c042b98a7f14f617ec1d6830d0ab606043e587b30202004490e8b530ca643ec3238451088610f45b04843802e23d45b189e9165a1b1c0d18633034a0a941558b5d16a60fa4a119279287a1c04421892d015624bc3658930925b2674365899e90871cfc42148bb802e27a4596892d1175286e00b8089287a266619091d316b924b600b81a703464454571801713d22cb442f8081230e2aca483c41521f122ee00b80570c56068c31e81a516c21274245892d133202ac53c485f834e068c0d288bb10f202ac42f48f593d2005c59684ed0342068c47a8b5d120e2d444c7d1cb026d241e00b89070c964c0c82a8b68920f005c482d23916c123d600b89e911ea2cb247dd115132d23d615284ed11d7133c2b98aab011123269438b54898f0d7c33d898d098d218600b8b7b164240545af485986c616c404440ed8002005c076844580122d52076c0ed088a106c00486bb0cf645ec5d844458cf61aec42c80170c7218ac22288fb0a8a491412987811276195435044458012005c1f183d5088a0bea42cc6390c7a45ec218485586be433a222c35f26e903b60048aba802f005c00580031575005e46480ed00161114941862b034e06840d18633034a2dbc4758015002e263c429885511ea047c08e928510c2216420d8aef06be2ec488a85b891d7002c50d8b8d11d64ea44f448f59192002c59d8a3e91d723241f380ed00160f8c0078a1b03d623ac2229283171a2cdc9428aef11ea02ac0d748f5919223ac076800b088a4a0c5b7862b034e06840d18633034a23d408f811d120e24141af85b9222a28fe20d8bb0943703b400584452506232420a81a70346409c82b8aef166e4a1420d8bb10e9e43e422884e10082004c05a48eb834e068c0d28867002623aa4c7c8c9088a03b4941862b034e06840d18633034a005400b885310aa047c08e886125022162468c67722f523263158633088a03b494181a1286a0bcc35f829706be16dc0d280ef0a56001c0058413090a411c464444580161114468899726622bba222c3e307ba0f9c1ea800b174e263c005844501120c845c689dd841a07ca4c7c8d1088a02240d081a307ba0f5409b836525ca25a6326904291a3111404481a103460f741ea88d1026e0dac3618679089a47ac9a2933e91a3111404481a103460f741ea813706c9111600380ed131e03b400589dd0d02000c58a86bf0c7218f42228431111319d48bd444587ce0f5412c88d10d7e111432589690809111646886bf11121114323863907c60f7431991050c9a14844f7d27b05a922261ee83e7111227bc4b4823510d525a6221933e91a3068c31e917f2662523422181b7204122d643d88a7007a2342435c1a70342068c43588b513ce286c01b896893cf016402e89f293bb03b431581a1034618cc4ee85b5219616ca4eec0ed131f0684a1a496b8db62fa457a8573276903b6076800b17551b6e99886db265d23269a68bb290e7069c0d18873131e232401b8a3e81db25ac0d081a501da150407740eda92e25ac31e8bc10c72000c21880ed24be1af44f389dd220a1c641e1868d0e11279e35e828107c60f7428889e9059a19343238675050241244f3549792d60a041f181a307ba06943609497018614444f482cd2077193481d549792d6497c5e086390c66466c2945325932e01525e0c96b0c962f0499284d5209213548bd82810c5649fca06867524054c964b5828107ba0f54044932524fe0d92992c08905020f744b5864b07aa30549228368982b06840d181369783497c4b54b3b8346069428780c2949f0c844a9496b92d6002c5db496b92d60a0431c83e30342068c1ee863307ce0f545e0800b264a525c29282cf182a0c8409a8b3b09da0a94527549787c60f744f489670ca60b3260ad32500162f044b582810c720f8c1ee86330a4a0b3ca4b84ed054a3054527ca4f16dd525e326900516654c960058bc107c606840d183dd07ce0f549928135064245744f48b3b182b0a9460a532585022b5e492923b25fa))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc47e890ba682017a47ec0af00ca44845f6867d050e0a6447b89e9169123de15282a118224bac5ce48eb80ca23ac1e2875b08b24cbc58248ef834a069c42d81a111fa0164126891091d701941e288a588b61d6e421843c878b2ec40048b21078a2fcc03284458916487c60a43c5815e1e542b980650b5a017c9a08bf480cb0f541ee8369015e18ac31980890b721d7411d937b090a017c0328b792262242a07cc3dd07ce43fa032c3d507ba0da4057862b0c6602242dc937b00ca03e49978b0a81f302242b9933d265e017c572939f15b901961ea83dd06d218ac31980890b721d7411d848501f24cf4588806501020f1207cc05f04761214898933d049a2c52057c63907c6068c1ee863307ce0f541b38445122622941678529268623dc48c80af17c62dd45a08be106762472057c1a3034a03e43ad8b89169a05044c088ef015e25ba3adc0f90eb623ac597475b83461d6c5a7891d828213e44c0491983462fe45e98b7b168a0a9407c814112dd23de47b88fba65e2bda47bd343088a18e431988a50a520f741f182cf12260f541b388f7265e23ec58448f7834e068c5978adf169e2cfc47b805491f72c2c47d8af2914b0f741ea83670342068c09a891300be0f741ea8367011215cc1f183e7114a03e448bd42f050d1d6e02f80890ae61cc445890150f1a1d6c104873300be065c0fa908f07560b643ed491387ba0f541b380890ae6017c5f88bcf0bf62de419e9015121749f458e48fb867223ae27c82a514d911161ee83d506ce06840d1813507ba0f541b381a70346111447588fb009e2bca47dc0f911f524160278af691f7069c0d188fb009e2c2a47dc0890ae60a1c39882990eaa4caa475cbe5075a2bd2222c3dd07aa0d9c0448573088a2fc45e78b79067a40345a188b122b208345c84445811215cc02f83e307ba0f9c1ea8445114b2f8c5ba833b202a2c640048ba6888b03e42228b7b006a0f741f38235114a2e1a222c0f911d62fec22288f7840a22c2475c0f9011215cc01a83dd07ce08d44528a73041a2e7c80690171695236e1068a72914b11941088a38888b017c0d081a517ee084414489b5019a242a07cc33706722e2a02fc01700be2d8407c8451034e068c46d88a516ca4e5c22f8444914b005c07c8451034e068c45248db802e2d8407c8451034e068c4cb88a580aa2b8c22f8b64874b0a64a2641478b6e02243ca836a80bf051c1d2801700be2d9c42fc64f14cd10062708400874b005c02f86b316cd051e00b814715c603e442f8b5e828f051c07cc01701f22d8433a8017114a2b8c1d28b0f11d62d7c46d914915662b1c00b805f11ee2d9a46dc01700be2d9c46d88f7a5d62d4a46dc017114a236c57148f5849a4b2a475c01700be2d9c46bc64f1351233e10681f0917315cc91048a5802e03e45b081a7034644545af83ad875a4cba07cc43301f2265c9988017114a03e4a458b5a914b005c57180f9119d223e8bc81368db719449df4445a04e2b8a07cc01700be2d9c07c9069002e10cc02f8b670cee191c4c686b72242249207cc01700be19245b3405f802e0f8c0d381a307ba1b1c07c805f15c61114813804f26620b3416a84510e8a4a0c5af8b51167644545b1897f16c1111600b805f15c6005c0d381a30db64cc447d8b5e80bf005c02f8b0f074b005c222405f874a005c02f88f716bd017e1d2805f114a121407c8299002e2cec5b184cf0ae60224190828716ba415c5a990f116b64a0c823890516a11dc60d181a525ed0e96270927b00bf0e9407c86c7002e0f8c1ee82d5165a017c27084ed09f22d8c5af877121f62d4422881410081017e00b86c707c603e41ee82cf114a0e9414c8639034e068431988b925061dc45ad8525111e017c9248b648ee31b1c1ee80f907c60b3c1d28035002e069c31e8633119248445b08b690ee22d9423f845f0eae235a452c0f9114a23d447586c707ba0f8c16786330c72149429486530d8a005c323867516ca444c5b048eb802e23d482b8b5d114a03e4270829912262d7c28788eb16c5244e45284e111ef005c8118b6491eb005c47a8b53218203e247ac01716a6236e10d8b64914b03e436383e307ba27bc00b81a3034a229447a8205074a005c46d913516a1236e36383dd01f20f8c05482cf002e06840d19283132e23245b1813709da472a467cb5b04222d92452c3a500ae03e4363801707c6069c0d183dd11b6229443c927b059e2cb427684f916c62d7ca1e90a121f5229600b83a5034e068c0d288cf10ae23dc45248cf8c7a015c315849d002e0e940d381a1034600f493d8b2d02822d444648b63026e13b485088ce91b70e9400b81a70346069443b885d11b623de05688f581862cb245cc01711722cb21d2c017074922ee01d895e908715cc60a40f9802e03e45af884313d247bc5964843802e03e45af884310bf11945b24843802e03e45af81a703462b8c02783ad8e8a4cc20c0c1a70346409c36d40f9802e27a459680f915c60eb49988b53040a431a07cc01701f22c3c47a8b6313d22cb4315863311ee060404483e90ae617ec5a885b9201a03b442145fb8342068c09a4181802e27a459680350302217c2fd4181802e00d445d89e9165a060427088b891ef00d445d801713d22cb40c084e111ea2d8c45c88c98b5a305245dc01711ea2d8c4f48b2d07ba0f9c15282ab16ba) (ReplayFast.packedGroup 6 0xf9c1ea91d5026a259c190901715da4ddc582417382e6246410e4173923205ca1e2c1a1034647548904173815e019402f81a7034205cc0768997078a00dc0798181019e03342788b7516fa10ec2428b8709ea01f2278c0ed0342068c8ea90cb09e246544b5813689e3000456941818302221201bc1a3034a00dc47843c581da06840d18b2f168e2cfc09b81350ae60c8448b4173815e01940b984f1165e0f145a389970db62cfa278c065015e05cc27889970ee22f54600821103e2471402c88848ee3265c31b8bdf0db710ec21e84850ae621ac044823b064207d231bc48b222513d6108914c89e3019405791ef0cf60f148828b88878b06840d1934a82e706840d18b1126962c8c0b98b18806f069c0d2890d006e216a0b9c43d0ae62c9c04480f9842245a2057c065015e05cc07680f909e2116c1e284f5161a47bc9568b2889eb116c02f81a1034605b449f81411696284c5a486c123e113c602f8b4716460504234c16d024a522409343c5878a2c4c5868b231ffe2c9a1e2c05f0342068c0b68181127e45240a08aaf158e2cca10ec77107f5072680580328303069c0d081a3030224fc01b888a8303069c0d081a3007a00ec4324173815e06840d1899702e6060480b81c917aa2f7c5c7845b0436440421e41c9a02e06840d181c908b64ed42b985872202446c1068b9c8393068c0d28c011736408c98890f08303265c0d1818103922d1c600814108ca08444ad41c9823606840d183dd07aa116c9da857322020224106821106ca1b6c5cf4181932e017c0d08197034606945528bd5167e2f7c22d81412046256c49f804111e213c427a843b04ca08740b8816f094e18da0b9c997015e18e431980f90a5205cc31c86330a52069c0d18b47180a225c0a084f9117621e20b9c11b07ba0f5422d93b50ae6161c0448365287a2d248f78c1081f349ec05784e120460fec22d8c00815f0f8c0d381a307ba0f9c1ea80af01f2265c47d805515fa07cc0b98aed041e2c120b9c1f50476069c0d1805500ca06840b98add00fa12149348b0482e7046c02f863907ba18cc1ea90150ae6161c339808911662bfa07cc0af00be01940d381a301da05cc8138afd15ba40542c38aff0d8203e20b9c06501da19ec057805f07c60f741f383d5075a2b7457690150ae602241af8af5200a441458440af80ca0c8405788fb01da05cc9978adc82e74cbc976867b07ba0f9c57e8173047608e40fe4173a2ce017a07cd1f1160902be19080890ae6069c0d181ed132e01540e48afc80cb02bc1e2817301f2247403288fb075a017c0d381a116162bf42c5901515ba44dc0a3c48508d101960c08065078a05cc07c891d0236017c0a387950ae602bc80a8925a5f62b720c0c3ad02e5051e0a381a703460f741ea8af306d601540c083e9040a43045c7491d81f20f14032891d25064cbc579491d81f223ac0b948fb834e068c9928af291d70eb457240f98c5618cc07c88fb0b7205cc032891d16fa2e2c22d843d0b0a23ac5c0491d81f223ec0328173034218ac31985b900be069448c892511d64c7c609858712392496032817301f223ec31586330b722464604892517fe50f427090231801249602f81a1034a162448ec4d113ea033c494491988b6119460049118b16405247dc065078a03e44e9928317aa05cc22d88eb0ae60f1407c806525062f549da817291d746bca1e40f9878a019402f81a1034603e494188c917b604dc0dac573268103e697d80f8828f18ac1ee863307aa051a07cc3c511d62dd431586330f2a16dc03286c5006a0f8c1ee88fb049a412c96580f91222238c0da82d5274924461ee83e720ae08e247dcb6f11d70f14057805f07ba0f54475836b1632139c04448eb80be05cc05780650c5618cc3ca85730b6e40548068b0d20ae2c4c58a8005274a23ac14c931682e70f14057806517a64a0c9978af702e61e542b9928311f505ce5bd8bfb0c56069c0d0863317e616e42c5808910c210fc21e8129090a00f403e81f702e523ee99e8860878b0f1448888fa922f069c0d081f5047610fc242807c910b069c0d081a3136e24d401c888492230f1405788a583e621ce1088bf6878b07b41e28911132e245c4528b230c7218f4000843110e62b3a452c1ed114a4b92466c1a70346233452580371325245e48881ed132e0f14057862b0c7a015c0fa823b093a21aa489c1a3034a23b401c890c9223019405783c50cea07cc106821127fe2e7a475c6390c7a10c45568873883621ca421cadf20ae2ba21e2c0af00ca069c0d183c5108647dc02a48438d7e19d40f98b05041e47ac57443c583da069c0d1899725ca015457e8843039310f422c8b04815f019419080af219e0bc40d081a3064204d447581c9078923be5bd8bfb067a2f4a0e4c06520ae18ac31980890342068c05781350b720fa414c9291040a072447748fd83622e52477c1b1171907263158633011206840d180af026a07242dc48eb8c5618cc19080890342068c03280af026a16e41f488eb25220f8c0d381a307ba507c0db82d5009e03e20e4c75d0392433a475c32100ca02bc86781a1034604d417883c5974a2dbc19e8bc8824f05b409340af811218ac0d081a30c6626fa032c1a10346019499c83c5015e019447588fd11922fa448b805f17660024591932f18022bf40028465291e23ba47ec065182a)) (q (ReplayFast.packedGroup 6 0xee00b8af3153e17ec117811b00ca017c31581a70342065c0d1863d034a00ec4648b3b132e127457e8adf091627cc4dc852d111a250413283810b86054403388ff0f8608fc07a83cc8077005c01bcaff00be14c45308438802f17ec11780170c7218ac1ee83e7006e232421c85450ae608d401d40cd80be033c209403b80ca017c0c0816f010200ec06790d908b900de032805f002e18e431581a7032e068c31e83e707aa265c24e81810db621ac0bd817900b6096401b80cd02de151449080ed1676070c4508869113612842e787010e0e22b4441878f0ab644bc3bf41c382de060402f8037019a069c0cb81a307c621d445f838103861c04383889511aa236418482630f1e41ea1f1c3e3034e065c0d183dd007a21bc0e187010e0e0bc4433887f11060b2c18482630f1e1dfc436885106f62eba0b7c05f030200dc06781a7034622d201bc1a7034a00dc0b784f48e8b15cc21c4171845e019402f81a7034a232459d8997161a03cc0b845fb845e06840d1813725f6017c2b985fb06421d149a08bff122e2f6a3a2d2fb0ae617ec0328b3b00020c843a28afd122e2bca3a2c5fb0642265c0d381a502e2017c004948f122e2e9201dc0370076244a36dc1a3119a228c01d803912b917ee2fd822e8a5f194c032452d887e2bf2234c4d117d911762688ad288ab18ac31985b30873305411743f589a22c921b2c29920dd08be1b28673045e01941e2c6bf22f50eb64bf918124710d961b2822f07ba0f541d68089283e0daa1d6c22f06ca18ac31980d50b710d963258064845f0194325822e864f1af4533422f8c560f7431983d515ae1af4193904b247608ba193cad70d7a191c33a923f25c908be2dc939a82e7019459d912081db019432990490c8e19d449340d58cea4082057c4e125f1019603280af0e8a18f43199331090502ce07980b2815f03b42b981a1034604dc0329487015e1214076857301120f741ea9047208a0daa057c6330c7a0194241817317e603b42b981a103460354057813716f5035699880ed0ae60224190820503e64cf45e940af81da15cc044832100be069c0d18b21226205b411d8063266208140f98bd3204e2e540d680af039a017c0088bb1031a03520b9d20d00c903b60768173164103b64858bf500ae0c9c464822f01da2bdc0d381a3204e2e540768af7064e4cc4102890b17ea23245bd805710c206c4190829901120fa42d58be506762fea193c06508a210f45f9422f90c20c8447785ab011108263628511057a1bd20b9c009176103b6319863d00ca00d424140af959600145d84065834e068c057890500be02bc03280ed246e2dec1938b2102da08241ee83e707aa00d40b9857301121e54190822f06ca415c55b8b4482e702bc1d68be5015e0c9c590806501da48dc5bd805f10c20cdc5e9937b090a05ca1d6c0af064e2c8403280ed246e2dec104820507ea21840a08321168a415c93590c117290c9e97d80ec841302bc03280ed246e2dec02f843902da4bec5904171806e13d401c816f807a215a076c3ad078a14b42b980af034e068c0328469164203b44cb805515ee017c5bd843902de05c45f98bd3154e068448b8321064e0474a1584f5087a10fc067845508ba121403e823b03e2082401d808d10f61c0443f452d815e069c0d1806508d22c84076899700aa2bdc5e980890642229227ac1a70346069401b88ed0076214a234c0af078a2dec1d6806500be05b421c899706be022402f80af078a2dec0b68439132e08141d680650c5618cc2da898705324cbc57b83f502822d1482b88fc887302bc0d381a300aa060457b43c580ca0eb40d081a321950eb603283ad132e0f140578065075a265c0768b2100be18ac0d381a10c7a2dec0b68469111610e404481f7138212744f34439815e01941d6899701da2c842348bf30ae6122c21c4469815e2fcc9978af708be2fda1fac46900bd0eb6057932f15ee2f940d381a103460f741ea8181075a2f4c1fa84f516f60d9419b8957222113d60578bf3265e2bdc0c083ad17ca017c5fb845f006e0334067919524fe2fd21fac0af03020eb44398bd2875b02bc032805f01da425c590816d16f5087622f9148815f017c1ee83e7043a00d41d683f5015e05b411a8180815f019405787d700ca02bc91b867900be0f541ee83e307ce2e1422685730a620f541ee83e307ce13445c243f580ca02bc3eb83f525f62c921fac05f0a620fd2278c6bb28660bc493643f5815e019433c8a68875b0194057923700be1e549bd80ed0ae616ac24283ad164a2c4418084c716390eb602f817307aa0f741f183e7170a4d5c59793f312cd087603280af246e017c1d68ae5043a1e549bd80ed0ae612140b98adc843b249491b801707c60f741f383d524c215cc2d5821d290a2c049ab8842843b2b94579805f02da2a7c219801707c60f741f383d50ae616ac10e9485024e405458086c306420c9c935829705320b5c8bb81af03624e9c06a830903de14b4297883300c20fd41fd421d95ca2bcc02f816d002e15cca4290150d860c84935829705320b5c0d781b101aa07bc008806082e74054898832127d502be057817311d601941e2821d02e60f8c0d381a103460f741f383d5132e015456f84f116024c844c744f1834601940d091d4843b05cc03283c5132e23ec0d381a300aa01941f181a107ba) (q (ReplayFast.packedGroup 6 0x18440c840298052414a451c0dd0ec922862ed84bb027100ee25f803a913f06742ad879e913b11742e984d3097a112c2d9484589622112080c0cf0201226e35e853d09bd225e1c283b101ed225614384cf0d9e1cc2447c1af07f20a64a28488d8a0204e2445cab5247a16c41b18174910b0844894872b03e5220e225816f089921fe33a8471032d21ee280856d28d6190c20345138a1a144a37ac4d30de921e619d8337192d21de2de840690eb382c1088cd090e70aac66b486fa4a23e542768e2090db2dac7cc486b9bfa0a8477248699c820a847df486790ce0a8481b48679c660a8c72548659c6e0a8c726448f894210d42474861a0c2054242ec20d1a35216e7da845b1f79216642c8d39066e33f242cc33d067233d242bc3cd0f86053a429cef71dfa161478247b99e02083c76c47b78f6e086c1068ed68f6f33e41078cf289fb17a4265854909fa20623dac5eb094251821e4c3db07c20b2a183c0a5060e01c403989b0860f26e40378a1c83ab098498941038a8e067408180ab015a28b45148a23145e17a42b38791103228c43cd830d0cfd040e2a386350f6e040c00781d514b6215c3c880a5014e00d484485f50be226ec0388a5083ab003c2a38635033a17a41838b730c4200d43e280a72106075444e430781e21e4451e8a5d0242159c064813b1661040e2a3819d0f6a17a408186210f220f2451e81210f79040e3e287b92106040c1838a208f6b151c312819d147628b45218a5b060e1e443de8103023604743da87b921b61e74423819314a2015c03888a9108b09ac04747b78a8e06743c7830d108a040c3db87b3106e20642f4867f148521163c787130a56151c3128635001e211401a908916e617d42f889bb10ae294403880a4908b067400780a7108a214c42b85c70bd221643c78817205e216c0558a230026226242dc7a90196033c0a7811b0322436a42cca47002622b242bca43002622a2429c853148a12c444f4853802612b445548459482004c453484387b60f841674841862e044241ec50f01d920cea1a854100be04cc87447978c0a182c874479386ba0a5a3b8c34b1aed1d6e7f482a31e791d164b187748db718fc6368c77054a30e231fc63f19420aac61f463f85460a8462143358d7619cc19a463d896618e621184048c67181c20284b30b950606325840508ea0602315c3d9062a513a2fdceff06723b822ccc48b255503b62fd84da811326242cc813880cb190c320917b1e323c7c076845108b23c6c0448f071e3a002c0328e60802f005ca0c45fb802e500a123c017048d172e00b92b48b7b005ca3f4533802e5192139c01704e514be00b940a8a5b005c5044513802e505a27ac017118d11a600b92d088c7005ca24445d802e502222ac017139d111600b94048873005c9e94437802e260a1fac01712550fb600b851287cf005c2de43e3802e4a321eec01725fd091600b824487ab005c94f436d802e2102184c01725dd0b4e00b929684cb005c963422f802e4a3a0e1c01725a9069e00b92c4834b005c96941a3802e4b720d0c01725b1065e00b92d680f3005c03c4181802e21120bdc0170f2d05e600b879282e7005c31f4171802e172a0b7c01707d9051e00b90c28273005c1b640f7802e0b4a076c6430c8245ec78c80f701da3c6a07bc0f71e3a190404440f78c8619048bd8f1925ce43da076c57301da122c6c580091e0d03b621b8f1e81133c1c044800b1cc1022635e917b1e3203b42068a6b011103b600b80cb0d7a3c7c32391051e423c1c044918f13063c8c3b68757019a11042cf85ad001227347578d8b02da27ea066c0170d7a113c9b984df092e25e2044c01722163abc97d8d8b02da032c35e8f1f220a3c848bd8f19089a112c4c185930b3e063c2488f2313b20db43ab871d0a6e51ac4fb8a0d1402240c23084630a66218a032c1b50899017e1799018807701249bc40378146446493140178c7a068c0d081a70c5618e41178017009e11443cc8573087a005c11781a7034601940278451222a01344cb9283034200dc09a832102e6089c5a3932d173500de044822e802f005c01b86330c7a11fa01bc22f0342068c99c8065002e114401b867d11ae08bc42c9283119206840d1803b17da30346098c110eae4014143868b173a0a64102852f038100de11788c900be00dc0d081a3026e15cc9a08c0d21ea2f6a044c75b17d100de01b801708a208bc0d081a31192223c57e403ba38e242a00bc22f0236005c3a284390076242c999403b802e2bf407b8add00122bba00bc01700760224117803b08664482044c22f00be03341b19237011206d45ff40cd845e06840d191c7045e4a0c22a867d019a017c5f6853108d103360d181a501da134406640ed80be068c0d28531019b033414c88f7266d0336143832124ee2eda01dc22f250601940d081a311922cec60a81350ae60c84066803b01da03dc5a38287292a0a8428690fb173503de222822e81db05245f440cd801208bc4648bb3045e30542b9843f0342069c0a3403b845e30542b988c9164610f422f8b26802f01942fd801715ba00ec0b890d9155900ee02f8b250a6210e42b983f4802f17ec00b803b006e2bcc54f822f00ca017c31581a70342068c31e81a511922cec24e8afd15be122c2968573027210ec19081f503e6016442e8877019a03dc1c084a91079) (ReplayFast.packedGroup 6 0x28d2042c391072a00bc44c8031072e25541c58a2106e20f3c31285470ad6157c2b6814d146228ac484830d014e02148708035007228942138482814f021c0a787bf0f6603fc40e80cb032a26ca043c11b032502161c883950ada24242b58a31061a1e3c2af8a2b072e25540a685470c4a066c1c58a2106e20f3c02b80a7007202140438a2502a6053c841811b023a28b44d9819101961ea42f885f3144e28d439c943a82a71efc3e1902f0f660f3440b881d073a17c44d98a1900f6289a053c56d12120044508814d02a61f043ce90ad0cca28ba017c397072a0e444aa819b071628841b883db079e00b448483290c4a151c2b5855f029a28c4515878f061a00bc00780a7014a00d40a987bf0f861ecc40e89b300de28641ce81d5079a28bc12e8665142100be186878f0f7a438408d811d006a064c4d980a700de06440178a19019628441ce825d0a9d154e08e812113661814516432987b60ca40538001221914fe407858e8653009401881390bce0e441ca802d12120e5c4aa838b14420f641b883db079e0294003800900d2014c84a89b320fe287c08e839f01560ca2255c39f02fd00b61ec83db005a414c00380a480630e5c1ca839112aa0e2c51083d906e20f6c31685e10ed617742eb8a25145a048408887bf0f8240bc3d9879d006212ac01685528957255451489090956014c05344ab801e00bc4108a1080632554512853f144228b40908a290336015444c8039095600c40648909199e338c5708555102e15f42c08cdd19b619d488540318062154e06381188063003c018809104ce284229fc0a9015604643ac800f005a284444c80390956099c048411182a2053c01c80a9015622640168118820301b41ca839101ea02b4513838b14420e7c1cb8955023a066c1b887c90f9e40bc4278151029e22fc0808a23029a04e42f085dd144a28a401c8111113105362b2856d015504061b8806d072a0e2c1c88a21072e255408e87c9205e054401a87a101ea02b4513878f03360f6c2ab8621095e12a444c8a250146178424d847e80db0e541c880f5015a289c1c58a21073e0e5c4aa811d07b616fc30d85cd0b8e28a4516860108ba04e451585690aca242451180cf061a05f43e587b30202003c009889900da029207ac39507160e44510839f072e255408e80f50b9e289425f84bd096622645178a2700b605fc37687cc81eb127c1ca838b072228841cb8955023a1e3c0cd83d906e21d5406980f50f921f1c81787f1029e155c2a6855b0152288c5158909097642fc4568a2481eb127c3178a21073e04743c7819b02fe03d481788170aae15345118a2b02e2130c513805b113103d6510839f023a05f424f80d309c21e3c1b8814f0152020c484855b01ea227c41b86d70e29034e510811d0f1e066c1b88a290aa6205c310902f0f42053c0548083015502b61ca838b072228841cf839712aa04743c7819b06e20f6c0a68a2b01a602b43dd902f20f21f1c0bf805700b62264052800f0a7e28a42a98829102e2424251802d144514fe1ca838b072228841cf845d0a660e8e5168609116a28d2069c391072a0534515839712aa1734069855d145102b61c88395029a28ac1c58a21073e0e5c4aa811d0f1e066c1ec8371029e02a40568a290156154c85f8083019604441d18898815b0e441ca814d14560e2c510839f072e255408e878f07b20dc42ee845d0aba14cc5168609146a02b42ad8909217e032c29f88b2815b0e541c5839114421cb41cf839712aa04741b883db015a1df20a6c39507160e44510839f072e255408e878f03360dc41ed854d118e1f243e387a1205e05340a888470fe200d451184a70942226451280a70ec217843e8414d87220e541cb89550b9a28a406985650299034e1ca8391072e25542e38a2d0b7e034c09c48c782fe05f402b805b019e226448480a5005a05362058a22815b066c424884f205e1f3c3cf815102fe129c01a80570159034e1ca838b072228841cf839712aa04741b883db0bfe180c5158a350efe2124427902f0f9e05fc0be805700b6032c06980cf1132287c48480a3140600d4054814c917f179c30688bb8c0228d451688b58e5a1df2459c17d0f9240bc3e3878f03364c8c0a880a90a4622cc3f885570ab6288c48483fd023228940168039113122ce25184a114460ff451248ad81960e541c5839114420e7c0be87c9205e1e843e38635093e18bc1cb895503360dc42e7932302a202a401c8899098a130c25c8a2f1446289c3c888470fe228ac2ab8a310dc215042924193823a04844d98a2d0c0a064a088c3710f9240bc0a880350f421f1c1ca83910162138405580a907b20f6c0888119005a288c2a888ad0c421e44a0e8a2e915b0e541c8849f095228943b0c5e1230e120a088c6350ade15b42b180a71462288c515802b0f1e2844423830b144e2f34974825d1431020e510839f023a0f641b883db02fa05fc0658057022a04443b090bf0c6a151c2b68a311456288c0698a1f0106226401580a3142200d418581510f7e20c63cd871681071e3c510839f023a06641b88059095e286440b902f02a2020c3f9830b10622842455c4a9102e40bc0a88035007202b60518898815702ac48480ad145102ae05880ab121d22a602c825f011d0e8e0cc84a700b60e8a29ac4cb0bd214d21d1c5f90745229e1d98194914b)))) (q (q (ReplayFast.packedGroup 6 0x1cf432e906a80b7195491f89d880630e541c58391005e28d41cb89550056171c51685cd1452184c2df806d1366181409c85650ad224241868a2314420e8433f87a3105900be1ca8391072e255401585c7145a173451484630ace15a45188909005e28bc34680fe805f0e541c8839712aa171c51687390b9a28a430e862904c2286434d912d13b100ae1ca8391005e288c02d8a2f095a00c404280710bae04e40698909014600ac51a8a290a66159c5158a310be6218a015c391072a00bc018808500b601c42eb813901a624242a3802b144628bc256839712aa066c1c58a2106e20f6c1e780a3146a0e8408187230ac21db451587250be61dea081ca350742288c51784ad033628c4334830d0c8240b4350826b113201cc0528087001e20a2069c547072a0e445118a2f095a0e5c4aa819b071628842b18a2b014628d4056c3a10be642da038c02b072a0e4451680ad072a0e440178a2300b628bc2568031010a0e5c4aa838b14420f641b883db027217842ee8a2514520fc42a88071146a1a7450c861510561f0c3fd9083084202a4055800f023102b61ca838b072228841cb8955145a04840158485005e288c02d8a2f095a02140cd837107b60f3c3168547015a28a4069856f0ac619a45158649099617a43b687f10e4a14fa069ca290a8e28844aa8a2d0242288c51784ad033624240558103210628ac3e0902f0ac2209c40b8a31260e18542f788291132003c18340ad872a0e440178a2300b628bc2568031072e25541c5837107b60f3c29980d280570e541c8802f1446016c51784ad006202141cb8955071628841b883db079e289c0568a2d00561774299813901a728ac2b48103121102b62eb81390bae028c34f86410ce619a4391876c8147175c39c83c30ed900ae5148551095a066c09085eb0f3e188441587c51fee4c1c8418151142222640558035005651a202dc085072a0e440178a23072e25540cd838b14420f6402d8a310aae028c51a868d0d26289c25180ad081628ac07f8a2d0bd6034c31089b30f8a420c05480ab0203038485f40ff8bae1ce4882876c815b0e541c8802f1446028c51a803100b628c404285dd0a6604e4515856912120c342ee8397072a0e444aa819b071628841b8868d0d2a1a4c8968a19144e1db41ce88470e6a2ebc323825d0cb22842038c4a90336048439687b50bda22ac513862100ae1f143d084ab02a226cc01c80711131028e1ca8391005e288c02d8a310aae00c41cb895503360e2c51080ad027217842ee85d7014502b63bb805b00620e44056864927161acc2998708815b18b41ca838b072228841d0877714621db439290910ef2158c42585c51211016e32a83950722016c51a80ad0c8e1a3c3398a270bee0e541c5839114420e84018839712aa1c7438c877f0272276442485e1145a204451281210e5a517a056c395072200c402d8a35005e288c1cb895503360e2c510871d0df204e451585e10bba175c2a580a3944a28a451684a910e102161c883950f221e2c3c78a2f146a28c402dc68d0dee1954323403187220e541c58a21072e25542a986250bce188c0178a23033600c444c805b13660e7c0428851014602b431084a302a502b61c883950c4a188c511878b146a051c30480ac8147179c1ca838b072228842a58a2b0bfe0e8a042c37107b61f143d08151095600d402b80a280b7179c0cd86050c22183c3058a2d146a289c515872d0f160e8425180fe80630e441ca838b14420e5c4aa8553005e288c0cd83d906e212bc01880851212156402d89b30c1e182c056ca27011f102c515405b8c4a179c311839f011e016c51381470c0e28d4515878b019e488a047c17f0f9a1f1c3ce87f10796023a042c371072e0e541c88955071628842a9802f144602140a780a907b200c425785e7033605344d98083015a1f34080879d146221140478a2f04ce198c508414d8bce1814308860b145a28d4515872d0f160e8407fc54b0ef502b625786250bce188c0cd805b0106289c3e381470c0e28d4515878b0a961fc2042c4af1442255431285e70c46066c3dd87c5029a41e407f89b300b6289c0a38607146a28ac3c5854b0c4100c651089550aa618942f3800f002624248288119019602a40a787bb20f21f1c07f89b3073e05f2017c397072a0e444aa838b14420f641b88031005e226404281390aa6064c0a78151015200d401c8a25015a003c08c87d1015502b61b88391072a0e2c510839712aa00c40178899010a04e42a9819302a200e451281d50bce02b451a8611028e26cc513839f02fe129c3e6879d108a22a45178695143102b61b88391072a0e2c510839712aa00c40178899010a04e42a9819302a200e451281d50bce0ca430286011366289c98e80ad0f9a28c43ce88450cc228ba194c37107220e541c58a21072e2554018802f1132021409c85530326054401c8a25006a179c516872d0652164421987ea86530e541c5839114420e8419441d5806a04e42f3833f13661814308860b145a28d451583a103a90cfe09c85e7073e016c5138171028e18045158a35145a075639681d50653204c427877c83ab163c2c884cb086611ec5144193944204e42f387bb20f2053407f89b3073e016c0a9ca27028e22ea07fc5e701fd05363dd87c720f228844aa85530bce12ac4d980ff8c0a184451680a7867e) (q (ReplayFast.packedGroup 6 0x28d45158a2d0e721bf43838a31143e0c0c1cd805b145e12f434a8a2525f6286401c85b904be046c804405b84d640b2017c4b3096e2894517803910461d9a009c955006228a42e68627093e066c00980c900b628bc3c890890c4200e43e28a25029e12ec08d811d144626cc0c880e11456102c017405b80fe255451485cd093e130425e8a23144a01541f880392112100c57c401392aa00c451485cd0c6a016c08c890900da1e445588a2f00261304511406d8c6a127c0cd90890c4200e43e28a25029e12ec0438a2300ae01b41e3405b92aa28a42e6849f0336003c0418a2f0f22206c310879d0f8a211402d814e810701fc5148955098212f45118403144a01541f8803919b101c603f83cf06e20f645108955006228a42e68635093e066c05480ab022a04640078083145e130425b84bd1446100c5138a2500aa0fc4045803915f201c4310408381560f6431a80a90232003c08a83cf06e228840188a290b9a127c0cd8791010a00e451284bb0966288c513808b0fe21f1c04189b301c2023a045c5f10bf228ac07089b2810b09ac3c88a290b9a189c24f862f033601c404886210f4a40bc0a8811b023a048404389b3145a038451589ed0be2124c51340319452173431a85510aaa15245118909145612ec26184c1144a2264517803102221d9c08e80a9020226ca018c6ed0f8100560158397072a0e444aa819b071628841ec8371006228bc26084c5097a288c44c8a25002a187c2ab854b0ab228c451589090dc21c043318527143e2844054839b04ce0bfc9094015872e0e541c88955005600c451784bd144a173c25b8a27098a22642608a230c4e127c0cd8371010a02a43b387c10f8a1e7400a8621108e17dc2f58a2b146a28b439c868d113900561cb8395072225540158031145e12f451284c5113200e42608a23093e1e3c1e58a310122198c00a8a10810b0e5c1ca839112aa00ac0188a2f097a28942e784c5113200e425b8a270982288c31a849f0c5e0e2c51083d906e20f3c03680710ffe02141f78467081628b451584d3234502161e7837107220e541c58a21072e2554015849f006228bc2628899097a289401c85cf07b218d42608a2300da01c425b8a270c5e066c4ff85230dc228c43c78621108e17ac51584d3145901c63e287ad02a2022c02dc057010d00c601583950722016c25d84b31446289c018808e80db003c0098119121100c61ca8391006228b4015805b0966289c2f584bb144612fc44c839712aa171c3c8849f033601b451885570f3e20ac983406d872a0e2c1c88a21072e25540188a2d00da420c054802b00b612cc51385eb097e22642e387910c6a127c317819b07b20dc437086fd0a4a1be451a8541074251c4a3190b701fa2422036c395072200c4516802b00b612cc51385eb0976288c1cb89550b8e1e4424f819b071628843dd902f20f2205c2ab8a310dfa029a02dc39507160e44510839712aa00c451681210b8e00ac24f8371079e289402d85e90bd617bc5158a27136612e425a8899144600e41358151157e1f0402b879d223e0244009890880b70e541c88a25071628841cb8955006228b409085c70f2200ac31a849f03360f641b8806d146203d44d9807100b6226401c808502a24234515405b87b20e441ca838b14420e5c4aa802b093e18d43c88031145a03d44d9807100b628d409085c70c5e066c26184b91446289c2ab84350f3e1fc4415880f094a163450c84c90d3644b429240858f22066c01c8151157e40bc02b881726de156c48440718b8e066c0549083205e205c2ab855b1446438c484406d872a0e44512805b146a0e2c510839712aa00c451685c70f2200ac31a849f0c5e066c37086fd0dee28ac03680a9210640bc40b854b1446108c26f852080db18d431784df0a49016e1ca838b072228841cb8955006228b409085c7005618d431783a10e5a17b402d8a310dc21df4424902f1022420c2c780a90992149202dc5ed072a0e2c1c88a210e5a0e841cb89550b8e1e44015849f03360f641b880f51366016c054877d109e1e7c44f854d12120404515405b8bda1cb41d0808480631e4401586350c5e0e5c1ca839112aa0e2c51080311462016c39287690e7228d41d08071144a173c0368a2b09a6148429280a9011a17dc51384b50c961012046c39507160e4451083a100560e5c4aa8371010b1df42e7849f03362124427902f0f3e1d9c2ab88990986288a038c49f097e12cc44c8a2704d617dc148405b805618bc3b683950056016c25f86270c5e0e5c03885b30a1a013423e407180b6110c896405b872a0e44018802b0c4e18bc1cb8955144a173c02d86dd0dd201c426993cb0b6501c61ca839114621e4401586350c4e127c317839712aa066c1c58a2106e228ac2a6806d146a1c344d486750d321a6c2dc8a271432046c2f8839d04c203d4310808d13661f1448481230fe901b62a687910056127c1cb8395072225540cd838b015a288202dc02b0c5e1db2018c791005618bc370876d005618d4370849f0c5e0e5c1ca839112aa066c1c58a210e4a1ce439e873b20d628d48bd865b0742148451184d31456152c2f9877d109e1e7c2e7840b144a00be2598a2680570e441ca839712aa0e2c510802b0c2618742e685c7145228b40178a35074200c451886e100b628bc818884d104e1aac13489d91422) (ReplayFast.packedGroup 6 0x143c36280ec8e6b168c09c41c38856461c9ef81e9017a00ca0d2c1a108d611bc0e181a5208d1cb63c0947a89eb215427a898681eb0d7490380f50401055e0ab834702690d061a089a0856f0bd417380f68247048c26d42b185620adc07b47238b5e47ec89383610ce6478238accbf0422365237ec2810c3e0a941518cd08df343648c3842b21a64f7c0f480490def00cc37ac3172889078607b83dd03c206e2379c36306691bb635f835d067d1ba61ae828e82ff0f64114817e8dc30554026401f803e03c444746dd84021d342f091528d570d8c91e813d00ea1a3a34dc04507f61a6609f9366843b086c10e468f877a4a5233fce6d1cc60a946f145c98756096c05144a98c4a18b4904402f895217240174661877203da32dc86f10da3e9a314ce311c6a13a471646219c12391c1518e308c3f34346af8d368c3b34946a1820f1a0d17fe2f087728b9705cc2d287ea87ab0f542ff84750b95186e31386350a89186632690128c2b11ac09c427d8e3219041e1866f04fa07aa309c50d28291846325883c8183055406045f98a0e04e22f9c6530572119c14945f1809e4e3c02845efa1f212ec23f45ed8d6e1cfc37a45e985e243322e7c2a126d115e62aa85788b8f0f441ec82af06cd171620383c3097a0fb22c0c7550ce61aec3c087490e9615cc1909123099d127e249844a833f192c24f407b8c1e01ec4f8419d833a1604560419d83322f440ce819f0836006a2dfc41b082610fc295857307f2138426c45b78c16229a2c7c64309b506662c78bd9033a066c0cc84e10a1e02d459e45b58b46226a0ccc58f17b2066492f8b58833306740cc80d70b1e2f64295925c8b1f163c9c38b588b230444225458f80162e8a039c4b900e5163615e86808b0300145d1456fa56208d22b5c2b92125158e15c86808ab70af44d14559a016072a2abc8c30599154e16b942c8873417421c45518016313a2a7d063037915361d783b90269152e44b83bd026910e621c82c501ed151e12a81ca8a7f0ae4a09452783b20b9c0e54525861a50b2291c25500f113fe178901a89f7089c24044c58b0a403a25ac0f707ba12be0f181bc85c30b84a3a44ad855a01e2255c6352101129e040806288171b0c20544a585c60abc14743418826132c21f42fd86e60a0c17e87e5068111561c28454894718042598138805b130c01643bf84420efc07b449f8c0e172a23dc7190d664e2c2ee86f088cf0ebc0e081bf062208ba222c56727ad09661e783db04b1108623282110d15102e1af833f852a0cfc14b43cd8ca607040de8299039a503c86484e1120d0f2e35e84dd09b6164c29b8138873f143c81586450c8611341cf8406878f141429c43c18b5a11c4235846f0a1e140409c83a10747182c3079362874304f409b838925810e7e1fe84dd09b21914222431d8d72193c3798803018a0a4c18e80e300510dc623292ae80e701cc4f1433f861e1d7494892e100f10bb61768351051d0ca68b581bf038209d407b430d85ce0bd41ee4307a576091c96542eb85d60312148c137114e04ea135d1bb0dad09a6074813c82ff08040ff8357069605fa133c3db07c20b32120c5b1259107562d892370f02417a090c6430b5a048426f4193812e013a0bfc24301ed05f623a923282c7165c8d641538a1e47ea0a6c51123f5051e0b180c282470de406141218c8619042d6852f09b904762b180c2823309dc04f411182aa5042081c5ab09b9040630090a10806102425a8643093a136c2c9817081ff43a4297943c81fb19d4066c44d0d7a463c06640eb906603aca1a40f5852a4d8403c40e18d86433427a897a81bf0f0445240d38f5e1f1c0be40c981be0652056c7810ce61a82055c4c3004a0292053c0e722c1028e81887dd0481024618d81ea811f001c53a408d8ede0e5496d408b85420a9475d40858a0e021420440879e02253c76c40858a0e020e32184dc80e308440d8406d875e08ba02dd307221e2112018c6b70a22136a017c55107e2207a015c42720e10056001876480270e541c8838b072e0f641b88a2112aa066c015849f0c6a005451485cd0062004c44c84c5098612e425f8a2f1446289c512879107e200bc05480ab022a0464045800f10361fe4210402f872a0e4401580131132130c5118015145212fc51283f1098a28bc3c884b906e20f641c58a21072e255401885cd0c4e127c317819b005e188440c87c5100a053c84184fb023628b426485b50b6e1cf4225402f872a0e440158013113212e451384c314461314517839712aa005451485cd093e066c1c58a2106e20f3c2fb85f10bf228d451589b30dfa1c1c5188a1f06060e6c33f902d105e09848178a19029e01bc0434013802a00ac1c88395072e25541c58a2107b20dc41e78071002618640178a23097612d42608a25144e28bc01c87670bee17c413587c1146a28ac3ce86fd215a1c1c5188057143e0c0c043839b201100be1e78371072e0e441ca838b144200ac00a807112aa28a42e6849f005e021c0a787c1104e016c517826b0d55016e1b88397072a0e444aa8015145217341c5802b00e20f3c510802f010e053c3df880507b2004c01884b7097a289c51285f70bd60fc451a8a2d09fe1ce436389d8805f0f3c1b883d9072e0e441ca838b144200ac00a807100261864313849f0c5e25540cd8057005e289c2fb85f10bd6))) (q (ReplayFast.packedGroup 6 0x24661c283668fdf1fbc7b44917854238aa489cd7d09163b4a487c20f041a34d2486c5850b163b82484c90912164edc76b490b86720cdc78149099f1a3f2c19e8ee28fa3122c2094797a8d6044a372c79724051b2e039937a87971af41e5859f09b9093e127910a888f19d4223858f89221b2a201c38b0dc905c62c7850f02e2100a249c4930fa1163e287858f08111d063a085b88abf15942af9278920f0a9449e40858b260212482d37b02de1e52481c501151123fe33a844b089a12443de48fd8c82101247dc653244923de7e087571f7922362ed888c91e317542ed84d8832301f40039427032123be190875d10c523b6362833e91d712fc4f148d98a021ef246ac75f0ee60e4483748cd908623261c68234918f41bc95d9258874311c41dc83a08bf315742fc48bf87a608e245dc8bb1a9208347a148bb842221c468448b584ea44ea459c171280108be362822f067d099609c8991079508be402834506a208bc13248ad8272192c45540838a0e020c455c50722c51ac607b82470d621a8a454c94b018d109621281388c2b11bc30a4115940651b408a48a5a35e497a450c6bd1079227e107889d8d7e455244ccc971e4634b46db91ff1f59223e8828eca910f0ae480e4875837a4ac44264873852e0e1414948718436083c693486f8c8619ba436cfa90eae3e9a3dec59f0f79218e5508863067a0ce476e4863a0ea3b4242acffb0d451d9e108820d1e9112be25780f68e2b1c5466187671b152146108820f1a09213e15090f0909b42bc11a82790d45016e02d868883af075c0ec80f690970b1c07b4849a1821e82423c4590d15211615e944c908334ac686820f1a9920de2039479080920be1a880f6905b06f41028a94904319d44c6481f8d8e0a9431047ef9ee216147b547459dea3a7c7de83011fc51c9e32192a88cd326442b2813888c7190c9d3872720290e5e68d83971a9201fc3348a630e890e5e3348d1b000a0e5c23144f191ca134ca1984f105a651ea3a8c0bf2579118e49b8c1e872f346c00583970c86138426e88211a6a13e417888e5000a337c14b812302624dfa1cbc821072e451c40f4397903e118c14183210c8206c410282010c9634a469e83970fde350a3a2c005183d19a63258d3c88c72084802881e872f190c3208321066e0ce467c8d4f246e16c49b9875102760e5c2f08745090510b635e84db09be192488293470e32140c3468463085a19a22cac6c30ce61d421a4c59507220d2218ec2bd06390b4ea0f824d0c86190417888e3203a0a5c18a835105a520a615a938c904750f486783e9027640fc50a40db82da14c406d481f8c9a342a3f7ca3700fe13bc3f08d4908ae114c3268b071606342c8a39005054606c40d7839b06ea0bfc13187f30fde12243ea85bf03a51f8627489a086070c0c3f044ef89de10641fc407f9052441c40f924f09162aa403f8823214a0fc61a083f11341208e4149107103e493c2458aa9222e16fc411407f9052441c40f9309249d015603f80549053445c4148823800a208a414d1171552190c320841b255e0fe422884e108961214209852b09b64294298800b2211208e3248cb6904319246a6481f8012445a07ac6430c8222dc07a481b8c8647c240cc2292545205e02491c8872b0e549c94813862e01e2408c02106264142407cdb3067236fa402c311062a508a050c4bf0141200632286410016077c38f870d0c1219bc3ffc55f0a89195e0ef86410e3e19ac32285270cae1f9a3fdc14525f6126c9ba825324ce4b2c3fcc03b00f91fd63218313062e0a4a3f8d033009d04b603e800723ce04b402747e98642139a3f2ce691d6e40546c947dd8c8619048df47d1893204e226bc5030a6e135a3e7c16d01e6035a009c0130edd1b3623892fa8d97125c09c46c98d921b2c52a86cf14bd1b2e36686cb14ad1b265198a310d9228a23e6c68312fd1f2e3e48fc70b163eea3e4c5870b123f022f2c3970bc91f1e19087c58ae60cd23e1c6532706210415f9053080d1efe1f083d90472251a091c123018d1ef62c981388f771abc33547b584da09c44d3454b852a119c80e44c18c9a01b615c856b261a407403681c088631c64324837d0cde130421843ab8a1e41c2051c3ab0145075635d81d48a930f4c2a545358a9214d22ebc5d70ee91d1632087448f5f190454247ad8a2e45b2355c649275517ae36385ea8c7b16bc35545a58d7a1c321dfc225077d067e31e819e863b147c18e40898b4a02223d4c2bf28f91e961a9942888d3180423444a98952128a1dcc5ad073d03261dc80c888f7192423d41038d82040a31ec64b0c790db6164836c8487090ca2147a3868a50923d0c649271501b6188806c89471754251479d8aca22823c8c677110d1e3e00492928f171c6435986490dde0e449c541c5838a072a304c70d0c121c2a3bfc23304ea46ca3bec0f707ba078c1c9477b841e06b40d881f303e20c1412e82a305520e743f4445d8c3611723bcc67d24591dae22f921a8ed3000485047158e2a08341078cc88ecf083410d8db28ec3106c02d4759866e07d208ec55d023917ae31484ed09f23eca247c5eb091d14d62e085348c3f1bf430f88731a05170e43a820d041e337a17ec39b05f9123e24785c310011d560bd919e8e9b0ec403c44fd8b8213f239fc27101ed1cee10891488d0b4f1c34283c28e73) (q (ReplayFast.packedGroup 6 0x9ae1358eeb12ce037c77d8459000a4abc631426b81be25cc4bb8ef112ce3acc4bd82d31dba3bb435e9049001219246c08eef09160a8c3ab826b087d25ee4b989771de23acc768897b1dba253c776497b9d66259c17893a511ca433c14c897986d60ec447181cd035d25de4b380df0d7a47c40048d83091616fc0028c6492e725cc4b3930f12f23acc7768ed1041e3b748cd91831ddd25ce06f896712e625dc4bcd23b0cf600243c0824d0f561a8439386ad093925de06f930f0d7a47c435e8ee323363c043398781054640148a381b106420b5c0028009040a1edc3a594470bca0fca4bac4e1281d25ce75c845900124c246bc496f8d6e47c24b5c6b72205259e06f896712d625bc7668585218a138481990b892df25ac7568ec70d7a144c3088ecb1be23b2446f88d11d7d25ae7568ec301be259c4b7896a92e31e4407b496f9d9a25bc2628eca92df1acc324896f20923afa4b5cec31d8e3b2449f80de92cf25ac75680df12ce25cc9fa80df12e225ce76584e923823b224b8cebf01be25be3ff8ec892cf3ab43928b7116da037c763896712de3b247608ecb08b21dec1518ebf0cf648ec9848d7b0f02094c3508655236e24ea4b7cec90c9241a43ff8ebe92cf037c4b3896ba81a3b0a4b3c5471d91256e35e850f2056497c26d81230a7a256a26bc6bd0c5a18942dc84d692c740cc86c45ffa10a147c3c585ff278d021e77280871e090ca632588a12846433c439832884030a8c0d882050cee08044aac32120091f663c887d9116e03da4a0c6bf0c92412249fc6bd23e1212614c8680901b116451b46e58a821b923ffc20f08b246bc424442d8a8210b239ec64920d6144488d873d278d1ebe29892048c131164984454788b20fec21e84e10ae650f206fcec50a8e037c329860905ae0bc417a8edf0f5e075c91f8ef90ffe41bc112893e8fff3b1430482f123ea3b7a3d7cec50c120bc476f82d701be151c8cc90b28c133b142a381db1d8a151c06f865321660e4c0e5923f049a095477c8ed3095a20b476f40df9d8a037c77486091dee00144aa46099dd2151c762800518c2106c40683f88a8f151c75a8ec50c96182477b8ef5247e3be43d78edf0546253c769824d0362081496547af9d8a0b4c44f8ed28c133ad42a38ec50c96037c26488d70d663bd43048edf2326412477c894f1da5182638c86b305e2002c4f286090ffe1eba2a3ceb51d8a3ba42a38ef71282002c72b494190fa037a2a3cee90a8e250477a4547839a3b1406f837d0e321924337841507f21384275878b0f4237dc16186af056e151c07b495594c631824a5c2990f41250676281ad040a083c4a0491b853e41f22f9c2c90a3e1e822b5c6bf0be615aa13ec6b30e32441413e947706221eba194d17b12961c6448d42ed85720bb4194491b8e3e0b52406c0df09c213ac3d082c91bed1d1e1ec90588df313843d045238f42100c99544f18d7a194c32388a103b6195c85992b10a260b3a06fcec501be148c76280df12c613c237ad3df230e1bd40f490d908561be43f5888d097e00ca3a0c2b908cd037e06f80051d89037e63084f105023bcc35e8eb50e82136c27087471bee0a8449b8ee9101a140408b8ec50016395c089828505ae246c06f87108e8f3bcc35e8611126e3ba2372d0e924f20bcca1a87d30dc913c67798edf0e8249e48748ec505e213c486747418e8e3b7c76289550e82258e32681db23b11d1e76282f10e8d257e00281db0a2610c23f3c1db0cd64f043f349559d6a1d04762852b1de6150435e8e5712aa3ba4002861118c245d46fb49559d8a00141f789551d8a0bc476f874112be31847628ef30a82395c29b87410a5610c40ee9175056e37dc288878a92ab1d043a38edf12aa257e8a38ef692ab3bcc4aa85131dd11d063a08ec50a470b5c77981db0c9a50b424081bf0d7a47ac32b85228e833ad416b87471dbe1d047748ef30c9614dc29e88a11bee257c769884f19ee060421188ac92bf3bcc4aec6bd11a1255e3c582cb0f411d0675a82d70e8e3b7c7628ef3000a318420d89551dee0a8c2a085370a7a255c3a08ef51ae633dc92b8ef30a82395c29b8ec5000a31844ae8ef30d7a137429e85411d8a00144f580c50b7229d449d47419de60a8c0028c610836495c72b800518c21d044aec9fd1bed1d0635e8647000a137409180c50bb229d43a049578e8e3bcc2a0853d18c2106c1bc811712ae3bd46b98cf722de495c08b8ef30d7a137417585b9063224ea4abcef30d7a318420d864724ae045c35e84dd05d6048c18c85d90e831d0438549559d8a00141f787471dbe3bcc29b8431039a06bc14c82a10f4214446fb47479d8a3bcca1190cf0e8e0b8449ad42d0e9a12023a3cec50e8e3ba477994230d8a0014325861118c224d4076474792ae3bcc86786c510e63b140028c61083614dc29e87470c823bd46b98cf7101204e44aa82d328f60dac1d886ad0d4125569878ec48e8f002ca1190cf0d8a21cc810895506320b5492b86c5287a048c3a3895b8bb216e24abcef30c921c644aac6c50c8e21cc867894b8e161d0c33b947a928323d4769493fa11e3b4a49ac4e11bee0a64005940f1cad119ea11846707d124c615f92b8925f1b1c899492d8a060f2a212c429084924ae2269373254124a626989de924f0a8449e49258c061c42490c3d905f524761e983db06cd) (ReplayFast.packedGroup 6 0x28ee00380ea94734dec0a3887b0c29240e48188fe925b19d44c480cd125a1ef22f6c7bd0abb14141e5449391061012224c5ad287a43a42ae850707821122104c5ed04111126249844888ef11dc9ac4a3782ee3df251ac4750b7905ae253816b087d28c68b98cb080ab11440b69015024a10d409f805500c528061648a00945f2c5c7034a2da3b64eea515c58b26d528a673f91751c39289e10788b0944b084410d8f06941708147fe4a0994120a845054a239eca344c70890251e11288610283cc943f33c48a48c5a8ea31d444fe4a1d857e03da50dc5ad01fd28668be8f74942b431c7174a11854223ca506c3b10d4917c625c85f094170a947894a099c020a8c70d4a03800a31b2500c0c713fb06fc90081c093f71af49f749f7857e42c2423c757108d27d61ae83e30f4e1e8c98549f38d8a26b24f7d11308be492402e91c493db194c8094365867207cc143820506c9272619c913e937f116c98f49298cee25aa482cf5d118f47c47b147e7800a1f9a358c6770d61128632988c6891f128424748d58c4626fa45dc62d139117ae1f785ea888f140422342098c92082240fc281103d17de4828404814717dc051480183da22ea173c2e710011ed61ed87b48a971afc2a5454987a21522315c31b0c5517862f088d4874316b41d048338ba624a2372c8330dc9093e2d6824e810b11bc04249eb8cfa03fa408c0e310211176269845c93d315b4871488b8c9a4d42073c88b01cd1d461c78750903b176450545f58d7e514a069c6b31f7d033e2fa80cf01a6207236ec67b0db9215e0cd88568b8b192c2e249e79e1605dc7b749e58d6e273a4f1d1f11e21277e33b89d381ea191a4e7d1f11ead2736362917c9397487c87449bf8b2e26fca1e49c982b245124e0c1390b2e13644dfc5df052114262cb850893770cf448849b98c4e197a4dbc62302ba165c148498f8d86263a4dac2c30051006607980188c530d8c04345eb8c5217ac2758fc4936716a40c581369363138491449ad88b646c49da49ab849603da3a5c3630e9648f22dbc1550b5e47a48ea911d01d216da4cfd08b239a44720b5c16b15b109a61b185af04d247a24cec29901e248624ccd30b02791d2e88e874b26e1265e1b1923d223a4dc42d483bd28b91d2e2d489f08e474dc42d491608c7b19cc3c090eb0669165633986bb0f02485c3a5426984d218f21a4c5af0e460d841a485948bdb446c0188649108a0af42f64993a3e2327a4c8c5670e111d2e3c086bb0ce6175e19a85d70e950d36107834c931f478c14a457f8436408c84d81b109c215fa4c3c4eb09d239021afc35f24d5260e32584272801260600087fa92ef435491f457187ee0fec20a84e10ae1090691b82410096425a4b3c2d7115124ae33c816e8ff7001c3fd488b8b622ad41b093dc8ea719e4306c92b0e91039e2d88ab50cf2039c3618361111618343a9488ba19a0d848b0813c872b48f41ca909681cf16c4866836101ce04f21cac395111524ee1908334921b13b405c48a98cf248fc3e9893b0ac2022422684730a59224622888908997138426588a8918b1b0c9a9486b89d623120bbc2a302ee40123d5c3372659186e270943c89ef192c97e416f88e248b4226864b02de101225bc2a321ad111e1ff8507088d0e2e12992ca869b07cc0d88321053249aa104c209223621141c592f284d708348aa40878c36021c135896701be192c1a684f7096e00249e287ab10d624342cc81511e09244e10288f4921b361c3d78d6690d7054477e47ab9d7a3adc2cc8d7889ef259c30d808701be12dc16980091dce35fc4868148896f09ac4ae8086864b1aec33d917a82a329bc802408b8d7645ea043c26b12ce037c1a6808b0c3605441928087096e1ebc32584b725f213842048451261200246c344b79cba161421f80090916359a043c4b70672021c8028efd050e17fc1508df8810f0ce41408513200a021a25bceff0d7a18446ff8a9d1e050c9606f81510c36022c1a68967096e132419284f71dce24349a044f7864a037c9a08585113e3c0a192ce5305e21afc1928e58896f0544045826b096e3b8435e86110a2637d477290c7041e3b8a25bc151011609ac4b3832905e21afc77d8325841e45a414b4199839a238a0a8c0df0c36022c1a6826b12ce394476d84b71d9e05442cc80091af9054676a86bd1db62ddc0cc80050c22144c62e8df318463b6476b9005218e503c05981af064a0cbc10d821509ee05440e89060896f037c4b3826b0c363b6c1948ed50012244c9554379854621aa045c26b12ce037c75784b71d62186c75e83791d7a0ce435e826b0c22144c6f7808b050d186ea06826a896f4c3c75e832906f33adc9558009091635e2194c2f10d7e0ca21a6c00b12cd09ae4b380df04d6186c1a689771de10d361bc861b12ce037c0048d81091610fc2b98781049a0cd43d58243015a0d3425b849d056e181c3e949778b3225da1bcc61b04d60de476e8ed11d66259c776820f0016395497c81b109c20a6415187a11ddd0de613584c912ce4c3c1bc461b84d6259c06f89810016203478187af1cb10de635f82f1203a0a5c4398005001600241b5947b07a20f4ca19870b063e26b430d856106f21c6423c80a50a420b540288146930309ac4b380df134213a4002923f2336319c8dc807e92f7106c1a04977801236024b9c2052291)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81433a88990396112c03980508aef0b2c21b85771f32218c8024577886e002c2aa82a3200a23cc0d88909043619d40b78d2c8aab10dc7458faf16424e7a0b3c6b710bd035e1658c95200a10dc43c40619606035c0308ed517062dfc33a91051dfa250c3bd8efa80c3035c0308b030aaa002c33a910502cd155662e8ed114c64ebc76c43eb87d64d0206bc0611606002c06b8283129a45cc2bc8b48850732447ca8e87255e05b42288675089a112c2b98485024e129c09f94111a4d035e0058283129a0cdc8b982870542155406b85770af301fc9e5457788360a844a68b01003e06ac53940d79d360cdc143829902da14c497c80d709c203c40628e388aab0a1c150829b0aaa0c042bc45558aee3142141c00b0aaa17ec9d782828bf70a8c80288f30642298c7418f9b0f8a4d022aacc4d060232321bccf991f5647fc69542839f320c0474540619606002c030828306f23b5477d820f03e606c42fd82a327e63bf21bcc00b0aaa2cfc0b3c37902ce0a8c4a1914703620b5c10787b711523c0a0b3ce5b0f7214c497c81b103e613840b3437986f206c410787b91bf6354c72c45558cea155415182a11db237cc401851f0c9e220c8088451168915560b787b703610a0e6238c6518ba318c298820f099a06c40f984e11682059e141898a80c3002c581884100c2200c28f864f20221024237814700520f641618167018d01861f780a90aaa01845a48fa7054625da030c061129a0cdc8b982871d4e0a640b692f90d320492030c7b30546451c47981b1035e0b5c10281cd0cea072c11d8a91155a020410d806102da3a22556c08b1a592a462388b4700a11ece74593a30cea022c7d745558af228c40b692f90a62036c16d82d9270e035c2bb8555054625348028a91036206bc56183230f662c42420cb3f07de21045568b49929a45cc7f74aad984625de47989771f512106420833722e6219c143484198460a140d881af05ae08140e6884108e2014c0288aad0c82072c5a3c07324592ab68089401150f177c854484198462ab454384ed1f56086c4204b458f6e452467981f327e621625a1d2fd1f5d28c65188c908af331348b98c528aef05b49a092f90a6215dc2bc80d6968318fc59fc67511ad2cf633e816e8d431af4308465986d24b8c97086a1039619649944b3b8c82191441e4b378a624be426884e10ae64f640634b3388364abc9388412960338ec5808e46966339045528e4d165f2a6c8094b2d85423592594ccb308363f62593ccaf08363f52592c48b12f52c8e0b6848b094d2c862b980fc963b04fc09b45f192fa4d6c84545e38be2178a505c451141520561078814963319d4228864b092529ee53d91fc962b19d40b74b13839607760ee93cc936b147c401908b136a25f22e7c4e10b9d2c4613190f2961f143c81586430811218635b85578a22048a1c0c1550a26155a089c87b0225073e1508285036206bca0780b305b60b641c081cf0b9a2182585c1cd03892c0e33b824d11ea2c0c10147378cee4d72165c67512d5077ea0a850314a2226c218829103be1cdc0ad82cb265522ce5858794874703a40aa813707460a42041c4710b5a0484127808311664d7a586c155001624cc9e6874784620c7c3a3493387c2099c82c477991fa260c32588372022108c23b90a88be319f458641318cfa11c43bc8131089a442c0808a390be22362098c67d08e21de40028b0f089a50440988932961f19f42388779000a1134a08860126012c3688585ad0f1e23d4585c04b026d2c2615189d4960f086c23280428bc719f42d693732216120c3c785e3026d2c1633e910b0f1e0e82581c20506420a240e381ac93ab27540d84b01860237aa265d303099648ba57fd1fd15fb11442494afb903601fa57cc5af202626dc3c087dc95ef13848e04acb86422b2a223d0130b56111c0814af580fe4bf2579c2a321e12bbe68289ef1e692bb685d84cd1f7e13a47d84ae99d2e4f947474ae58b622ad409b860f052109a61348437010d2b8e30e81ac95c33fb45608d4495bf1fdc4564add9f2629047114ad9812a269a56bc20f0d152b4e0058e94959f42ec208918a95970a644cf4ac789c224da1c4c36b07124162560c33913b92afe22d92ae9577062c2d94ab786ce0e143a34ab39d26253c7524ab1841a22c2557c33d21e92ab62e18e27043633520b2c16528792aa611d806681630cec2c49303025202c44794aa78c9e458c9e3878b0ee5155e287855720052a962c58148954701ac370449f88da127a550c5b502712a7e33e8a8495131af40768501030240a42d18639915a17e623a8638830314f42fc8180950b16b40664a398a1e02141cf81010b3e1de451c4a7f85d203da53dc4510c9617da36ecf411e96444c68742518dba1ad41284a798e32275e322828913ae1cca536c2390eba0f4c1b449578bfe255a535c62d0c4a16ca534c241072929869bd90470b4e185252fc48b0b7d14e635b85030a71297619e873280cf43f403340e98b5a05549aa8137074603a41fa824e94b70ac498a4a578c4a0a422fcc4230bf129562b98a518a8240a2525c6e100d24dc2523d08b0aaf25f418b8556948b161444a4a43867243d21d5c3ab0fee108c3de839e9483193c35b883c947f13b496f48fd88e20554088911522fe48b426188fc8eab14043aa4a3d8d8a51ac28282af0189) (ReplayFast.packedGroup 6 0x4402a80611f12322c7c7848b023e3e1c20d92350b7e3e2a08fc0550022018408f8f8b1f122a9432590131f21047e20b8f8880c30154030811f0256122c552821f04b60a762df8fb884b7122c2df8fb5222634bc0a4857311ea40a43a4880922a5087e64c8ca30d82264a095cc9b1f6224dc270800b0d7a3a4426e816d0ae629bc095411f92ba018205ccfbf154a018e8d48fcc80c3015403180b900c23ecc7dd841b22be3f0a030c06115da14c400590b524723a4205ccc9b194232745078c9880c701540318fbb154a0c947e3406380aa002ca0687c926823a445528e9880c3105c7df401180aa004403086c70cea477c4d4406180aa004464580611f0e3e3c20d92351f1624dc27092af08a219d4225849107950186008805500c2035c7c540618c9648fc7c885892682002c7404011802219f49f9824d11ea2784101820506d206b497089848023004402a806300c2028c21b867d00163a3c066816d049a15cc477812a81472ccc49b852b09c24972031c67d264d004602a806300223f0c030867d01464f947da401180aa018400880b91f66106c8ff8d330f2209344f082b7130a007a05cc0550cfa028c9f288f50016081474781b105322cda051c67d1f6e2ccc298800b15d100460518fb71c5a00447d940a38bd624da031c05500c2018c59e8d350c9617dc22889132291018e02a806100c62cf40518a7b1a65028e051867d11ea2784005823919d6099c59b40a38102086c8a490d7007e114414c813f0f2a473406340638cfa018c7188fc50556435c0b78d3280c7028c008824d11ea002c1028de9035a071c06d4011a29e281c27682ab243a104405c80b7023e004403140a38cfa38d4051816f1a6d028e040821b22690186650806119324f8464e867d001603341268c4f0ae6080c039c321202901860308c9d1472244c31f81b080c319f447a800b040a313c0d88299166e18fa02acb0300aa01840438d7d00e64ebc6c2407380e6250c6c34073854643c465e89670509018602a8b0300c201cc10f82f922e60a746e88a730eb2096c6ef858b226e028c52e42f980e645cc6eb8acf1ba101ce6d78c2900e636d417c8db10a6a36b452091931ab228446db453588360e9e8af8db285f336bc85d8a770b0e14ac6b686b305f21f4c3888db70eee18c2039c2a311e636dc0058d6d14ee36c435e8db323e2469c6d64061a75e015410f8b0300aa01846da82a3074e36b403985351986435c6d945358286404a1d3c44700e50186030821f929a45cc6ee40619b6236d40308dad060208660058d6c80c30184039c9231b6d018615186791b66435c0b78cc280ab2c0c030808700e6015410c9173043e0e9c245843f0ae6446c2df87ab18810e9e10f91731956106c14e8feb14e6284447985fb1c7d0a7636385ce843f45cc8cd821f091610fc55285730c263f7a10fd1730a263f4210cc2192336087c5528c970836457c7d6421fa336323c7d1893711e613844a54219a336086455285131f3508667d18a1115b901565818061010e01cc10c821f22e60cdc14e848b087e10ec20b8a7308a628c46058c0f040a200420d893700aa14d43e8429d80161d1210fd173043e0a7455284171fe10a7610f91731fc645cc19b828705120a747f5832d8b120f7c91793850e6608f41d3421fa2e6087c20b91931fad087e8b991931fa108660438219043e105c191cc910836457c7d2421f810e3e74180800b1d09086610f8323154a0862191cf9d1f460cec50888f31c460a64265421f843e122c8c9918b1f29087e8c98f9280e701840438b0300e6087c4a691730646173c196894d195a3fb420d8a1111e622c472085fb8356007a2e7c07f20250c8e10f9173129a0c8c7f4832d954a3fd2191d173129a3f744a691730d823fa4245843f0ae640ac26e85cf1661087e0ce821f0bf60a8c2779005228e06c40d7832d0646098c17f8683091616fc56187ec8d070a8c0ce8c8f17ae4abc879879b1f3e1a0c38b86d28bf73e8452f8c94843f087c1519147035e0b5c0e685fb23523e4c0e5800b0476459c74145fb854606bc0e6914705ae23cc7d181cb001608ec8b38e8c843f3e847cc8aa523523eba039c061010e2c0c03983ef043e253419b85fb16523f943e88aa5051214ac4a28ff28bf7021c4a68301082e002c750421f833a08541519005228e06c40d7832d0646098c17f85fb1f3a32445ee841b213e4b3c8af821e8bf7283c91a841b191d08567d08fa7164a3252039c061010e2c0c039894d066e0a1c14c82a1042a17ec7f28aa51fe517ee20b8337129a39042658fec842b253419b82870ce645cc10a90ef20d5085620b875a80e7085403982a311e63e8c10cc4171f510856339808b191a3e647ca800b0bf501ce7d084171f4d018603082cb042a01cc0308b0304321a64151900503620ce410784371e051a6663392af126e114427087d71e0a2b0467d857793120f2a10cc2191dde0a8c0d8820f1dd9086633a844704320a8c80290f102de216210ccf0506721ee40f9421580c20b2c0398b0318ba018406b8ed11db2002c72882a316ee067414281b1255e3b5c16c82db0432085434190f30da613bc41840d78cea4c9a039c06101ae01ca2aac6752205035e8b9894d0cea01fc994407380c22c0c2bb82cb01ae4abc22887d7001615541519147035e06c447982d7039a)) (q (ReplayFast.packedGroup 6 0x348a00dc0b902ea0184008811b003605fc08c92af126e11441d48ff3067219d4143932d0896044431043a9a55e11442758675089629c4088800b1bd50e5610781b103e60a6419c908b1c9905fe7f08339211e07cc0fa932d05ae081411d8b131c75006e067817f0cea006c7f98ac11a95006e00d8a71001633b20bfcc21158232ea067cfe1158234fa05cc0cf0022018405c817f002201840e38b030cea4abc49b84510b222daa1bcc00b1d1505fe6598c95194a19f40bf886b188617c400584e125f23152067cb031f4d02e605c85ce8037106c040801d255e07445ab84510036112c24284a7178a104c1d480ce838f2c0c7cc40b981722c0c1bc417580c200442d88175038e0a74151867921e206c4107839720d5071e2d8829d246e114455a84850cf20e5415185ed255e071c69145ed991a4f94648457785463e9464985fb1a510a7633c89a520d505d657a801100c205d491b84510b621d4c10781b103e60a84190911d1c764abc31f41758b621c9414e8175134a2d0a0bad23708e62ad42d886e3247a0d8c3ba8174853b48dc2288395053a3252030c01108c20182009c0130eae28ca230c6751509027e6118d2b21ae3eaa030c061013e004427b82a9054643c4230894f0ef23322230c77919990aa66ee894f1bc1018604f801100c2075415482a3128643c40d8820f0ef2353a154c2a91fea0ce4560932d1a9a23f472542a9841e2a740f981b10672219447e86750c962bfc6a8409f8022027c15482a302a21de438a81b0855307546da81310dbe118204fc01100c207542bb82a9013e05447d2409f802201840ea857705520a8c0a8886d0ef208cc69388710102004c4578a3304ce027a154cfa71fde04c41548d4a8aef00440308577054617b40a885fb0ef234a22fdc285035e0b5c0e681cb001608ec7448bc525164d022f6c57700221de415190d702a2002c6748531099a138485c802b0c2a17ae2d393e28aef00442bb85cf96063eaa2bbc06105521de4695824d08c34b2c4f083ab847209d412181cb0e0a2342154cb1923f9071e5e28285035e08ec0e3429d9a5647f47d5406180c2075408cc0db054640140d88339041e32e206dccbb129e32da030c06101b632445848cb281b7036c47e8131187a32546498a3f192d036e05c80630546275464940b980c60a8c4ea81b10436306a031cb031929018691b8471072a325464984b7183501562f680cc8023004402a8061010e317c9d78d7f010e3b940318edd0836298c54089371dc237d4270825b0aee33d2031cd7f010e19d40b7864b19ea083457e914880c3004402a806100c630ac05c8dbb01b636e44b292ae81b7464c6e18a271b7d018e030801100aa018c06d851323360aa410788b1023e1ffc7e040db80c60b2c030406380c2004402a80b900c6464c3e581491f8222c410780da81734ebc030408b8e6204a44ee881480c3004402a80610115028e20884d080c3018400880550172028c1d5811909162a9414e848b08c214d62df8fb488c3083c92981f304760c8431e411987562f9c7df8fb1255e24dc08c8fbc8757326c198cc99091649a464f406380c6036a12ecfbf1f76298c7d84063841e494c0d6823b039a072c00582d700c6122c20b92691f6502e605180610022015405c91a904ba0aa67de8aa51f95097610788b1218e256c71b40a380c2004402a80a30f9605247dd93410257002c74840a38146036e7de84171f85028e107925303e606b411d8321039a002c0e582d700c61f140a440639f76036c748406180220154045806100220154031812b014609747da8937131213841e5425d8662097448781b11162431c4328fb91a72106c154893686633ed456381028553138412d412b80aa004403080630146083c0f681f3067a10dc4318fcd17de4abc08c89368147327c10781f306420cf465185ab0669018e030801100aa018c32583ab24e63f2405181b11162431c43240a3841a34d4238898311fd018e10791771162018c863864b075649cc432406180aa01840518dc1025636f2051c05500c200440518fb3193a106c7e28beb07ee24dc08c8fc284b7020410690f1007e267400d4119841e45dc9298461035a0c1415486cf047a08fc34340a38146046412d425d9a6e2ac47e6425b9f6a087e5318fc88233083c92981ad0476073433a81cb00160b5c06d8ae8814732843f08c9880c3004402a806101172c7c58d8dc11b7e083c8bb81f303e206b418282a9066209743ed40618022015403086751f86083c458917b0d763f1a030c0610cea022c0b7890e811722c40458fca80c3083c92981ad116208ec0e6800b03960b5c06d940d1d31004602a8011010e3b3c33e910500aa0044767808718be0184770811901463b7208cc0551dca021c33e8c5f1afe10dc51c8ee70262023408b8df51dc633d415587570102086c45e811914650186772867d11ea002c1028e530362431c14c8b371be9004602a80111b56018412d8dbb043e36f428982f884b74db4030c05500c236ec12d82f9a3ae36e44b283f684b701540308dbb043e25746de421f94ee002c6b7406180aa30ac0308dbd043e028c6dc421f886e28e409889d11b7e435c662406180aa0182095d1d7246a36e2030c67d11ea002c1028d6f03620a6459b89d080230154008806127323e248cd8aa51f21047e8cd8fb880c3) (q (ReplayFast.packedGroup 6 0x38fc0aa85568173006c01780b90d6e019c00841538e321adc377878b28dd054635b80678242299a017c011003605440a9819d005e122c21d845100ce0774245843b00ce11440f7833903e60814107880100a6055472241ef996a3fc48dc8fda83bb4214724833903e6083c722419d8022006c0a881530d6a00bc24586c7087610fc8c9819d0ce607746588c0f18163f5c20d8453126e13f43e841dda4d242f4323419d8916019a017d19b091610fc2c2857b08761144363806707e206745fe802f00163a720cec64f210a05fc0058dec805f14c49c392f9005e1f420bfc53125f210043e8415382a2006c0088153033a07749d7817e83bb4fcc7e78fe319520dc41078a9d126e35040d889b11c7906768cd93af0339073e20d801e838f2c9c7ea83f90d66271404f419d83da06745608339211e4cb40f981f505ae0814107861d0476072c0ee8e3e833b2c9c7ea8feb1ae60fe45ab809f1a8e13849148e4282a705440a9801a82ff3f8c4a78fe682a7054c8c98b3f1fd60ce499685ff1c7d054e327820f153a07cc19c9193279617fc72141518036018c581815102a6324404f829905421e8471284e10bfe24dc7ca4153891610fc21d858507e23e6c04f85ff122d054635a848b087e15cc3c083350e32048e9ce870a80c7006c03180b99606323c04f829905421e8471184e10a3e24dc7c9409f850a06bc16b8b0a80c74ebc00d406184f61b8200dc0610172006c0088063013e048c15181510362083c4a18dde82a307b415181b10e2a002c57c412380c60a8c10981510d7a002c6d990d71986048c08c8dac82472a048e08d5909c2055409141118b5e47ec809878101b71d242ee87dc813f2c0c6da86bd1bba083c8f881b11b9618444e840639ba6018c6ea809f019f253c6e8409f82a236ba031c11b04d216bc6d78dd112764dda030c06100220aa400880b900c2018c2458067013e10fc21d857308a2033c1f78b0f15360442067c48b013e033c2df80da82232c3c7268ac115123382033c2a1087e06c42b98287064207bc033409f813e122c088901315f6033a088c3ef02a62cba04fc2a1035e0a140e682d7050e072c190800b02fd018e03080110552018400880b90916018c2df81c709162c0c21f843b0c9615cc2288b0f1512027a030c0610172006c0088111054640148a381b1035e0c8419c82d7041e07340e5800b1fd605fe8f485af0d1e04f2088c0b90036004465681111fa624dc27091fb1fda0ce48478ae103e60a1c16b8205075221a2088ccad1806301c008811b0222351400583811d42073c72041119582213c7f681531c810186008801b0222018208cc64b1511044608c82a3023606c4142820505ae2c0c0ce8bd7288e002c7428f9f21ae34940e793cd1c45018600d80608173004400d80b9022205fc10b82a3043223a40d842198222085c15181ed036206bc1428205041e073416b81cb0e2a09249e683f3027e24346b042179bb208546f086bb234e372c4068ddc842b16149028411087d05fe05c817f042a05446d84215817205fc10a81510431085605c801b02fe04448029341064215cc2c29277066a36da109c151185105fe5818db4822330bc6e98dcf14c637140888daf0c9637444a7923f1ba904460a88dd2817302e400d80110222084c24582170876033c22c83f11fdd033e21f8573019e05fc19a832103e6083c7ee40cf819e34fc49d89dc8427004400d80b90222084c15181b1041e3f443f08fe284273f4c7f28cad126e106c270898704b6291c6a241118222122c10b8b03042a3e6208cc151191d044603082a3036206bc142826305fe40141cd8375023204440a88f9c8223298c088411982a23e4a088cad1159a1fb205cc1190036004405c82a3200a06c419c820f055250347f540b98232006c00880b90222122c21d8451087e15cca0682131fea16147f74213841e07cc3258321080a102488e8a87027504460058fe51d424be42708fe9281a2a741ca40b987de084ca06848b087e02e4088858513de3542109cd4515823fb48a8923e8233046400882a90022084c005811900360a747ce8e850a623e7ca068fa3147e133471184e1148d0a760a88118805b00b44de42138232006c008829d04260aa62458217a00a0c84151828505ae06bc0e6843f0ae62aa40e54213854605440ce8c8f1a4a3e745eb8fa3036206bc14290050426085c0e682ff05ae0cbc0e5800b04763a145e2934125f21234243857522550a7639282a3023606c40d78285040a098c17f9005212e0dd41cd819d06861f8c8b88bcc8233006ca06811882eb13842f8411996063e9c7d085991f5d044605c8fe90b323fd205ccfe51a9618dc7f7406196063e8200dc01108c20184008801b01720444154811912a2298c4a18c36823337344a78dc8822302e491b84510cf20444151811927ca4abc61841198b6243c414e8cc6822348dc2288c35255e372a05ccb031b6230a46da8a631b59006e0308175003602e415181b1041e401419c8fdf0fc23fc205cc01b00c2004405c81110cea1f840a881188753511c9e6411999222a049578e2508a21642088c061003604440a88f94822301840ba801b017205447cd8f97002201841518a3f1c42002c0aa893312d902e605c811114c6054469391ff1f4904463f08b09192102e605c81510aed02e615190d702a2) (ReplayFast.packedGroup 6 0x423c9a0875703ea0a1c16d82d90afa1cbc11e891a843319d410c8c751e962e847a48e6b01020ce48478895050e07d416d82d90ae615d414f823d10ae4afc22642198cea43d419c8c791cde0fac39d4217866e29cc143828906f60cb468790f51e95084e33a864b0016398497c934109c215cc204802b089e125c30a41ef8022071c33a81ef0016235c1098cd119ca354c6864213842638345218e0a8427084c19c828703e60a943b342139cde354c7a641ef802219d47018f2311ae3c8451f8f1e838f09344f088f50eba063611c832104ea063414440898cf20224226844f092e0fd2008c005002106761a7833482eb122c1f89308823f44147cc40cfa356027e228930880371adc53340138542435a008c01b0026027c17c801b0026004406786bd0c9618448248a891ab61c5486385131b81033e04f80130036033c6dc880d1b7d033e00d80131b7a027ca0680cf1b85034e33b89e104d223d43fe92a50471033e2c2800b268235ba04fc01b002600446dd8675150a006c0098dbb0cea30ac6de809f1b7244145318dc0813f006c0098dbd1b76004433a800b1ade14c404f8415084e104c24290410896169c0b9409f815e41c2031c76526e1004e009801b0022018c245809f066214d4008801b0026018c04f8331091646e48898d2f019e034c32481530a22487c0ef40d38e4a047a067c0110026006c03183312372122c8898d2f1f6e002c1348f87041e431c14e8e2c813f122c198809f1f6a25ec7e1409fa3723ecc04f8fb90b0a4d040f7409fa53a3e1c107800b1d1e4d043e381f280c7004c00d801100c6027c35b806719363ec420d919b0c92495c0a9409f80c61b1c00d809f1f7a3eec06993991f12083c0058e910c921c6497c915b0361027e9d780638026006c0088063013e11847df8fb11f7a106c5408e2f019e0dc45868d30819f3ef47d88677049a2784101835703ba1e446b98d30813f004400d801300c6033c12e8675013e05d40ce8fc51f863f1c7c58a810eae083c71883711a661644228868a833b087c0ce800b27ca3a5a0ceca63038d05d604f841b0cea09344f0800b04060d5c0ba8fc303ba1e446b98d3282eb087c20d8175246a3a5a0baca63142e4be41098d3702ea38d204fc6751f723ed47db8fb30eae06747c3809f03df002c747419d8cea09344f0800b04063a3c1ab821303de34ba067c25d156a125c2d8800b0e9217941484063993619d45428675193e328464c8c9d09d2018c65187572046307406788f50f1e472c4594063958a2b2408d872514d21dec64540138026144c031848b0026193c00d801123264f140ce85ff042e38c47e18f8b1f8e444c1078d3300162a9c55984e101e610fc0f98573064247cc05a419d833a3272031c0130a26004c327801b00c6235c9e58fbb00163a4417380af12ad018e8c9801380c6004c008825b0016086212dc01b00c6004c12d801109160bfc08c82a885ff444c43390f11f190aa6690861f121e06c212dc95d00c5086621983810107143c45d90b9231241c2009c01b0022018c8d4895d00260aa410c808304b63ef2041c3b90106045c119890f05fd096e107825b01060e0450a425b841e08cc19783b90a1e23dc12d90b8865f045c50a82ff8b5a19d4820844d092e0f04237861509b21db42b086c884333f247df8121010619d410c42a99f1e3e247c683b90106387c6ed8d2084b7114456b40138022328464d8ca30772020c58281170c7e08cc60e8c9f0436004a031c01b00c6096c7e2848b00223f0c8898d33001609a47c5820f218e38c414ec15512661d1c1f94269849a19dc4f0879104060d5c0ee425ba81a018c00d82178916002c0bf92ab1d3105fe98484510c9605fa0ced2ab1945018e00d80631f863ef45698675268215cc97c812ba0821134270849700561852031c01b0022018c0958fbb0cea192c3bc8aff1a6504ae031940d003600440ce82171f7e3e2447b812b0c964be48c08ad6842f006c0088675042e192c3bc800b15fe33aa10ccaff1a6d085e0e38213042e083c04f81b10d9e4be210bc7791a41084e1f591fc838f3e3c7e6820f013e07cc3959340833b19dc47a824d13c20234005820306ae06747df88f71d2214c446881c703df1e440eec2b7138603da0e3cd310472020413b82430e0623820cec24d02620eaa031d40d0036328464e8c9b19461d5c33a8063019f322c2a8809fa68215cc4498ad680c719d465188f5049a2784098820304720c84121802f8eee1cba00dc063005e006c04f819d2336071c0f680cf03ba1adc95791f10b7e377c407843514f225aa0eec64903ba14440a940cf819e30b20e3c19d03de071c20d8929074d07be4948c2883bb357454e8dc8833b466c0ce81dd03de371c3ff8dd683df054410a8dcc83bb30c410a8c36833b06740e38151273236c20e3d3991b5906765818c2882a3106c1a092af08224ee2067c7ff1865027e00d851300c600bc00d9193019e254410a85ff165a027a067c01b005e018c8c9864f019e4f146d840cf817236dc46b82e712ae138486240b98c9e4f12031c063005e006c9d7919b019e3752017c01b002200bc05c848b0a121adc21f8573282a137c281852b0826105429e81390d5a0f0a05cc01b005e004405c851302a2466c0ce8649038d06760f686b706722b040f9932d050e083c0d5800b15c6)))) (q (q (ReplayFast.packedGroup 6 0x364c9a08585281a3662067c03f002246a46c74065802200fc0028c2500ca363c0678d8b01a2364c21b8d99067203f42b992af07ca3652068c67514c644146cb40cf807e00440328d8f0cea09344f088f50eba033c6c984370bc64ca41b4864907a6050c11c40cf807e00440328d8f0016045c6b44065802200fc33a8d9500ca362c067844701a1033e01f80111b2a01946c5800b1ad219d406780d19b320ce487a816f197d033e0088d931b2a24ac65f90f50f8e4d02032c4f70262071a01fc011019e034c03280d1000a00fc080848b02cf10ec2df845918e90406080816706722e64638841b0d7a4abc0f981f507f20a2414384e106fe48c426e41679e36297c63541019e82297c63c403f800a002c00880cf01a60194068803f1e723cc478c8e6509160ce44dd81f3087610fc8478087040a11442b982d70d7a137426f889b15de111440492330272077c4ff40658cea0344542801101a60344067803f0d7a299c00580651d5e3af449783391d7603f42b989531d71019635e8a670cea4a2400280fd020215cc80a80651cde312473583e5255d034e0b38677049a1e3c06886bd0016191c0bf80870ee223d4101835703ba034c952824304ea511c25587270dfe1c1c53289c082ff034433b86bd0c8e059c12680cf02fe1e444f0820303ba0adc48a41678cee093406880cf007e1d744f085e30cb104067328a85019a139c75940d181a20044067816703de04040fe800b031907f60ba8f411e360ce497c87e109c20a1c4a58f3e83df00440b380d103de04060808f3a83df004433b816701a2033c005800503de106c0c6853114c61f448828f3e831b399c2cc8e6e82cf004433a80d1019e059c0fe8f471e3a0ce40fa81f3000a002c11d820518e6106c847828705ae4414a2381cb1e8a073440f801d031a4f3468441fd8cea07f488293e5001639b20fec675220a001433a93e514e231da0cecc6b14c63c820b3c0110cea0344126800b000a1d74190816718e6106c0c682691a1235cc7a1418d8fca15cc44983f682cf002c33a8117220a4f947364117849a1d74190800513c219d41809105022e0d5c0ee8bbb288d045e62c8a631d750346008803f01a23cca089c5991e610346008803f019e2e5c5c98f390b323cc433a800b000a3994637853127463acc0688f19067207d497c9341047e08f42e085730afa4414847828720823cdc16c829f090a13943f9841d0825034629886751e7209344f088f50eba0d5c882826903ba3cdc6828243288e09dc040876f1e6a1c1c3ab88e0819f004406780d10ce625ac8098113010e16bc06d41138ce625ac809800b01b615cc0a486731cce4054a4183211e36165412681fc81b71e0436080db09b9034621b80cf81a2004401f80cf1e763ccc080c6091e8503460688011007e033c002817518e2106c8cd92351e7d0346008803f019e3cc42458417010e4a7478c843f0ae6067419a832106b607d4144823b05ae511c0ee40cf819e03440808eb7246e1144957800518e504060808f1d066e0a2416b800518e63d0c1b888a91a110406002824d001631cc99d8e69255e0c84937901481a34fcc06893f302021f8475d4101860219cc835800b0fc2452a067d3f3019e3acc068c5b10ce641ac4d2860c819f033c78c833705120b5c79a8a7311522142067c24d13c24cec1ac87810486077201fc00500160044068810102ce00fc06789b70702144c3b6811702260634245843f0ae61af4109d02903021372067c21700220344080803f010e08640a49309019e2a942b9845104263d345878b171c19086678d851312b628bc79f42178cee4c9c01f418d98e23d047338f3d1c0e3cfc0798757054a247a0b3c00b007e086408080d10022063410f848b087e15cc0b3930908a22c3c12d908f0672485416b828703e608ec0e581cd0a26085a12dcd010c6e3c7a10fcf411a0e3cf45218f1a831b1e3c12686770ee223d40c6820284330404043801101a200fc0bf8513043105fe008824d02ce0cec14482d713c223d459581ca82cf343c7a086371e95040601f867502ce11c44c4922d089a23640804167801600fc0b386750b5a0ee489c910b092e0e842378291032a0f3c0b44167807e03440bf801102ce086610982191d723af4677946721e908669448a730eb20a24143823b05ae072c0e682170a1e18ac175887b004d085e2e186fd0cfe1b6c040801884273c8c7908e611d5e23cc9cf82a50ae640e4701417f960a09344f08a6d11e903468d4803f807e50340bf8b1500223cec2458f47087e41dc21d800b0c9611447348405081209a420a842309c23c74209917f211e034409f8155016a38220bfc03f281a2c5400882130016085c24592ab02fe39ba10bcf411cce3c6c19c93a3010e4be4270828705321e848458f3f1aa6381a109c00b0426085c7334213882e084a10bcf412746084e134808683df31e42cc8c70825719d426884cd0ae604aa01fc011007e50340f78d09002218dc7a141ef8916004421992ab0db900fe008940d03de3d0479d8d0718e2020401f8f1b0672423c00581f505ae399c11d81cb25f2073427091c3003900fe008878f001623d4733820527464d0401f80870ae62c720f7c011038e07bc7a38f1d067220040f941ef8022071c33a81ef0152084c00588d7042e08646878aeb19ca2b9c6868d0b0672) (q (ReplayFast.packedGroup 6 0x25ac0908ead067a019478480d11cbe497c52884e10b3e0a1c81181f3141233fc10283c713120582068c6bd0cea191c0908ead067a0342032c0111e2a00f478686bd0cea191c0908ead067a03ac0688e5e807b004478886091e15004601e801102fe00f400882f100ca0ca205fc5850e6501960c690ce807b02fc01f803d1b26363c01f801105a604046c886bf01a500f6008800b017e00fc169803d1cd2399400281011892297c733403d802200fc169930f05e202fc01e8f331e72433c08083211e6201944888eb280cb0bc486782d300ca3c6201ec011007e0b4c05f803d1e3a04040028f1b18d646e478f403d802200fc01e848b02260674002816682270664008403d85a6066401e8101033900f60cc82d3261e3d0406f833d02da001463888b1024a4abc102813f007a1144029861c817f00fc008800b017e363c6b48005184a298c97c8d9709d6156c6aa40bfa61e047c05f8f3902260bc435f84c901aa0a5c439819d06a61924a238f3701ee354c2fa8e04817f0b4c002817503ba3c6c33a80be83bb13240cc819d85e21afc439829705a64c3c005947b06d61c2ca1982550ac2238c2a286070cc61a920ccc2f10d7e0a5c032c2f1288e019208fd30f0016399473780051892106c2cc8e6701aa48d48a540bf9e3226340ce406586420d1c1a981f501ee08ec4e1403f802200fc9d288e505e2433c08f835303be004401f806505e2433c08f8353033207749d280eb11aa0b4c19088e50a7a14dc09c944701ee296c11888050bea1c7c05f8399103a014c38a81f283bb0b4c4728dad05a6001461482f1288e03dc52d85f51b6a2a046ac4065802200fc03281dc83fb1b148d341df8b4a0c640e340bf91aa43a4a1e8291017e23020eec011007e2394169810105e2433c08f835303320774245800b11aa511c52d80f70bea1c7c27f88c1243e50f20eec2d3000a0bc47c98c8f288e296c07b8fa10bea2a047114199802200fc17890cf023e06361a9851305e223949d286c522f61844325944705aa0774402871f0d2219aa08fc011007e0b4c17890cf274a0a6498788e512f1040617890cf261e2394362806714ce0dac39682550e161974471408b831a433a032d3a505e20a6408090ce807f00fc045811f0022066435f82f11346001414b829906420194169832283331afc17882d31f3a0a5c19093771fc5045e04c86e0807f00440ef803f03321afc00582f1052e0c849bb8d74807f045c0ef811f0a6200fc40692051bbd077e08f8175022f004408b808b0022002c0ef82d31d09077e08f808b00220bc435f8297000a077c16993c9191e021c531944706a6296c7d041dfa61e0b4c7d1408b8022022c0ef82d3022e36c20efc011022e004408f808b0cea0fbc16982f1000a4074648841b220a3e94a238fa71ae62a0418f8d271c4a4f3476a81df00163a1a0efc0cb0505066600582d31ad9022e01f811f002207f43f0819901162d5c0058675042e087c35f82f10bea0a5c43981de843f26346f5408b843e162419e88b126ae022a10fc00b1d561ae48be8ea8842f263472d41998d7e066453341fd823e00440fe821709d24f840058005126e313210cc005192d085e33a82d3131a0de20fec11f10fa00fc08f8011042e19d49a08589000a29c410c81fd275e325210cc2d3131a3b6210bc67505a626347d741ef8cea4f920ccd17d10fa01fa08bc6bf05e2045a03dc67d240e1e9c03d9046823f00440cc81ef023e066400882171b8a002c6b88531261e48146e64217823e066400882d3261e0bc435f82170916268c14b829906424aac0328f9a842f004416986bf1f2645f47e841fd849a19dc903411f8332004408f81ef8d7e0bc41698f95052e0c849bb8fd6823f0044178800b0d7e066433a82d3261e407414b887305320c8408f85f500ca3e6c74193c91da2077e1a981c7a88e03da08fc6bf05e20a5c190901d0532002c0328e831c4214c48a7811e833305fc008418d86424dda0bfc6bf05e2192c8bd82e7288e407414b8873112e03dc47183b528661c2c33386630c661a92098c6750789045e80e8297053204061908064819f18140ca406583ea06bc11d8198807f4c3c008c011007e019479380cf140646e47954065800a0404008803f00ca033c6368f17086e3cbc20d8675255e11441fc910b0d7a1384a3384dd1e5615cc1f24101802200fc6c68065019e0fbc12685e30eba002c75883211cc603465909014819f004401f80cf1b1a019479381011e2e122c792843f01a23cbc2c58eb10c963cac4f78a891a05040633b93271e4903468d48f24819f004401f8f2501ae019601f8011019e3c9c0328f251b1a05d479440cf802200fc0328f25000a3ca4636841b0cea48d40684065802200fc6c68f29019e004401f8f290cea36340328f17001600147318c6d162a3cac9a08d03042215cc449914880cb004401f8f290cee001463680651e4a298c068d1051e590196008803f1e52363403280cf9e4e1664a068f2e80cb004401f800b1cc614c447a8205000a31b46c684f70262340c8a4926f09a100fe067803f002203440328d910d7a034e8f88d9481a3033c008803f00ca36446c9800502a23092067c03f0022363c0058d6901a2144c6cb80d31b16033c6cc8339264e0a1c59d82a51aa9034e01f80111b1e002c6b4895d01a3004401f80651b22) (ReplayFast.packedGroup 6 0x16c583449b8936092c35143a38b5a0e8a333c1550002001c4304661936e156a32ec1552466013c04c85768cb301a404b8735026d18fe23889028aef08c418f906c833319cc3c08198891b17d435e85ad0aee20a40aa90e9223a226c07b81370a6e025403a807707ea04b2237c67509190fb63b689d923590efe0d18225034211bc235867d23a20efc33e836b092e163c1f6802a8c7b18c48cd8787154e4d1c160c4e1120106ee32882c103ce06ea319c53d15bd18c68e8865107ba0e9c0e081e3109518ae3d888b906690c1e33b86510d66100416c830705821c6c37346298cee474425546218cfa4fc2214c46b111a10a226cc67d119504960d18225034219f416c812503ce1c7c405861484a348dc55a85b106c648f434e825080cb167c03243c18b5a0f0426c461f88a24c7a30ec6450c864a6a2bec02300990d563618355078719cc1e143b7848e0eda171c64d278501ee3d1867d13ea4d949038221077a03dc25686e905c645842d3807a876f1e8ca1c875d044220ba07ac2270f460edc32080f5116e07fc23b87b50af90ede3d1822725364adc912864503f6269c13d80f706a2516c1db82968c270d743c993610cc118361ae813a884718d421188368c0f425414744c5898a38aa2fdc64d055a079c0df45ed82760c842f2ca2103e5178e32986bf0a96165415685750ef9177600185cf800213f22e0c65313fa0e3c2e045c3a14616ca2e0d2bd258210222cac2b32719160600184fc8afb0ab407b457b8cf247aa0fdc0f506ba1e8c95b879328b607ec1db80f68aef1b142bac2ef0a1112d63268467055a12d20b2d39102c915be029805102b6025407b456190662644294455ba88243a22abc12f00f915461ee8ad901ed1516356944a8a6b03dc1ee94568a130d4c14b450389f21b5a27fc1e90ade434a214c409080e10a430a44fd83d2434c9ef842b21b2461c40b86f689ef160436b423583d2434c38c92b10f7608d217cc0850b5a0be44668a4d094204ea273c25713551396359828705120a6416b87a1088a1aaa265c5ab14a1129e33a88ca85db194417684a68957100416c40d1821a18b406844a78a220b249fb86b70f5a009c062448d93120152243c0ef021223fc478813887cb12f435243e388b62292176c511059200c407280c484df0ae423b83e322d6111c17683e483f708840de826f03f511de326934e889b0cec8ae84ca87cb0f94a274447857e18ac0df4401844a0d2c95142d9848e080c16c81fe87130ae484988870bea0bbc1c44381870224f21d7c6512795078615c864305260a541d781551052030407187f503c241621f8c155280e44721f5c2c521390f969f4905887871e0c2eb43ab81ee05e41d4c18926e10e9e1ee81bc87431384811439ba2d6516449880f6872b1e0435d867323c616540e0438185324f7a1bfc00702aa26cc1bd80010b7a0d821bdc47503250de611583dd02f20dd60c2937085cf194c173401d839a00721b5c2470d4d0d864be87c321150d6632988a08687021459d847102e248b2198c6030d4d0cbe0d0846b0ca645ac09282db0c2a16f43d4432d8b122252194c67d07890c8e1ab80c1021603da17fc1010e9e43ec21185bc85f3070485989fd116a04ea175d16b05b50b9e173874f0812146c21242e788de11ac212887685b7091c33b830704060b6611082d386ae03da046c1a1011a068a0e1d0d921a6205c0e142a98ca64a6214fc65322810a761f78a2c850719343f342698c5e11da12ec6cd1629096e11e8f0e8487079c4fb403f835200fa11ec009002108e64f588ed0ae6293a01ec011007a362210fc6231371085e32583ac83bf0d8c2ca909683bb0d848668723232d0676242918a83330d844c7418d8b0a258a069c0d3283d05fe325941e811b11444b9403d807a0044787808d2336004478a8599002202349d78f0c82cf0d2c40c41138b4e0402046c03d00223c3c008808d0225058675683011cbd04862b985870c520cd2046d40d007a0044787808d0022044e78587e11e25023601e80111e1e0234089801102423c1c78a8f131e1a04ae19c8a448243023408980111e0e048458a8cfe82433c5419c80a1a1ea3c42046c011007a3c3c789808d1e164f84090408d824219dc01e811300223c547878f13011a3c44050918709c2000c0b340a18eae004458a8cff007a3c3c3258c69010228fc70085f7025602840808411092e2372092c625092e2982090c011024a0482089c03d0022044c7878f091e163c547898f1109d205840b3d2f91cbd05863ab868105321b5a089c0110242049433a8112824b3c542cc8f0c824300f40088f0e823f1afc4e94113878a3c22080c46b08de01ce2de802b0271019624b9046807b019433a93270079019601e895d007a004403286bd234e3c3424586bd1e0e3c4478a911319fe18440398a09127901ce2868aa680cb004401e86bd1e1a3c24788848b0c96444c67f80ed0302272a01ec065086e004401e8f0c80cb004478580111e2a040403286bd0cea004432380cd0ae604847888ead24ca0cec4a940658d7a040433a864700ca03342b9801102423c2475680eb11da01cc72f406580220194783410180223c343048f1081a717d43ec40d18a0a051a032c01100ca19cc91f8f0b1e22463406d85730b564004786406580221af478a8f0b1e2200f478686750c8e))) (q (ReplayFast.packedGroup 6 0x1c863599103272a1c6e4a78f74803b00748a447159ed215d6a1f92ae895f000c73b42ad8c9a0a3c2a582ad07ba152c15686bf0b2a12bc147c6bf0ae907860aa82b903c206fc06081c106360f741a9854d051d134697c84e109d213ac7bb8e1509a2345c3d0829905923c3486b8f7489a313ac70a84e91eee138429887a105320af47af84d106020a1c2b9919101bd1c0e38182ab1e1a1ba632686e88e07143498d8f688dd34ca49ea86e91c2a01b47af83390cee1c9449e8299038243d41028d1714e6037c2d289528dd34ca49ea87570a1a3da44838f5f08ce0a64281450da81a3de437486c50a1a194c00b846701da3ddc14c84e125991436786864b281a1ba42868f770d8a20f470a82ab0e051436327850d02a51c0ea068f791eee1d5c37486c50c9647b407646e9a81a3de47af86bd0dd23c344a788d11ea51ba635e8f5f281a3de432988a11c2a1ba47bb8647120e4f52374d40d0a1a46ac2f093c68bdf000405f43bb8e321c341dd9346819f04ec0678134865b3dcc22c8f7a85e30044170c2e105e21afc80e8935052d02fe2f780bf1b3e0cb46d086e9233636a22f7c0bf0bde367a05fc68b0d8e0cb438d80be8d1700fc381832d865a1a2a382c155211603042b485210c4618bc2cd879901ba0a42196c7051b52050c6d18b3f007e192c12e80d5198236746d28a431b361c54802803d024a0cb46bd47158e0a36a432580d51b3a0c8419d92911af60814092918300791c1633c86bb22f61a2e3458d9e817f367401f80bf1b3e00fc38293af1b411c1601f81431b460fbc8d287050e291c6e6d283ef234a00fc6d0871b0e461c8401e47239b4a0fbc8d2803f23264f146d4894f1b351c6e0a18da319821dac38d4721828618f46d147058d6611ec15d870488f71acc995847b271a449c3b947039b42050c6d1864b0e06355c27681431b46431438d47038e06032c00681431b461c1e05791868e0735ac00181431b4636843838d9d0c963694381803d0546435c1d68cc11af617e41348073030e25549b847038e061c6e91f8da88e07050c6d18da10ed61c0c6604715875a35ea383c6bf0ad61c1601e88d11b4a45f46cd47038ca648fc94c8da906ca366a374c1431b464f3c6d240bf8d72050c6d18719275e3684374805f05e60c843858777017e36a43a1898c8dd31ba40a18da325f235aa374c1431b46138427587a1057a355a345d3af0bdf00fc0a187e11b45148e3248845057a415429145d18c76143c45d85ee8b4b15cc2d545338d52222a292c1430b4a004202dc21b00b5135e00b8010870714cc0a180438d6e257c2aa84d6807f010c665803f1bb9010e3748da70dde120410281db11f636d40f8823b0a4900fe3748da70902081401f845f0d161a2435480450086444c21e85d107064c1c24288250ffa20ec6da88850ec500fe01f8dd289e31694278403f8dde00fc6f086791b4e0044329906a807f00fc6da867d045e369a01fc6ef007e00f4329870301aa3702381c03f007a0d94377403f807e369a377cdcb0dde37646d389af000a30d40088a171ac614fc12194130c9a12046e0838d0602361491f82db1bc227246da46fd861a1bde12a942c8ddf1ba46e58da70c9a001461a86bd0836299c6e9915f1bb91ba60088da68b570fac1f841fb8ca6187495b934f107a07ec1674143828600340a18c2724be13842d58d9b12ba24dc6cf45ab8a6636a40758d9d24be0ce42d58d9f0a1a143c6d391d31aad16ae92f84e11272050e2d58d9f1b4a1af43748cc1028647c46d041439b4a050c6cd82110a6636a445884611af51ba6374803d11961bbc33a8da08ddf16ac6d2893f1b3d1ba66d281431b36083c2d58d9f0d7a14cc6d488b11af61ba46ab90c723e2369c2aa8da08dd336942998da9074636844a785471b39050e0a189fb0079050e2d58d9f1b4a06a435e85331b5224fc6d0867d209644146d387570286171466045ab92ba144c6d38d9b0b5600f435e8653107a355c2998da9120e367407584fc8b57366c2898da70d7a369446f86111aad169617082f1274a24d486745338a66186400845338d821bbc37491a91b3e14cc2d28da08a6716ac299874881b719cc06d93288dd31b0437486111b3d1ba637484371b4105ee356817a8ddf1bbc36391a5247d1bbe9f98da10dd31b042d2d1f11b490fa619b93ac868b0c5c18d81be803b00d4228943f0e9e42cc20a801c86130a6486b424d868a0ad41f4422f847a23d412683090405045611e88f5049a0c243ae403781fe167c11780370c6a23fc0b984bf006603ac02a8114806f03fc01b855f0f79099607f87bd04ca1c8417285a48dcf03dc971836a8d271a4c338455f8d8a08bc2af946b0065120e89c85ad22161244148815909051b7e47687e901fd0f9ea1c83e725211b767c0821b1a391b6e7b1821b1a251b4e51b8f608d9328240d846b59eba460c7b745338d8214cc4ff84dc8a671b0426e919f140a14ca358c6c10eaa136a32ac23d1e0d05ee32a817b0a6e1ec2355d153237a41ba34ec1a31416068234cd23f0ca2036a347c33b1ef11a1e28886490e7a054a0a1c1431b3d15761e5855d0a1604e4341c7bd113519fe3bf80508beb44147c245c588ca086c34542658a6e099202ac6bf01aa0cfc1a288b70cee17d402a84910d61108e32590d9230e10ac3f585db0b8a108c23f405b88ca) (q (ReplayFast.packedGroup 6 0xc54270845d0cd2234c349870e81f33e047b284c90cfa17747b780031cfa0c04765840105b24fe41218d1d01e350c481140b180fe4f0a036d431099d00b621b867d14363b2c7c2802d0cfa03fc2b9806d147639f480a87fb017d01b600180011cfa405405f402d86420cec4768f64805734747c082050dba084478981a31eb1007660b820f10b9004e078802b1ed2004c7b9801d1ebe074c1048e15005a03e47a9402d803a3d7c01587231ed100ae00982eb1ee500760098f7300da0a0400e401381623d7c0098f0d02b23ddc151802b01be00b40dd89c71ea500b6374802b805a06ec7a980131e1a02c47af802b1ed2469c38d41bb805623447b4402d81623d7c0098f0d02b23ddc151802b1ed2192c322802d1cee079c68b8003000e06ec7a98f750f2248fc7bc8a3f1c2a4c5c9e641e781623d7c0ac8f7700263c3415181e721e23d4a0f3c0131e1a02c47af81591eee19140bb415980563da40098f0d02b202e47a940b1816203c60098f0c816300ac7b481a901e100ae2118628803b004c78684f504c5004e0158d17003a004c7b9401d803a01b61758f68803b00740f38f76805700ac1568f68805702c47bb8f750a1a3dcc32685dd0bf201b4121871707d63d7c3be81ed09c2459401581390576032c01683610c8e037c9e4939485771e2401a8e7705ee150c388864503764b0a0f6cf750a1a3dcc0588f7700da1c5c326923f25323de498184cf0b4a037a036c0b100da02c47ba850d1eee3dcc70a81ed1ea63d7c4839395037507b605881ed044e03d42508720855b00747bb81e71ee606a427b41e78d6e0bb470a81e70c620ab48698c810f0e1c641dd870b0a56150416b91751ced0ab689e81e7002e3d7c7bc8205044e2a547a941e78d6e193438190491ea500760d484af09d63dca009c1a903ce004c70a8f750be63ddc15d8f5f0c9a0ab47a9801d247e3de2156c2bb1ebe090c32684c922d60b6c19284d10d1e037a00ec64d1391004e009801c82b302c468b820d03e6056470a82ad1ebe0c841d281b0855b2a747ba4159864202c418e8803210a0ab47af84bb084e3de419b85cb01be11fc0ac813a816302c47af82eb23263de47ba8f73220a18f49ea894f1e1902c635c864f002e3c3405886468e4725040e945758e063c3468b857503a613d435c826a8e071c8c7af8703002e3dda391c64d05d63da42ba81e923f20ce48098f788e07193468b87411c2a0bac7b4857509f24f7c7ba82990e06401c7bc834901bd0bae2868f7483770bac78681bb03cf13dc7b441bb8c9a0a040f684c90bba45ec2fc923f005a3de473b872305320a9483790b31c2a0814115822d03ce001c0dd80f7014a0fc40aa8787030a170c30090870d4d1c8e49e8f7885d71b1c0e98f6905d645ea38dc71b1ef11c867a993d525e91c5e15d8f69095f1b1c25746e98d7e1ba47af4715800e02fa374c6b31eee037c374833b0d763de2374c4c90d763de49d988948d9f1d5c54c44d19ef24ecc4a942eb8d661aec7bb89431ef100b601684d11ed100b617586cf0a62191478686b30d763ddc7bc802d1a2e2b040bb8f52805b3c347bb8f7905023dd44a78f53099a248c27080df20e217c4016897c85d71b3c12186bb1ef2132432189c926823d4c17593b28d9f38543598d531eed13d627a84231ee513d60e987151ebd098e37481d384c6074c27a87231ea513d67bb82011ebd074e0e982631eea083c10d8f5301a6345a131c4f504c63d7a27ad1831eed098e7bb830b1cee21f47b986c504c645547a942639eee21f47b98f7504c6385438184f51ef1098e7bb82631ee90c2e42481b084c7034c68b90d720461b3c2e241d39eee38548638f771c2a13e449b84ef055606bc36a82630616074c3ea88350e2d1ba63748f5f0c523dcc38ac96b272a1c6c9ea46e99902106c3748e15057a495c3d046e98d661ba45ab8f7301f303e47ba46e99ea64f544ef84c712d64ecc9ab8f728c53320427b87e11eee4e6449b87271ea515d664083ef0ae913de78684f70c522d5c70a4629895e3de49cc9017002e3d4c1028a951ebd13de786913d1eee13ac2578f7289d73c349fd8f0d1ef21ba47ba44af8fc23dda211c4d1095d0aee18e806d878a4f549ca806d1ee90ab61908339108a3d7a07cc9cd153a3d7a036cf770e4a14347b980f90ca601b470a84ed055a4ecc26742ad8a1a3dcc07c865300da385414082ad003a345a0ddc8b101bd03e644f8f0c81e31afc8bd8f0d0d7e02c650c93d4803b3d7c058801d1eed02c67af86b91eea2d5c7b4917b27aa43d4190909322fa0aec786401d9eea1f847b483c51aa639dc02f80f927a9004e0588f77054a13b400e80bf200e004c06f40b196ae3da405480350992108c01a8c810e2a19247ba91931ef2290c9e28f52803b13b497c80071ced004e7ba80131eee0a9451f84ed09ee3de2009cf7500263c3402b803501e2320400e80b127ea3de2078c6490c5208d2058c0b10c52037a00ec0bf1ea63c340788e150592405c3908205003a345a078cf0d01e207cc19c913d1ef103c6786872f1ed213ac266852b040a06ec3289141038206f406f8299058e078ca078285016e03dc73b82d701e20614077472f86ca464c7bc47218e423c3495386510592405c7a98205227e29cc190899f01bd1c869cc87211ea51c9e27087a1053206c4391c20f1ee9) (ReplayFast.packedGroup 6 0x26cc0c582e9026e0d4c30080f7012a4674136807c85d70af415a82af02aa0bac29087a50c6a03dc1b8c47905ed0a2e21980e112fa0af415a81e102aa0dc429083a505160f0602983bb85ee08c2145c97d02aa0ffc23a8139030e4dc409b828b07aa03ba1d2c2bb00190e568628f5a86e310cc4be81550c6a145432f436b8c6a11e21a2c27b04fe19c2192c62d0c4a0c262d982908603055406e813685f70654000912485ef0554027827724650bae0aa86c30d720ba41468353211603042b485210c4618bc2e985db0f32461402742e982aa44749b886050b6618b42e985d512fa013c06e8021224903860aa80e106ba18349b886050b66174c2ea897d211648cc18b82b50446184c07b86450a92481a16dca3b00190aee0f0823c855b12341d14263a11625f418b86670be241941c28a4a849f19342d5424d9eaa4b9c01642098fc200b20dcc0210dc1057e0af83d9079e0f74162857d037104162f88155211625f41e783851186041406741ed82aa153417d8313061e03020eac20d218240720cec20d113903e61e0824e80db09344f5867d093e1ef451e80f704460f9a02dcf5b04d63c52016c05b1e2619340368f65005a3d6402d8f13139244fc7c28321072901b60368f7d01f206740ea8f84833b1b0c33980930c8d03e602d8f130c9a067407c8f652742024c81040f980b63c4c326802d1eb20ce402d913f1e2501b604990131f0a01b4765802b1ede016c789802d1eb222c410290d3190e106c9948f8122be4e82049c05b0c9a3c4a036c02b1ede024c0368001017e00ac7b786091f01024e230801280573e0407c80d7002607b468e802b000e18dc05f402b8412024c64381ed01f200b47ac80d700563b2c02d8f131cfa174470d85c10bd9082607c80d700263e040f68d1d08be45e20f6c0f90056046476540f981f23e147be8f8100b63c4c329802d1eb207b468e876b14864e848108f6483db03e47c28f7d00b63c4c43f801303ab16149a085990e2a39f20acc34520a1024e02d85dd1e2500ae02d8f130ca6024c009887f005605640ced23f1f09056601688b11eb1024e0168f591f02016c789865301263df42c391411eca410c7c2833d11621f34398409380b63c4c329802d1eb23e040ce8f851456347445581591c360cf408d8aa5263e02fc2288093000e321c2f28e7c833b016c4f68f1282b3035c009805b1e26187c31d40f980b640f4789405b82b23d9402d802d1eb23e0410780f9033a00b47ac820f03aa2a547c241e78d9a02fa07cc1e71efa3dbc07c8b571c3503e67c081e71efa3dbc07c8ecb005a3d64107857f03e606c45658d1c81f3056407c8f6483cf05647b2805b0cea00b47ac8f81041e2a140ceca731d9505660ac8f8080b73e0402d8f6502b31afc016917d1eb1016e02d8ecb01f300b49f38f5880b7004c7c0805b1f0a044435d91a71efa3dbc22c8175255e067405f405b805a3d647c0820f03e600b47ac820f06420ce47b286bf21820a52016c05b1efa19dc994864300b63df433b802d002601fc8bd881b1edd016e016801300b602fc2458599082e10fc7c28ecb0ae61bca03dc599017d016e03d8d1d005a004c02d8f6f08b6079a02dc05b000e39f202dd37507160e1c33b805b1d9600b4009807b016229dc7be940d26520da432988be80b700b4009895d1efa001c73e853126ea0d8c02d407b81623d9407c81591efa01ec9ba832103da3b2c14382991412143c84541ed81f23c4c0588f6502b23df403d838b040a046c0d882991412143c8018ff9217101ee016801300f63dba0f3d2af033b0004643415981f23c4c0588f65005a004c1c582051f0205647b781b10d92284c14c8ecb15ee422a0acd375005a004c0ac8ecb06c6001c7c287af1cf90566058937507160e1c33b802d0026046ca06836907a20ed40ce836a81f3089c1c540b181623b2c35f89de816305fc7b7802d0026131c7c2858b005a004c0a480bf00f70004036cc87255e11647c0405ba40a3e12016c02d1e2603e403d8f7d00da39f402d80b11f0903e603d8f7d005a3c4c07c8c8702b23dbc0d084710056114468e81bba29203d20accc8700f63e0420d81bb1ae6347203dc02d09b23c4a02dcbc3005b01ec7b2805b0cfa00b47be84c71f0a047c7659303078a50c2016c07b005a3d9207ac981017d01ee14081a900b6386c0ac8f7d054210dc7c28a9f11e63b2a02dc1a900f63df40ac80d300b501ee237805b9a3a01ec7be80f5190e000c02d40f581ae3dbc1b88f8080b701ec7be8e7d00b62a7c765405b9a3a01ec7be802d0cfa3d9421b8f8501ae3dbc19d80cd1f0215cc1b8901500b501ee0d4815908163e1403d8e7d01631bb49e48eca80f702c468e83090d0101b62b1840b1f0a386c07a8d1d00f63b2c2c484c90d3a01b203dc00700f5074e07a82b908ed06ee7be867d27f209740ac84c71f0a047c0698ecb28624c0a0acc0f9190e3e04264867d1e26260405f81591ede47fc5ab8d1d1c3626243c8800d014a26f40dd88d326f61b9c27082e9020e17c406188a9129106ee4c0800d1ede321ca488989130219f43ca917f0b2217641eb8adb1505056633e815902de34720acca7b017d03e607c8707000639f207cc4c91eca03e478989810cfa3e047b78b571c36000c73e83011d9617ac2bf8d1d02ce26240aa87050be20a441668319061e))))) (q (q (q (ReplayFast.packedGroup 6 0x166c014867d004e02740aa87710136000c2c888fd07ea520408e810904ea03bc18784ab0599026e014809b2872089c008800d26e219f43b8809b2872088c0148227007a0814860832281d3205c3ce803281374dc41ab83210cfa1dc42d38029013a05540fb86e1246609c4228847107ea23ac07b811d000a04341918299063215c41438f5c8053090433e802702aa00040038591005212a404d937101d201ac0fb804c81d31fe4a1c409b80ea499c3ae4029805204da013c09d02aa009c21b85ad074603a488e813700020ecc55b802980ee411a013c09d02aa009c28585050a2200a400080070cb201340af911d070e026c1f886990179026e0aa80270a1614140148659009e026c0c58139097a01d403b938082bf0554013850b0a0a00a432c809b0312013400480070002144426a84d324ce4dd404e81ed02aa02f41ee82bf018229d438640bd92661d1a04dc155004e142c28280290cb2013c0268007000202749b891d5026e128c03e81f707622ada014c0270a0a142c0aa8029017a013c04d8aa081c307dc35340bd82be038401480030b6e009c285850f102e058c05e801508f212cc1f240e5879e491a05ec5110a0a02740aa9371026e0e1c2d1817301ca088c19180bd0391058e04e816326e20e1c1d881f706cd058e92a89f082bf009c282850b011e2a820abc3190cdd038601480270a1605540709233011e15f42a740e18052057c00185b7004e1444282850b013a0554113824f0192168c09c809b009e1da40b984bd02ae4dc44f880e1039203020abc3b5141900a601485b7004e1414285850f013a0554006821f0272023c0b180130456089c116824f0ae606149b8836707620ed40ab418581ba061450e80c082c7009c282850b0a1e0554014821f0272023c00685b70a22027408280c104ce419418c900b07321ab402780ab0ce1041604e810701ba4dc41c380e501cf088c16940e5870e491c1b340298016001400885b7004e1444282850b0a1e02740aa821f0272023c1138028811f1b8425f92328063004427d809d02aa00a611680c907a2153412a855920b1009e04e808f04c604144be803101ca1adca35802721160c5c0149318811f023c8458155044e409c80b82c50c3a48cc0fd816312b1023e845897d062e055404786e1246609fc25f81370b46165c09c887b08f1023e845897d062e027407381dd0012098c003808f20ce06dc014866e83bb422c4be831702aa077400881b307ba15340f0c54903950776073925f0019055e3f88ffb09721a92073d1fb013a422c1c683f10b2e168c4be81550002000c010810d009e04e485084bd019215240709371076a1a92070c8a30d4903261b380ce813b0aec04e8013055a0554064835d0c1a03849b8860526ca1d74111822900ea27c41de84a501ed032615d80c903ba0f3c1ec82b502ae0d1c92680dd0c0d032604e82bb0026039c13d82bb03c20554064937102ae04dc19083530b4e0a3401e826d05261c140168299055e03dc17b845105160bac7b692e71ef50bae10789531eb50a4e0aa82bd21160a4c28b83f5009d0a360aa81370b36039c0008007051a030482c82750626407a146d37106a6055409b8157055e03dc17b919d012a12a43a6807c84eb422c28c80c08193055413a908b018215a406487050a4201a4239804e8193055435c8845052604cc064804c84eb0abc15a82bd051a25f413a86e1246601a423985210c4a159c2b280a705d603dc9e68509004621ba175c2750dc20a344be82bd246611cc29085650ace0d1213ac28d12fa0af415a81e10462032417b827504f2166c30283010a410a360f082b5055e055406e89e904fe08c406483d304ea09e493380cf0002023c338427f81ba055437081b900d20fcc82883d3234109ee0aa8573223a04dc1a3835303ba0a34370923305d611cc034826d05260abc15e80f7013209ec13f83a512fa037452b9050874b14842b385650ce10a4e84580c1052615a440843018f3a159c33842eb851a1b8491984bf0ae644741a381dd06a6055409b84790c4618b42ed897d06020bea146c09d0576004c2b980c9828a44741a3820503ba0c840aa8137232e0aec13680c905320af4016828b83e63d547ad8f57152e3d42064c0c1052617ac064426d8d720a3438241dd813a0aec0f08155002611c41e0409d8d7e0272071c23100990276071809d0182055441487a505260c4c07b40e38d7e027414982f708a20f8484580c10ad2055440880e3009a416413682790fe210ec2b98485026e000400a86a4813b10cc0aa82af056a077414587a501ee027417b428b8d860a34174409d87a6077404e80bd08660554145862d0c6a1894084856d05d606548ce881304f211e420380770c821a8a175c6250c5a432ca49428b813a02f40aa91b5026e0a2c000818322490a2e157809d017a10cc8da8155026e0a2c06e8155026e4474892829121ce4952145c9e920e1077604e80bd056a0abc0aa86c5287a1e942b980f720660bda04ec2b5055e05540ee86c50f4a03dc17b897d0a16143c27082bb053210cc0f08479013a013410281b11e16470478841dd92fa0ad4157843303c2055407083a50516000400181dd05d20a341a9865d01ee0bac04c83fd009a09d401943a581c20ad40f085db077648ca145c97d08660a2c17582b5055e055428a837b0272) (q (ReplayFast.packedGroup 6 0x5403080950046009401385b30272265415f817907520f7201dc01500c2025401180250002009c2ea9063007616cc1f592bb075501860118025002a00040aa804f0baa024423c4023802a000401381550c5e18d41bd8097009e001c259912500461484060905b27ed009600a815500c2169c012846d03250096030859b004a04e4162899480c30054014809d02aa04dc127803180ee2ad2012c0150b3604e497d8015132a16c401382bf0952110c011809500d601a407b88f926e1008e0aa804d002a0afc1ee81890a9201f200ac029004e02740aa8031002a008c026804f045a0fc42ea806108f200942d390dd07ea09d408681b301d225f2030c5d50c4e11b42d9402582aa008c0278029013a0054026822d07e21754115803108f2169c1fa811d004a04240c280c126e21154077402582aa008c0268029013a0054116800d01920f442a6905903660782011c0250046005404e8029049e175425f803108f100960118817202e12fc00a80310052009c04e81550e0a0b14012800b000a03241e980a4804b008c014809d002a205c80b8031004e1c1416283f1088612a4012800311d62152012c023102e434c0064023802a00a4013809d24660bdc11683f1004602943178627131216ca011c029013a0054919822d07e200c401381550006001486e8021019207b44be80a70a42159c22e870f076a018a00ac15500c20054027802300490056030800302aa005431185d50521005603a822b00c2055486e8031004e09d415f83dd02f2152488e937115aa1da400a83e508f1009603a80610006055486e8031004e0084012897d0182029c2908567036e19ba03ac061000605543709233011e06e40f28023013225f40de8179014e2b5483140618062055403080750c5a18d48bf809b052216c423c409b82aa01d431a917f0c5a042404d948125660de437093bd037a418c3ba85b10e9101d6030815500ea026c1bc9233011e04e42ed85d512fa09fc09b409b820e0afc06040758062009c0aa91250522174c29082c927ee030418d905880c300c40aa85a9026e183c55a821e8063055432983eb006201d413480910c4a16a488e813706b6061c0ac80c1057e0f7407b8061074d02460aa80910b7a04e44be810906c1024623a804f09861d3a03ac65307d624c429a835b223a16742d48425080e28d420240318ca60fac014809d07e200c447e85a705cd00c60e1809d0ca60fac014802707e2170c313857302aa45fc228803106c2002c0374031813a194c1f58029004e0ba41b383d3279a05541f885c30c4e45fc22885730a3e01bc005803080df10f40094029804e0554014806f00ea024428d80ab26e204dc1b183570b66189c07380ab02aa04dc2b98029047a004c8198155015604dc014806f0122146c013937106c616cc30186010c4e01d4029917f0006026a055c06f0122147c03a809d02aa0384001800b01ba061c06085bd02fa11d4113822320ce419402780ab0632239a070c07500de00a401381550e960ba41ab88a70c4e0384073d0270ca623ec1cd93bc81c301d4014802700de1d2c17488a70c1e182c1a587650122147c04e823d03da026c07082cd04fe0302070c075004e00a4174834b02aa0f841f990990645026e03a802700521d2c17481f901c10246037809d12fa422c18b809101ba27a413f89b521f208a42f8409192fa422c18b937106960d5c4b8407580de00a401381550002001c03a809b026e0244535851b2249026e014802700de01d4174834b000e26d40aa837b013a062c03485bd204e17c2048c091004e01d401482e902aa04dc2d986010c060e2c0fc86a6812300a4013807505d207dc5514075a47a0d8c03a937080df00a40138155013602444be80c101ce1d2c91e86e306c6091488e937105861674037852106d6013a073c091018225f4014809d02aa039c08581c906960d5c08b862d0bb6174c28e923305ee04dc80580f70632058a08bc029022e48cc0478478822f00a4048897d021607241ab834b0182009c0aa822301ee0b0c290863514d611e409b810f80d2013a085c0e7012225f404d8029004e05544b0821f0611039e04880c112fa026c014802702aa00040b382e906ae029c1928521058603dc1118116814f188c2e98290812300a40138091000206e4085899702ce039c1744091813600a4013815501221d2c10f82910b6629ac4b09124812304cc11482230052009c9058091021e05ca048d20b02be026c05381330446024453a8029004e055489281c903f207dc0b181370ba616cc300833082c7026c0aa91250316058a0e4c027223a4dc42e98aba82e729ac07b83572239058e034804f020a41fc09c84bd0ce104ce04d802902aa48cc047813282bf026c0148155044e48cc04781b9026711e4082c62d0bb64492053c155047a0024a0d822703720fca04dc0a70136000c014802702aa25f40608105044608a407b82c3000e25844408520820b25f40149233011e176c23c40a78136041c053834b12e1029e06e937081370d5c1ba4029804e055433e80290136447409b8795208e4dcc1d9834b08e211cc307813928ba0654a40827505321e441f98185040a06c401e409b8052090433e85a70136029c09992910406266c97a822913e20ef407b8011020a000c4be80c10b221e74833831907ea21bc222409b8b4e) (ReplayFast.packedGroup 6 0x3d9a071cf830436431c2bf8e1c81c31cdc7b340dd836207cc14c82a10642424c7b340cf88be084434440c1847a397a05ece7f1cf6290c67340b5847a39ea058cf0b1eda02fc24580b11ea2083c955843f03e61f1c7b840b1817e122c21992ab087e04847b840aba532476c7b640819e163d74040802f014d02067ae80130102105c05f408180263c2c04080a79ea202960478f6c81033c2c2c3838b040a4d04040409d800639d204dc33b0b120ebc44a802c81330cec2c4895280c71654031409187ea23fa047c20f22e63d74458834d1ee101e606a864d1e163db4017889f1ea100be4c08f6d0cea4414016840b1ee21d5c06a86bf067e0c8403c87d905ca1c7c017870a80f302fc06a864d1e163db468a821b00f202061858e7480f3102c7b886ed1d8619d49e486df1ed501de0d681b10d12073415186a906fa00b203ac071215643d2037c3ad0025018e14784b480930bcc0ea4041801600244cc80cf032a188c0b4403b808a0104102808121a6320a01cc1ef005900ae882802c805300ac32986bd01da50dc01482ef118a0a3c8678e1d1be20ed41a887111c1e06046698aaf1c3100ae35e8513005645ec329831506320c3c335868d0e1500ae1678391070a00ac7088e190d7a194c8d38a67209238740098e0f0eae0ce45218cd30bf204643198df11526104489b40298fee1af432982b301da03dc28381e3037a09e4256944b0272226c30185a10b4611a43524027a5e219aa00cc513003229442b9800702921a2a00cc653003248fc7b340199e9e0d647088e730ca6006427086bd01d90066289802b0ca600646898f630eae1b442fc8adf0e261af44ed401997522eb40148c7d079a1794a078027040a0ccc1b98299054e052c0f890b3039a432400c841f083a097c01c87f3091210ea018c23d1c2100a606585ce804f03cc05a40258bba320c32980251a3245047aa802703820a644798f7f0cf6069a013c65322823d5410280270026068422881ba804f194c8a08f551ef6117c98f923b1efd00960128205044e29cc7aa40258ca6070414c89c71eaa4f6c4798f7e8043102c7bf817f1ed6008441080b080473dac00987250d7e034c33b89d31a324ecc9da40218982034c12d8f7b1a321d5c2e24015813a00a401186e1011e00ec0108015018201240dc9371123a029401283d10061009600a8023018206e437081550092023c04e802900764dc448e80a5000e2ada00ac0210076008c04792330dc200a404e80750baa04e430293710b8e24641e98015037200c40524015813a00ec0118021246601d404785d5027200a43029371002a171c1c282cd12fa169c28f8478804300ec0119233002a009c04e862d0c4a265403a8a6b08e201bc010937100c625f428b8267004a51749e6406380424dc4011806313290086037803b004626543708015005202742e3838512320b341e98517279a00844be406f932a01bc03ac03b0052027488e838507e101be4ca8027013a008c01d92330dc200a42548a6b0886292c03588f9123100ee011923308a2005411e803b0b6245e4009403b82aa04dc024911d069e008c01d806f002a008c9198049013a147c1ff83fd059a0c540ab40498046023c91986e1211603044ca85db037204e40c58187014a0f84828403b82aa04dc011803b009201be4be8063862e09fa024d11d06b60d3c0aa81370046023c9198015013a176c02482cd0a2e04e423c860f1569012601192330bb6009c1f082c3279a1484312945c8077055409b802300d21b82011c01500520394011403180024342012c3d1079e0054013809d059a09d2011c029013a05540118025019e0e1c1b38ae5006201242288023002a08f404e8155004a033c1c3802906ce185c009843d0ae604dc148860f01c609e40304031804600540aa8025019e0e1c01483ba804b008c00180250062230c0314031802a00a40188015047a01bc01280290046185c04e8155059a03dca4082f704f2061c1fa800302aa00ec09c896101ba25f201dc62f096601840148027013a00ea037c02500c70374060403b8b660fc2012d371070e00a400a802500630f841184025802a08f404e9371070e00a41b38155026e16c4009857301ee09dc3f84023800e008c1c68001002a00a404e8155004a4dc455b89b300620dec4da85bd0be100c60aa8025026e00a4000809d26e22adc2ce8027004600c40008635012e4494027852109660b0c03c807c8063055401281370052000404e9371156e16742d8803b004500960008155004a041408740258316009c0118155004a00c417d813906f6025c290804f058612cc25e807900c319cc3514031804a00c400080230c6a00ee00a8029013a055405e831f136a0dc2012c18b004e005404e8023071a00a40aa83f10b6601a40278443063e09e424d4023800200540148155000e41641f083d9046100560148027013a055400a80010046447409b818903062adc1bf802504560f7485382bf0182265482d90df0a4201a42ed804e804b008c88e8155002a04dc0c48029000202740c18ab7069e0dfc0139233233a405c08280f7057e09d2011c025002a15cc011923308a200240374023804618149b883210b5218940128015000200a40138155040a00240038013224a13840f983951ea9008e00a800102aa008c31685d3000e4492011c03b2466))) (q (ReplayFast.packedGroup 6 0x2648a18f60813300ac08a8f7b0cfa02643768ec68133086c7fe90d708ca0aac7b588d7005900ae08a802a804f0764013402b823e00ac194802e805700ac7ae80b9005a00ac7b1809901fa260432585f7247e114423880830db60b7204cc2e30056026408f8f5c8133068c11280990bf60eda04cc5dd0346081433e819708a2194c94d802b1a2606ec63e402b813219f407c84510342026c9f2802a813303e4087809b0bba03e4087809b020a001c05f81a304420894102867d0ca64a6c1df802d024a287c04c869d229230ec22382ff092e052a04ccd1b20d60264041411f8cfa046e3f0802a821f03e4104867d25d504164c0800c813719f401580f90cfa3db432692ed034e020c112809b1d8628fc08f82431c2503e607c80fd930200f207cc67d02ee00aa074c0151875039612e8d1881c719f446b40e1889a020a067cd731a2502de68c80151c2d027e3448f7a811b4c2405f4083811a012606e80830092004c08785ee810703740248013191203947b88513005a020c766809f1eb602dc78a894d1ece27347c140b781ba01240098c8901ca3dc4329809f1eb6020c0708e7f0a2600b44ad86bd1c3a03b407984e10bca02dc545832105320a547b3409f8092004c64480e5013e3dc2041c0e101ba01240098c8901ca3dc406780150105033e08d80e11cfe03740248013191203947b88bcb178e38740798f830d7a027c32581191eb6347c88980cf21ea4924076841104c2138451482fd016d0386024801301ba32240728f71021e1c5206ec08d0092004c7bf80dd01d202fa046cf710092038a02dd3b50025012602d80fd1a3e02342288f83020a32240708f1523fa02fc024851301d23dfa024c0491c3a03f468f8f8301c2049c78a40e1820a32240468f8308a2012470e80fd1a3e055c7fe91491d9a02fc0038e7f01c23dfc289865301f211240d282f882af03f468f82050422068c7ad4105811a3e0c23580fd1a3e012470e80031cfe03847bf8513005a376c78a8653079610a42808682811b3e0c0828f150092387407e8d1f011a3dfc28981279bb600b2082c675032d02368768573009238745038b3f005901260248f7f01fa02140b38f70810b02141cf8b3b0a1e0ee42cf814710f618540b8844a809304147b88f83011a3d6c0828f7101fa347c0248ecd042229cc0988f66820b1f84082802c8093012402dc05b1ee1012608284c900923c542f582fe820b03f468f8105017e016c7b880e1210a39fc7c18451000632248fe85f31e29016e07e8d1f00b6058a082c001191203a409340fd81fa055c7b840fd81fa32240af81591efe0d0c70e810503cd0566264815f08e203a405f804901c2421473f8e1d00060414644415782ae05620afc1631ee221fc78a4159991203f60008003017e03f473f412782ae3dc207ec0cb00ae003407e8f7101c218fc7bf40fd8cea03f40af8f7e81fb132407e846f0b5a24b40ac85731c3a3b340168f15024e47bc44890c682cf058c02d846f1a3d055e0b1805b02ae347a0b1cf150cea193499485f50fc23dfa0afc87d0be9039e7b880e7002505662538f7e82af039400981571efe0b2c0168a8108de38720abc0e50026106c91a8155a75e00b20a5c6770dcd04e62b18388826f194411a4133879e0f0a090c3cf06a9047e33b82d8823b19dc117411780120bc2024cf7f01c239fc024801301ba1c52024c25d013e3d6c7bf80e11cfe00b40248d1e821307a4326866d0d5e13fa082c105002603742458f71142e16fc7bf4105820a3dfc0848f67142e04c47b84109820a3dfc0848f5b013e2d5c7b84109953a3e0a082c1050212045c76685ad14a1045e7b382a1138e3d6c33e817712d600b2084c05701d5041602b800f001903a600380e11cfd0376325810f1efe122c8c5843b1d9a114420484050aca037478a8f832226347c2f1810501d23d9a06ec09f1eb6042406e410f89161af47c1843f0c6e15cc1098d1e82131a8421981492766005468f848b22263e0a024c04915e63d9a070c10901c23c5404f8f5b0bfe037670e8f83041e0372070c0e11a3e18f4084c0e11a3e00b412e80131aa6387400a810881c303843838c8881c3038478a92f909c23e0c04f8f5b21ea43c4190829921261e847b380f595e600b2070cf8325f2138487d845121f2003c06585e1013e109c9e38f5b005a08446a98e1d239e449204fc95d1efe023400980e10211023607a809f191219f4325805702de347c9e185f51ece05dc0468f14813f192c21590d90002114404f80132496000c68f8f8309fa3c5410d86890d524f449a4409f800202fc04f90d881c319dc08f85f51ece043c00980e11a3e25747bf864b02ee3c547c19113034e104411282d9229e090c70e410f9f0619f42fa867d01c2347c08f8f67024a12dc78a410b91562a82070c2a91e2a05fc00a80e11c39042610b8ecc820b194c94c8f5b040a04140848e1d002a3b3414f856b1ecd04267bf865325323d6c27080a903e60eb426783211d9a15cc09d863d28a9041610286530bf24a647ad8adf030204643c286bd1d9a1c243888a730e3e3d9c17783dc81d33dfc32992991eb61d3c87d8565053e3b3400a863d28aa014a071c01301c6039e0008c8901cb106c8af8f8281c7004c05f86091f0501de0bb802c80b7038c01686b3006a06a42fa867d1f06007402d846500ee) (q (ReplayFast.packedGroup 6 0x21435b8513004200dc021809b81463d42021c6512026010a01bc0850ca200dc04d914101bd026e14086510d6e144c0109013227e218c8f8890a806f021401b80df0136005c760409b8a26001426b8ee31dba46e462f40378d6e00dc04286510042026c0099013000a135c16882ed19361e5c1c18e911f8238bc079816d20e5026e04286510d6e144c04d901309ae0e0c0a4858b1f7247c47e5409b810a005c35b8513120902160438085002202fc009848b226e466c04140999ce639d42a38e7a8123028c04840858012021404386b70132026c4f18012814f0084783409b8d6e026c051c021139e004a04dc6b70026231c363833722e601fc994923f0e32020c2c589d68133144c7858513010a021c0488f5d14e6083c7b6409180423d42042c0870a26008411e8085014e3c2a042d19b00de138411e8001010a004a046c5471e2102162a38937190901de4f985471a3501be324815280c314946dc4055913614f44924021823a008201bd275031e137a015c6531079008e0c6801280434e6401b802b00423dac02a806e804300dc01580210026008c8ee91c11ef5015633b80370056015403b825a804701841f780370056008401184c70105018633b803700560154369825a80ab00b401b802b00aa3dac010832d00264c2405f8253071608141138f7b108e1a2468c911301061aa4242806080df05fc7b04055805600dc32992991a3219dc0108013034e08140428f7b08be00ee16e802c806f00ec02a802d011a3ab401b8f0b0c9600dc785802100dd00de0108036811b1934046803b005a0084009809112fe1f8405540918fc23b0a046c03b0042004c329808d075a3b243b58084811b194c94c802100260eb46784085a47e020a036c459053a005470c406b81d23062032cd13002a00c202ac1a90042004c01d8acf010d00ee0ef803a8097384c00a8d14808f379400a8ce68077008400980830b0a028c01080132556020a01bca0f002500ce22c802f80023212015c9fb005e00ac35e8f11004247c4009402b8cee25ac016802f0056008400982011ec6116404680210026116400092af18f900be33b802b12ba3d744b588cb13cd00ae01580d300421b144ef90490c9a021c4ae8013005e3db47858d1523b6435c9848299017e4c7c1af80e6805f1b140108013005e26b41cb402f8042151c009402b8042004c362895d0056384c8f88e188057008436290490c9a19dc4b5802d12ba004c01582ab1e22151c785402b80421b144ef90490c9a021c4ae8013098e020c2c58149017e0e2c10281b1263e508478840258c223842010c02101ae045433e8021004a44140168437010600bc7ae88cb150a3c2c4918ec2804b008408a80250d8a00ac2aa802c805700cc01580248067260408a80210066009447683210ae610dc04180bf01d6405411c8e7a804b00840128115086e020c33e80371ec63844465910501723c2201bc021022a00dc01080330b5a009408a8437010619f401d8df10676232c8028e008077008401985ad022a10dc041803b0eae4ec4764403b854a140a01bc2cb005900ae08a8021086e020c33e8a1b04723b22012c02100aa0084012802b08a24dec248855c804b008401985ad0ae604540128085086e020c33e8f6d1d863d74882833b12a600b2015c1150056008401985ad006e4abc62d4037822a00940158021006615cc21b80830cfa157431a849111fe12f434f87770e660cec7b18c7d0836033a019c0210cfa0332015c115004a008400080330cfa00ac0428437010600dc47f855d09224dcc25e857326521a7c32686a30eee00f43df824714fa00ec94882051ff2031c2708511005a06c41518d131ec6408c7ae403b86421cca019c0030002021433e809b090500ae0018001010a189424180d0804b0084165803b004210dc0128001002a19f40158505018603141c7803303fe47944a3855f147a1cfa019c02b0042011c2af900b085e00ca015c02b004100ee0108025021a00ae0328090804b00540108115004a088c114802b26f6504401d800d0d7a150492f80bb009603bc9708a7e80971e542cf904f107100ee97d802b8ff6008408a8025009611cc2368229044610dc31080150cfa003401586b700761b143ae836907660f44970806502960b3424384410a5e031a01dc021022a0034012804b0452019412383f5020e1414061402b878e1ef429684de804b005421b867d03fe479401289bd00a2251c23689eb0d8a1ef403683c70019009603588eb0d950086015811500763d84010867d0056045401d8f61131a00ac08a80991ed6009468c803b1ec2074c12d8e171ef6131c04180b9a66a00b204cc02b022a0094072403b850200ac08a80251a3219f401d929b04b64f14369403b8056045433e864d04b6192436940258056045401d8e17004a00847b040258056009412d81150076385c7bd867d05021b4c2bf80e31ed500960158115004a3dac7bd803b1c2e026433e864d034e08146b9869b082a06cc34486a90cd9026e31186270b4e48aa012c02b022a00ec70b86530136003c1378f61004a0cbc763409b8056045464180010385026601581151ef6114423281a11ed500ee04d802b013204544c080bf04b63dec76381410d3a3dac232803a813700ac08a809904b602a47bd8251024a0c1c0788f6a813300ac08a8f7b0436) (ReplayFast.packedGroup 6 0x106c20a805908ca00d401080a7192a0424790821b035a435c35e925f0d12073414c84db008e1aa43388f8f0e02508a053c41508ca1a1202cc46504220114811842100b2201c41f882708ca471402ec211260e1a2202cc21108ca471434490f50e521cac23283f7083249243b084b10f1a17340cd805d00b24c1c415879f081e17f200dc1030016040c0828117008e03e400d823d014e3f2a082c1030d8240ec11e4103820a041c07c801b01061b0401a902323e213840818574820f006c07c804701061b047b1826b0c323c42082c0f9003600d404183e3099615d207cc1050d8203e421b80a281f3041421b86c101f2045c0108f8d23e23e22082c0f9003600847c88117010503e600d802101f23eb40418465255e086207cc02101f2195436089ad016a15ec00940f9803600840d4823d01063d5c23292af18f61b0414083fb135a138408184f4803726fc07c8a3b00360cf487a80f9020a002c7b1410580360414083800b01f1041e01a84a70e05041600d823d11b63c4200dc0f9003600840058f56803703e4082801b0016031a00dc021047a3c1c00984b7005a483c00d410581f200840058f4e81f300d4010804701f204147c6846507ee4abc20a8c8b1e9e042411e4105808e03f619e88b113ba08141088f2b09023d8a07cc1170026045c01a802101f203f42328105255e0fdc63d84150211041608b80f901fa11940108f07144a3ff42bf8e0e81fb00847ab40f9867a43d419e86c513ba4fb478840f18012135a077c8b1010d03a601080191e11039e0038046816b002c023c047047a02d432681db09024ca432b830d0dee0e9a072c1d7074d02f64968032816b011c11e81db0c9a008424081bf25620a6485785530509029e10884651ae61a2420a853280d750b49218480808f011c03580a7017a10cc05a8cff1e22290c06140b5816a02f419c89dd01c7253c68d40bd80423c1c0108d110cea3d5c4b584b7005901ae023846f00d6000402380a7007a10dc01080bd1c1e4cb41f484611d7d02f621b808306720a1c4968a08814f129c023406b808e129c006806b008e029c3668046814f0084165814525f600b42d68451255e3d44785894d1d8501ae02384a718d2008463d84370106253c64240478042011c035801318f602f405380e301061bd486980331ea208147ab88470059038e03580bd0c32029a05ec021017a00cc016801d230502f60358021008e31ec00080bd0106034600980bf0916008421f91370ae63afc81489b7002a43940198537030214a205ec013017e122c21f85730066036a035c03300d602f2062c8a11c3102f600980bd005a0a1c15180d0817b0cdc062406b806600b40098047017a1934809808306720e0463f91d30d7a26b4642806b2002162c62d40bd8ca6404c0418033005a011c37a88a1120e30ea023c03301c6011c00980bd005a00840728f510ca60d6470782a50d7a25d407640e581c61af405140e3802602f405dc64d0175034e3269140817b02f405380d18d7a3c448f88f0b0c22469c50480cd927a020a05ec02d0546401414281b1035e0b5c0e680bd129a031619c80870222020a05ec0210d7a01547ab801d23e23d442a28ade808f011c05e8013008e02f40108e85047a193406090131d4502f606680bd018a0032067c0c104790336253823c817b0024062843725f6114406680211ce239d436680bc819b4abc62540c5808e031400280c7894e004a062c23d018a397c02380130cea0c9c5428e4f129a496a062c021000a39c2061c013016b10dc04140478186001406280b5018e011c8098c5723723aa2063c021189a46e47444047818a272402340c58c9a011a061c0470c9a011c0108e710177272430c8082816b02ec0238e750a2600b432980b52026228473f89071bc902ee05a80bb008e193406090131d3903060ed864d105902ee2788046816b011c0108e7109e23a0a023c047004208f47384047816a02ec11e80c1086600cc35e802d135a25340238e4e816b030415081b1041e02d205dc0bb047a030405a9013129e39fa05dc23d0c9639d2036c41b00da0fda05cc03d000231a2055c6490a721adc28985410e3210c4343870d062207ac1ed83c928de1bc2042c0330016466c32880430a26008404180851eba27247a84085a336020c0098043010a050c4b780211eae3d8c1c0848b0b7e3212042c007006501fe245843f23e2162c764406f954a3b02021c6e5006500be2a3802e806700cc021808500de005c11e86b70d8e47c403f8f11051e11ec38c8299056206bc0e687ba80df021400b808500de1adc289823d01373c2c8be8f6c810b026c328808500861adc2898905013601bc328919b1392020a04dc033008601bc04d823d0a2602ac7ae8513017205347b68a9d1c2502e6041894f1ed902ae35b89ad23e2466c7b180831a360ce400a932d1c31026e11e86b70a26278c785406f80de144c0108f51008601bc01089e480df08f4328803300de021404185af0d3101be02186b70a26008403789cf1ea101be39281db0ca201ba021c0430ca2004c042d01303b601be4af81530aca4c62021c23d002500de7d88d3b1fa2290c7ea4033806e010c01b86b70a2600840198009013500ce01b8009010a00cc8cd86510a26020c00b89c91eb900ce01b919b00de13841fd89370065010e0048012806f)))) (q (q (ReplayFast.packedGroup 6 0x4402b80531eb9015e00c801100ae004c05f805b0c123d8a02dc019007a00bc00880ba80af0064253803c80ab4fb400940458022006401e80450b020b6a022c019007a0044022801301d2014e05d802e808b006401e8653064d006e00c803d06b2006a018c339067a3b0200dc011003202fc01884c11ec6011c528857300360524009401b8cea11bc542801a8063130435e801105da00b40108031008e497c2a08a51078e174c02280130cea11bc21b8a850b1e00ac04182d107d20fb43ab8a9308222a32022c04714a215cc0088019029202fa01dc04b1d8500c60088019017e00a47ae846f0c12004a017c011003202fc0108f57094e004c24586091ea2194c35e80ed087e15cc31b90290302344200fc57301b5006600f8011005e006404186c101ce3d8c1a491a7003500660188019002200bc788801f1a3600847ab803b1eda01dc5608f6280770044289802d0042007c00c802f1e22007432590c71c321ce400380471ec500c600c8011005e3c4400f8d1b00423d5c00980c3028a16b45588ec8805f0084008801900623c1c00f8d11005e144c01690d705561af43088e0e806300440178019003e00c40298045002233fc22f82110a2600ea029c01100a600ba018c011005e00c4029c0d7002500c60108011003e007400c84330062021c02988b10105014e01781fd0042004400f801d005e00642198031010e29cc6898a2b008b46a40414031805e006400f8011008a00c404186c1000e019a018c0110a2600b44a78d1300e20aac32588a1006101160108011003a144c01686c50692020c3ab91290c22431c669402f803e008400c823300220144073802900a6084402280550866476c21e847d008615cc016943d005e021c1a488230106100c913402f802200ba02ac011003e039c014804500f2004a022c04500a7007c07380290d8a0144008801922fa33fa00cc0e700310146008805c8057004467880451d85006600080188037004468d8f6d00363b22014c01100563d7200cc02100a2194c0088513005a1af4193923f114203b40098083000e138400c8467053200a49668011190a503c73d40518022031c00f801100a23d8c68d89f31ed90146008801f00a23d7401080111ea2007c68a821123b613047098ffd21ea3b0c1909179104501462a3802b80220114689401f803e4bec06b898908a20f2c270802b0022001c02383fb1eb900ae35e801f028a164c496846f01ae26241e585610f0e138497d84510b5a167c33a82650056004401083fb1e163d44027c0a51d8500ae0298550803f004400f81a9000e004c023804f0ca603a403e86390022007c0098007008e06a402780e90ca6152c15994370d7a00ac2da805505de1542027c007008e004400986bd120a0144027801f010a50dc1ee805301ee15441258095233a15bc0ae84790966155c2ad4053856619342a54051803e004400980070d7a130402d404f803e00440098085000e1af40008021009e005402d81210271013e00f8007008e004400980850d7a013c26e89050f0e014429e83cf0d7a0484177828f219e05942dc8321231e014c10281f300c1013e00f80850f0e014429e85370022000412b802d000e1af427084d3118227fc06d918f0bbe020ca088053009e1a9c10280690c821e6402b854b05de0a641b7870a80af011c00880211e9e22c476040518d7a137c26d85d30ac1007e00f86bd00ae00440108513000e00b403380510c4e179c2da853d0f0a226c04392790d621c24308857309c2012438980911e0e03bc1ef85c914b9024600886d10daa1d5c1558e1880a301f402888ac80fb14dc280927880a31af40108495012e0dec23a80510aee092c13c807d032204b4352812f0b0502362898011005a0aac863820f035e32140e6940f09c21514319927880cf144c008802d008e00847848f4f1ec6083c8638024803f007c00380bd0002005435e80350022008401680671c1e31ec5408f5080cf0044009805b00ce00440098e190a8e012a033c011013600448f88a811909016e02380111209007e00f805a80c30044048401f8d7a001c03380870022004c00f802f814a3c2a00fc011000e011c05e802d0d7a00d4046802f0a8e026420d89f9177a2efc1fb8e1922aa16fc22b8453086a007c105820709de121424481d100c242243f98083066604a2033c04700223d74463801280c3404c06d817b2069016e0088021006f3d4435e80a30023002401b801100b60c34240405b8022076c01b801100b6072c12a82490c9a10e202dc00b006e02f408b86bd0022016632681db23d6195c98240378012004435e903b0022002c02380f900b201840058047022e34bc7da805b0d7a19345338637006d016607c805b0016011c08b86bd014e34d47e580fd1dc6019c02c885b255d029e008800b008e1af408b80450c9a001453380a7237234c202dc00b008e045c05a805a81f313c400840b5804234840228f8c814f30740228c9e80bb00847ab8f51008a344202dc021022e002c0238f8680b33d8c0028c9e808b016c87a8059204613e4279805b0422119400d91c5008a0ddc0a787c1104e017202dc0a701f215cc02d823d276a19341938021016a3e2202dc5730036008475f85ad00b503e6053857301f216b49da8117002503e600d8021022e3afa053c3a121c901661d0846507ee) (q (ReplayFast.packedGroup 6 0x6ac14482df0fbe073c55e8ab91799005e0088037108a0c8480f836d0b1a0af400f8013004202a400c8017007200a468c8ce7015e1e82014c011015200641408037108a407c1b6801f0042004c00b858d064200e4014803b002a00cc56780438ffe3dea01dc0110026096c67f8e5f002a29dc01940398d7e09ac0504037804202a400f80190026005c35f8039098200dc1358f0a8073006414080a9006e00ea019c4c1010d007e00f8039008600cc291802d09d224dc8118c848087006403c40398502006405480390077130401440398a4600de01687e10067004401086bf1eaa1304012cf7b22fa096a00fc0110032008400f8f551ea2148c01c401f80020a0400c80a9003e4ff401e80290a460094016402980223dac040803a804b1afc8be80110fc23dea00fc001033a4ff401e40198032177400c801f004200a400c8005003a10ac40191870a36192c1198033006e48fc010801d009200945608d1a806f192c0108f57247e0092019c011004200a400c8005003a461c28d842b1006192c119923f009200947bd8f6301aa008a012c02d00921db43ab8a49081a103c529819f14b1007e002800f017100660088019047a00a4a0982c509020084857942d03b6002c32988c904f219ac37d87130dfe512c1e9800905720a6400f8889247e1a9448c8485093a180430787eb027a43ec2708033004a3e8c06f93031f39009601080252556462c76d40338066004421f80370daa214a01bc011138e1f2a019c01101be271c74887cb26823eea00fc6530042147c50040198052006400f8033006e0bfc121864b0042010c33a8785092e21d434f86a70cca198c12c827321f20b0438740438052006400f8033006e0bfc121864b0042189400390510932188c33a85eb0f0a051c353875109ce0b1482c4037807a001c0a281b51cbd00ce00c940d006500ae91f80dc803f0064325801f005648fc019c031009100ae01480211a22192c97e804901aa038c689401f8c960084015923f0bfe00b400f8f4f0546435c7ab4031842a004a00fc02101aa007c009402b803200ac0098031017e192c91f804915821614003819d268239ca018c64b247e0124560819d18fa08747b1402b841a192c97e8049158200ac458867501aa3b042f58101092500ae32592fd00922b0410688b10c96035497d814502263b0200cc01100523464015825b002215ac7b0864b0042006491f8011009200be5218f7a805700a40088d1900420064325923f00922b047b086bf00ea3dea014c029047a192c00a923f04ba020c0098087159e008400c88b10022008400c8af104b500a632983eb04861df401482f50ded00a6329802b0c4600542f9802d0d5640f4041856b005100ae2fc80730b7a458a014c87f0022008416885bb276600a41b28ebf1eae0cec367402980224ecc2dd80211e9e0084168803115321d5c7b140258022007c7c58025003208f432983eb20ba120437e877c804b004400c80051922349c0128ed5001600247438b231b6100960088019000a32440088019001236c411e94130532122c555816a803f02a4219801f004a00a400d8018805315ac18e823d002a34440cc80490ed63d5a012c433002f005c710801b1ea1005e012801f002e383c0788e290bd2131200bc015002e08f4688845b00520af437c9472802f005415c80172826344422d802980220932012c0111c4a006c7aa401f822e004c0088f55159e3afa00dc53f047900667aa8011802200a40098019017e009400d802b1eda122c0178f6301d601dc00f8ec9002a26dc90f855a803f00440158019017e00a40098037091600bc7b180eb1cf6006c4dd8083003e10fa015c011003600b435e8029002647c4015401b8052006c0d480112336010c019842d015500ae00880290026006405f8025091600dc00d81a90d8e00ac0438111010600bc3ab8f5d22520114155804a805700dc012801b0022023a014c037004a006c0088675150a013c01b801b002210dc041867512d600b4023894f0eae083c5428327003202fc01290c700a200ac014833d011603ac16b84630842339a028c0370036011c1078011086e020c33a8a8508de22c46f84047802219d44b5802d086e020c5428019017e00dc00d8ec9129a0cf47b180ff01d615cc80a8e7a806f004401b867512d600b40128051086e020c0108f511eae006c23793351c1d00de0108025002200da012c011003202fc00d80210a26192c0169013010600947ab88a1064e383c00982ab091600bc7a786e501a2435c688402f808e295421f40258c960c9c008864b2026020c00d802f00a601544a786bd0049015632580110189014e008802f0c96404c041801b00a6249c7b140538022144c016801b055600bc009864b2026020c00c80bf129e01c403781191a2500be0088013005e0044289802d00360aac3258019017e404c0418021091601140758e7b218e10ec00e845121b20232022c757087e15cc30d86d6805f192c39c80110026144c01690130106006c00c80bf0352386451d87571bca44a403e89bb19a6021c2fc810a80370064008803d00a61b1402a80530022006401e80bf008a006c0178433091602144b4808300ae3db40758e75222610fc4dd8d150ae6198476140578022006401e805312d2020c05f86c5091610ec14e806300fd014e00c803d008a) (ReplayFast.packedGroup 6 0x540ed80090c9a000c85992b110860adc03540098022002411e802100060b8400580151c3e3e2c7408d531f1d00260048015847a076c1be81c50d5e0adc163941280130044140823d0c9a076c0008021000600547128fa70012002c91f82a51d0e3ea48e9828501660cec16b813f1daa50b412a92b1019100560018021050208f432681db002a38a43f08009001648fc7108d591bce38ac859859926824ac402c8e230ae60b3c3228237089e1a5c29340158022000c010828116ae005432d92f900163a0a00ac23d0c9a076c0108003072642cc00492b1059e149c9788027061e51dc34b86910d2a213420a816f002a14ac3874015a29e104c7d0848b007d00162e0813a800300440108003000a005c7aa8e0f18f600045ab8f510c9610ac00a8581247e19bc01e8083039a06340d680132496007200bc011000a000c00c8c3b19062d5c63f864b247e020c00f8017006200446418145000e15cc00d401780223064641923f01062ae455e8031002e035401e89c918f9007e00880050032000c61d8c8316ae31fc325923f01060974009801f0053001c03d401f8022001400c8c83000630ec5ab8c7f0c9648fc041825d0026161400dd3411895006600880050006000405f80191c2e006c00f8f6b005200f4326802f00260cb4984402f802248fc04180d513923d82014c011005219d4882802d15e2431a014c01309160044009832d0875007e05f90d924961144984801280370044002801917722ed40008d1900363dac2c0801704b5006e00883ef0006001400c8d1917722ed40008021002e00f40848137082a50c41fc4019800a006400080bf0022006c06e919b0411006e2cc801e8033006400280031c260004325923f1c3a16047008b39166a006c00b8cd280470354009401ba496008a00cc011000a000405f80190036004c2cc80dd0ce61aec8f580b0803700440018005003219d4882943125f2027200cc0050002000c325842b002a160491f9477007a020c0e6818d248206bc0098bbf177a0a8406a924b1a26005e9c490f113ba233c1828373073a413200ac011230e10ac3258567106e464c36c80831112008a002c23d05c208f432680050042000c00a8019002e30f4004923f001630a464b8c4d0b32323c9e58d531929005e00b8015019e0084001823d000a00640ed8c450016315c5ab92f9194e1384276839321f632ec3af93c68033004411e864d000a3244060923f1969005e9fd823c802b004411e864d000a00840018c3f1916327491f8ca316ae3264008823d000a32740ed8393040a22c462f864d25620024615859903e6326c190806b04ba0bd40204003802a000c11e941304860a6416291b7047a00a4a1640158022005400b8003047a0064017801b1a5e32647d9848100161934004923f040a3a3c6dc8fb9268245242cc857308a243b47d8401b8036000a017c003047a14fc0088003047a504c1648015005e34cc3f08d36805f00440018017005e00dc11e94130592006400a8009006a00cc240820500723f1465086ef0a624d0420d841326fa452201cc011002e1f8464e80110836298c1fb84651f8500de0088003047a504c164801700323a5c62790b5126d00d601a80111a662afc64e403582ea1f84377403380223eec7df8a63193500560088017000608f400c801528260b2415c8033006a3b747728c5f14c63b82019c003047a504c14c8037058a1934121803301c900de0088003047a120410294130572193401080371f1622c491f8fc6806f000c01b823d28260ae4162864d048603941648021047a1f847c782f500d500de001823d09020814a0982b9004200647c388b127f63ee201ac003047a504c162864d0486039414c8033850a0b5c37b402f8016000a014c255038d005e00280038022005c00c800300523dac7b0802f0026116c00880211eaa00cc0f981f1067208ec06e80ad0d52027a019c01100423d541088f7a805f00440108f551ec219d4882802d0066096c32692fd005e020a019c01100422bcc7aa40298006008400b8019005200cc7ae8f0b1ea2083401a8675220a1ad201ac01100423d44785803101ba48fc32480f4806700cc00187e1005a192438c80110d664f2c00993b50ae6161406e878102460cd2019c0290042005c7848f4f0fc200b432493cb00261ffc7b140298006006400b8033002200d40108f5d1ea219344e4913f01ba0c8497e833500263db42b991db0879000e0108017003202a400180291eba3d4402580d31d8500a60088003002e00a40198f60805300440148003015200dc05b80d31d8d00de00180338fc200b416487a109c22682014c0030042005c7a78d110c9a00440108f55002a3afc567801325fa0382001c011004200640018f551ea2344400a80291d7d000e0088017003202a400180651ec23d747608029959e007e3f081550025000e00880190006004c00f8d191a2a33fc3f0802d0ffe346a00fc013002a021c0088acf04b62bc45394003802202a400180b704b63b1c33a9105129a00b2001c0190006345433a811a8007005c00c801f00063c2c33a9105200a00b200fc01106420ce406e80890cf222a435d8781220a1c7409985d7151e2482001c015000619d400f8161041e29cc8c1888e803f1f842bc802c8007032c0018007017e00f40f981f5050e082c103823f0536))) (q (ReplayFast.packedGroup 5 0x1c7aa8e0f16ae3d44325906b010628fc7ab40078022002433a9105000a000c003864b0c9a50c450489c7001603740068321066a15cc2d884cf1d8d00361438004801724f40024007801219d4882802d000a41ac0418339000e0014004800323a63862003c009000a000c0168083129e241c4e48e00800b004400480210006002c3258015000e00347b08f4f247e4f2c12e8083005a344c5038f63155e43d451185731d820c84002400d800e04c4005400780220034005864b0012008400980172086001c04180bf042a122c7aa805f06423dec9bb911304b634642f193b30291005e008800b0c9600247b0800fa47e08540414007800e003600880090016192c006923f010639cc7b08015042a354c00993cb00590036008800b0c960024010800d1eaa410c06a803101050036005864b0012008c008800b0c96408400080150012003400782150ce60372007c0110d7e39e42f28024801b0044219800b0c9600248218083001a003c7bd400d80221afc190829705ae10cc00a800b00120004392833d001a003c73c8d1922ea1044889400f801200c2006c6bf052e0bbc14a9361001200040078017010e003400d815b071a04d4034804c8037192c0048001001e008400180f705aa1abc04a8719154e09f433583fd0cfd005e159877c802b0044005864b0012000c70b8e11247e035470e80130b0a00549a08de4802b004400180090c9603540098e17247e00a470e400b8022002400080210006002c00a8e131c220bcc02f86bf10e6005c8ee86490e324f2c385801300da1cb200bc0090006000449b8e12802b00440058001001200547b08f6b002e2a040164017802200241798f6b00423d5432493cb0dd6004c021825a802b00440058001001e00240018b571eba0bcc3408299002a14ac29d84cd286210c437581cd035e3c2a00ac0110d020a6435f82f30012000c38687130e3200b4a1886d480170044004800b002a004400580090002005c7b08f6b0d7e006c06a93ed0aaa024c4fc825a8037004400cc32d255d005e008800b0012000450b85311eba01e40098acf268245d476191570fdd002e008800b000200240018b351672385c7098e111bca106c53192f90d7e00b4271855500260d049a0848f255d002e00880010012000c0058e171c26384453181750d7e00b42aa801280170044004800b002b39d45ab8e7880170044000800900163dac9578a81005a19249e5832c8017004400080f30012285c2988f5d0f9e3b0c6a9934101b200b416b8649279643343f74009801208f4170801503b6193400192b1037e016416782370a4e4bc4187869505061c3a004c23d05c2) (q (ReplayFast.packedGroup 3 0x1c00980051eaa00047a8864b001d000600880010006008400480051c1e285c7aa40058022002400280010006002c016800d2862005415291d3050a503c19586d5151603ec1814015802200340048007002600040018e1702a2384a006c0110012002c01680050006192c0068e17247e0a94066400d8022192c004800b005a001c0098005025600aa005c005001a002c004800700261c64882919301060ce42c289d6801b00440058009000a464c7bd8083129e0d9412d400b802200240038001001600647b5400b8022002400180070026001438c84e5042a0c8431580dc800f004433a8005001200840019105005a) (ReplayFast.packedGroup 0 0x880210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40028 : (runProg 6 (evenMask 217) (s40028,get4 s40028 0) p40028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h35 h50 h51 h57 h67 h99 h116 h118 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s40028 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3684,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5301,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1759 u97 97),(R Z6610 u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2429 112),(R Z7202 u19 19),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z354,Z4766,Z354,Z354⟩,⟨Z1254,Z5645,Z1254,Z1254⟩,⟨(R Z1975 u118 118),(R Z6810 u19 19),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2749,Z7332,Z2749,Z2749⟩⟩,⟨⟨Z590,Z4932,Z590,Z590⟩,⟨(R u32 Z1419 32),Z6076,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6947,Z2164,Z2164⟩,⟨(R u123 Z3035 123),(R Z7480 u118 118),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z749,Z5141,Z749,Z749⟩,⟨(R u32 Z1533 32),Z6322,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2309,Z7072,Z2309,Z2309⟩,⟨(R u123 (R u119 Z3248 119) 123),(R (R Z7624 u19 19) u118 118),(R u123 (R u119 Z3248 119) 123),(R u123 (R u119 Z3248 119) 123)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3763,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1122,Z5432,Z1122,Z1122⟩,⟨(R Z1844 u52 52),Z6728,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),Z7228,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z401,Z4804,Z401,Z401⟩,⟨Z1315,Z5883,Z1315,Z1315⟩,⟨(R u48 Z2032 48),Z6836,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7374,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z628,Z4992,Z628,Z628⟩,⟨Z1466,Z6130,Z1466,Z1466⟩,⟨Z2183,Z6971,Z2183,Z2183⟩,⟨(R u123 Z3088 123),Z7509,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5178,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1576 32),(R Z6383 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,(R Z7099 u19 19),Z2333,Z2333⟩,⟨Z3339,Z7664,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3878,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5467,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1899,(R Z6759 u118 118),Z1899,Z1899⟩,⟨(R u113 Z2507 113),Z7269,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4850,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1348,Z5981,Z1348,Z1348⟩,⟨(R u112 Z2073 112),(R Z6888 u19 19),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z7412 u19 19),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z676,Z5065,Z676,Z676⟩,⟨Z1489,Z6188,Z1489,Z1489⟩,⟨(R u123 Z2231 123),Z7009,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3145,Z7545,Z3145,Z3145⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5226,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1608 96),(R Z6438 u19 19),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z7125,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,Z7711,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4746,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1210 32),Z5511,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1936,Z6785,Z1936,Z1936⟩,⟨(R u116 Z2671 116),Z7308,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z545,Z4892,Z545,Z545⟩,⟨Z1388,Z6035,Z1388,Z1388⟩,⟨Z2136,Z6914,Z2136,Z2136⟩,⟨Z2984,Z7437,Z2984,Z2984⟩⟩,⟨⟨Z715,Z5097,Z715,Z715⟩,⟨Z1511,Z6262,Z1511,Z1511⟩,⟨(R u112 Z2274 112),(R Z7048 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,(R Z7581 u19 19),Z3176,Z3176⟩⟩,⟨⟨Z1027,Z5262,Z1027,Z1027⟩,⟨(R u96 Z1652 96),Z6482,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z7171,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3579,Z7767,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3716,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1098,Z5306,Z1098,Z1098⟩,⟨(R (R Z1763 u66 66) u97 97),Z6626,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2433 112),Z7208,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z372,Z4774,Z372,Z372⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5720,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1988 35),(R Z6817 u19 19),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7338 u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z595,Z4953,Z595,Z595⟩,⟨(R u32 Z1430 32),Z6090,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2168,Z6952,Z2168,Z2168⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7490 u19 19),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z764,Z5145,Z764,Z764⟩,⟨(R u96 Z1548 96),Z6338,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,(R Z7082 u19 19),Z2314,Z2314⟩,⟨(R u123 Z3256 123),Z7635,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3830,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1129,Z5436,Z1129,Z1129⟩,⟨Z1859,Z6736,Z1859,Z1859⟩,⟨(R u112 Z2475 112),Z7235,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z459,Z4808,Z459,Z459⟩,⟨Z1325,Z5951,Z1325,Z1325⟩,⟨(R u48 Z2041 48),Z6856,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,(R Z7391 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5024,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1476,Z6158,Z1476,Z1476⟩,⟨Z2188,(R Z6977 u118 118),Z2188,Z2188⟩,⟨Z3109,Z7515,Z3109,Z3109⟩⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨(R u32 Z1580 32),(R Z6405 u19 19),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,(R Z7106 u19 19),Z2337,Z2337⟩,⟨Z3395,Z7672,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R u119 Z1181 119),Z5471,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6765,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7277,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R Z511 u66 66),Z4859,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1353,Z5987,Z1353,Z1353⟩,⟨Z2083,(R Z6896 u118 118),Z2083,Z2083⟩,⟨Z2958,(R (R Z7418 u19 19) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z680,Z5069,Z680,Z680⟩,⟨Z1499,Z6206,Z1499,Z1499⟩,⟨(R u48 Z2243 48),(R Z7017 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,(R Z7558 u118 118),Z3152,Z3152⟩⟩,⟨⟨(R u67 Z979 67),Z5239,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u32 Z1638 32),(R Z6446 u19 19),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),(R Z7132 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R Z7724 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4753,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1219 32),Z5543,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1948,(R Z6793 u19 19),Z1948,Z1948⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7313,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u67 Z556 67),Z4904,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u123 Z1396 123),Z6046,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2144,Z6920,Z2144,Z2144⟩,⟨Z2989,Z7445,Z2989,Z2989⟩⟩,⟨⟨Z723,Z5106,Z723,Z723⟩,⟨Z1515,Z6290,Z1515,Z1515⟩,⟨(R u112 Z2281 112),Z7054,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,(R Z7589 u19 19),Z3191,Z3191⟩⟩,⟨⟨(R u116 Z1031 116),Z5266,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1656 96),Z6502,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z7177,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3614,(R Z7809 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨(R u51 (R u35 Z1782 35) 51),Z6642,(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,⟨(R u112 Z2437 112),(R Z7216 u19 19),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z379,Z4779,Z379,Z379⟩,⟨(R Z1302 u81 81),Z5738,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u119 Z2006 119),Z6822,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2817 119),Z7345,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z612,Z4970,Z612,Z612⟩,⟨(R u96 Z1444 96),Z6110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2172,(R Z6959 u19 19),Z2172,Z2172⟩,⟨(R u123 (R Z3051 u115 115) 123),(R (R Z7496 u19 19) u118 118),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z773,Z5152,Z773,Z773⟩,⟨(R u96 Z1558 96),Z6358,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,Z7087,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7642,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3860,Z187,Z187⟩,⟨(R Z1143 u118 118),Z5440,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1866 u99 99),Z6741,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2479 112),Z7241,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z478,Z4812,Z478,Z478⟩,⟨Z1337,Z5963,Z1337,Z1337⟩,⟨(R u48 Z2050 48),(R Z6864 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2876 119),Z7400,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨Z1480,Z6175,Z1480,Z1480⟩,⟨(R u35 Z2204 35),Z6984,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7523,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5208,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1600 96),(R Z6410 u19 19),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z7111,Z2341,Z2341⟩,⟨Z3433,Z7689,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3886,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u119 Z1189 119),Z5483,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1924,Z6769,Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z7295,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z522,Z4870,Z522,Z522⟩,⟨Z1357,Z5999,Z1357,Z1357⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6903,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7424,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z695,Z5077,Z695,Z695⟩,⟨Z1503,Z6234,Z1503,Z1503⟩,⟨(R u48 Z2253 48),Z7035,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,(R Z7568 u19 19),Z3156,Z3156⟩⟩,⟨⟨Z1003,Z5247,Z1003,Z1003⟩,⟨(R u96 Z1644 96),Z6453,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z7147 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3467,(R Z7743 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z335,Z4757,Z335,Z335⟩,⟨(R u96 Z1235 96),Z5606,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7320 u19 19),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z565,Z4912,Z565,Z565⟩,⟨(R u123 Z1401 123),(R Z6052 u19 19),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2151,(R Z6933 u19 19),Z2151,Z2151⟩,⟨Z2994,Z7452,Z2994,Z2994⟩⟩,⟨⟨Z737,Z5119,Z737,Z737⟩,⟨Z1519,(R Z6299 u19 19),Z1519,Z1519⟩,⟨Z2292,Z7058,Z2292,Z2292⟩,⟨Z3207,(R Z7596 u19 19),Z3207,Z3207⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5272,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1723,Z6530,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R Z7189 u19 19),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3618,(R Z7826 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z3759,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1113,Z5418,Z1113,Z1113⟩,⟨(R u35 Z1820 35),(R Z6718 u19 19),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2459 48),(R (R Z7222 u19 19) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z391,Z4800,Z391,Z391⟩,⟨Z1307,Z5745,Z1307,Z1307⟩,⟨Z2018,Z6829,Z2018,Z2018⟩,⟨(R u119 Z2827 119),Z7352,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z617,Z4984,Z617,Z617⟩,⟨(R u96 Z1452 96),Z6122,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,(R Z6964 u19 19),Z2179,Z2179⟩,⟨(R u123 (R u116 Z3080 116) 123),Z7502,(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5165,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1570,Z6369,Z1570,Z1570⟩,⟨Z2329,Z7094,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7649,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3864,Z262,Z262⟩,⟨(R Z1147 u118 118),Z5455,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6750,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u112 Z2483 112),(R Z7252 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4830,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1341,(R Z5977 u19 19),Z1341,Z1341⟩,⟨(R u112 Z2065 112),(R Z6877 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2928 113),(R Z7406 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z668 u69 69),Z5060,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1484,(R Z6183 u19 19),Z1484,Z1484⟩,⟨Z2219,Z6991,Z2219,Z2219⟩,⟨Z3134,Z7530,Z3134,Z3134⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5214,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1604 96),(R Z6423 u19 19),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z7118,Z2345,Z2345⟩,⟨Z3439,Z7696,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z308,Z4740,Z308,Z308⟩,⟨Z1195,Z5497,Z1195,Z1195⟩,⟨Z1930,Z6779,Z1930,Z1930⟩,⟨(R u116 Z2667 116),(R Z7302 u118 118),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4875,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1363,Z6019,Z1363,Z1363⟩,⟨(R (R Z2131 u73 73) u97 97),Z6907,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2975,Z7431,Z2975,Z2975⟩⟩,⟨⟨Z704,Z5092,Z704,Z704⟩,⟨Z1507,Z6245,Z1507,Z1507⟩,⟨(R u48 Z2260 48),Z7041,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3164,(R Z7575 u19 19),Z3164,Z3164⟩⟩,⟨⟨Z1017,Z5258,Z1017,Z1017⟩,⟨(R u96 Z1648 96),Z6465,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z7155,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3528,Z7751,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4761,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1242 96),Z5625,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1971 u118 118),Z6805,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2724 113),(R Z7325 u19 19),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z579,Z4926,Z579,Z579⟩,⟨(R u123 Z1406 123),Z6063,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2156,(R Z6941 u118 118),Z2156,Z2156⟩,⟨(R u123 Z3028 123),Z7467,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z741,Z5127,Z741,Z741⟩,⟨(R u32 Z1523 32),Z6306,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z7068,Z2305,Z2305⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7611 u19 19),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨Z1077,Z5287,Z1077,Z1077⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6558,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z7195,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3708,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5303,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6617,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),Z7203,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z356,Z4767,Z356,Z356⟩,⟨Z1255,Z5658,Z1255,Z1255⟩,⟨(R Z1976 u118 118),(R Z6811 u19 19),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2754,Z7333,Z2754,Z2754⟩⟩,⟨⟨Z591,Z4935,Z591,Z591⟩,⟨(R u32 Z1420 32),(R Z6081 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z6948,Z2165,Z2165⟩,⟨(R u123 Z3037 123),(R Z7482 u118 118),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z761,Z5142,Z761,Z761⟩,⟨(R u32 Z1535 32),Z6323,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R Z7077 u118 118),Z2311,Z2311⟩,⟨(R u119 Z3252 119),(R (R Z7626 u19 19) u118 118),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3764,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1124,Z5433,Z1124,Z1124⟩,⟨(R u116 Z1856 116),Z6731,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2472 112),Z7230,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z403,Z4805,Z403,Z403⟩,⟨Z1316,Z5891,Z1316,Z1316⟩,⟨(R u48 Z2035 48),Z6838,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7376,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z634,Z5003,Z634,Z634⟩,⟨Z1472,Z6138,Z1472,Z1472⟩,⟨Z2184,Z6972,Z2184,Z2184⟩,⟨(R u116 Z3092 116),Z7511,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5183,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),(R Z6401 u19 19),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,(R Z7100 u19 19),Z2334,Z2334⟩,⟨Z3341,Z7666,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3879,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1175,Z5468,Z1175,Z1175⟩,⟨Z1905,Z6761,Z1905,Z1905⟩,⟨(R u113 Z2508 113),Z7271,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4854,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1349,Z5983,Z1349,Z1349⟩,⟨(R u112 Z2074 112),Z6889,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2937 113),(R Z7413 u19 19),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z677,Z5066,Z677,Z677⟩,⟨Z1490,Z6190,Z1490,Z1490⟩,⟨(R u123 Z2234 123),(R Z7011 u118 118),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3146,(R Z7547 u118 118),Z3146,Z3146⟩⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨(R u32 Z1628 32),(R Z6439 u19 19),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z7127,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R Z7713 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4749,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1212 32),Z5537,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1941,Z6786,Z1941,Z1941⟩,⟨(R u116 Z2672 116),Z7309,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u67 Z546 67),Z4896,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1389,Z6038,Z1389,Z1389⟩,⟨Z2138,Z6916,Z2138,Z2138⟩,⟨Z2985,(R Z7439 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z719,Z5101,Z719,Z719⟩,⟨Z1512,Z6266,Z1512,Z1512⟩,⟨(R u112 Z2275 112),Z7050,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,(R (R Z7583 u19 19) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u116 Z1028 116),Z5263,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1653 96),Z6490,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z7174,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3589,(R Z7798 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3719,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1100,Z5308,Z1100,Z1100⟩,⟨(R u35 Z1770 35),(R Z6633 u118 118),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2434 112),(R Z7210 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z375,Z4775,Z375,Z375⟩,⟨Z1281,Z5727,Z1281,Z1281⟩,⟨(R u35 Z1990 35),Z6818,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7340,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z605,Z4955,Z605,Z605⟩,⟨(R u32 Z1431 32),Z6098,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2169,(R Z6954 u118 118),Z2169,Z2169⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z7491 u19 19),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z765,Z5146,Z765,Z765⟩,⟨(R u96 Z1549 96),Z6346,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z7083,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7636,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3831,Z184,Z184⟩,⟨Z1133,Z5437,Z1133,Z1133⟩,⟨(R u116 Z1860 116),Z6737,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2476 112),Z7237,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z471,Z4809,Z471,Z471⟩,⟨Z1327,Z5954,Z1327,Z1327⟩,⟨(R u48 Z2045 48),(R Z6858 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7396,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5027,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1477,Z6166,Z1477,Z1477⟩,⟨Z2189,Z6979,Z2189,Z2189⟩,⟨Z3115,(R Z7517 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z894,Z5190,Z894,Z894⟩,⟨(R u32 Z1581 32),(R Z6406 u19 19),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,Z7107,Z2338,Z2338⟩,⟨Z3397,(R Z7679 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z293,Z3883,Z293,Z293⟩,⟨(R u119 Z1184 119),Z5473,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6766 u19 19),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7284 u118 118),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z512,Z4860,Z512,Z512⟩,⟨Z1354,Z5990,Z1354,Z1354⟩,⟨Z2084,Z6898,Z2084,Z2084⟩,⟨Z2959,(R Z7420 u19 19),Z2959,Z2959⟩⟩,⟨⟨Z689,Z5070,Z689,Z689⟩,⟨Z1500,(R Z6214 u118 118),Z1500,Z1500⟩,⟨(R u48 Z2247 48),Z7019,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,(R Z7560 u118 118),Z3153,Z3153⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5240,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1640 32),(R Z6447 u19 19),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2360 48),Z7134,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,(R Z7726 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4754,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1221 32),Z5591,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1951,Z6794,Z1951,Z1951⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7315 u118 118),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z557,Z4905,Z557,Z557⟩,⟨Z1397,Z6047,Z1397,Z1397⟩,⟨Z2145,Z6921,Z2145,Z2145⟩,⟨Z2990,Z7446,Z2990,Z2990⟩⟩,⟨⟨Z724,Z5107,Z724,Z724⟩,⟨Z1516,Z6294,Z1516,Z1516⟩,⟨(R u112 Z2285 112),(R Z7055 u19 19),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3194,(R Z7590 u19 19),Z3194,Z3194⟩⟩,⟨⟨Z1036,Z5267,Z1036,Z1036⟩,⟨(R u96 Z1657 96),Z6505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z7185,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3615,(R Z7811 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨Z1107,Z5342,Z1107,Z1107⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6650,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u48 Z2456 48),(R Z7217 u19 19),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z380,Z4782,Z380,Z380⟩,⟨(R (R Z1304 u73 73) u81 81),Z5741,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2007,(R Z6824 u118 118),Z2007,Z2007⟩,⟨(R u119 Z2821 119),Z7346,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z613,Z4980,Z613,Z613⟩,⟨(R u96 Z1445 96),Z6114,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,(R Z6960 u19 19),Z2176,Z2176⟩,⟨Z3052,(R Z7498 u19 19),Z3052,Z3052⟩⟩,⟨⟨Z774,Z5157,Z774,Z774⟩,⟨(R u96 Z1559 96),Z6361,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,Z7088,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7644,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3861,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1144 u118 118),Z5441,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1871,(R Z6743 u118 118),Z1871,Z1871⟩,⟨(R u112 Z2480 112),(R Z7243 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4816,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1338,Z5966,Z1338,Z1338⟩,⟨(R u112 Z2058 112),Z6866,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7401,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z660,Z5057,Z660,Z660⟩,⟨Z1481,Z6178,Z1481,Z1481⟩,⟨(R u35 Z2207 35),Z6985,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7524,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z920,Z5209,Z920,Z920⟩,⟨(R u96 Z1601 96),(R Z6418 u19 19),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R Z7113 u118 118),Z2342,Z2342⟩,⟨Z3434,Z7690,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4733,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u119 Z1190 119),Z5486,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1925,(R Z6774 u118 118),Z1925,Z1925⟩,⟨(R u113 Z2558 113),Z7296,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z531,Z4871,Z531,Z531⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨Z2110,(R Z6904 u19 19),Z2110,Z2110⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7426,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z697,Z5083,Z697,Z697⟩,⟨Z1504,Z6238,Z1504,Z1504⟩,⟨(R u48 Z2254 48),Z7037,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R Z7570 u19 19),Z3157,Z3157⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5248,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u96 Z1645 96),Z6454,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z7149,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3510,Z7745,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z336,Z4758,Z336,Z336⟩,⟨(R u96 Z1236 96),Z5613,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1959,Z6799,Z1959,Z1959⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7321 u19 19),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z567,Z4916,Z567,Z567⟩,⟨(R u123 Z1402 123),Z6054,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2153,Z6934,Z2153,Z2153⟩,⟨Z2996,Z7461,Z2996,Z2996⟩⟩,⟨⟨Z738,Z5120,Z738,Z738⟩,⟨(R u32 Z1520 32),(R Z6300 u19 19),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,Z7060,Z2295,Z2295⟩,⟨(R Z3208 u118 118),(R Z7605 u19 19),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5277,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6538,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),Z7190,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3619,Z7831,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z3760,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1114,Z5422,Z1114,Z1114⟩,⟨(R u35 Z1822 35),Z6719,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u48 Z2461 48),(R Z7224 u19 19),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z392,Z4801,Z392,Z392⟩,⟨Z1309,Z5746,Z1309,Z1309⟩,⟨(R u119 Z2019 119),Z6831,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2828 119),(R Z7357 u118 118),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨(R u96 Z1456 96),Z6125,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2180,(R (R Z6966 u19 19) u118 118),Z2180,Z2180⟩,⟨(R u123 Z3082 123),Z7504,(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5167,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),Z6370,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,(R Z7095 u19 19),Z2330,Z2330⟩,⟨Z3333,Z7651,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6751 u19 19),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2484 112),Z7254,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z498,Z4831,Z498,Z498⟩,⟨Z1342,(R Z5978 u19 19),Z1342,Z1342⟩,⟨(R u112 Z2067 112),Z6882,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 (R u113 Z2930 113) 123),Z7408,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5062,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1485,(R Z6184 u19 19),Z1485,Z1485⟩,⟨(R u123 Z2225 123),Z6993,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3137,Z7539,Z3137,Z3137⟩⟩,⟨⟨(R Z931 u81 81),Z5217,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1605 96),(R Z6424 u19 19),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,Z7120,Z2346,Z2346⟩,⟨Z3451,Z7705,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z309,Z4742,Z309,Z309⟩,⟨(R u32 Z1203 32),Z5499,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1931,(R Z6780 u19 19),Z1931,Z1931⟩,⟨(R u116 Z2668 116),Z7304,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4876,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1372,Z6026,Z1372,Z1372⟩,⟨(R (R Z2133 u73 73) u97 97),Z6909,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2976,Z7433,Z2976,Z2976⟩⟩,⟨⟨Z705,Z5093,Z705,Z705⟩,⟨Z1508,Z6246,Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z7042,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3165,(R Z7577 u19 19),Z3165,Z3165⟩⟩,⟨⟨(R u116 Z1019 116),Z5259,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1649 96),Z6466,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z7157,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3540,Z7753,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z346,Z4762,Z346,Z346⟩,⟨(R u96 Z1244 96),Z5635,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,(R Z6806 u19 19),Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R (R Z7327 u19 19) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z580,Z4927,Z580,Z580⟩,⟨Z1407,Z6064,Z1407,Z1407⟩,⟨Z2158,Z6943,Z2158,Z2158⟩,⟨(R u123 Z3029 123),(R Z7469 u118 118),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z742,Z5133,Z742,Z742⟩,⟨(R u32 Z1530 32),Z6310,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2306,(R Z7069 u19 19),Z2306,Z2306⟩,⟨(R Z3234 u59 59),(R (R Z7613 u19 19) u118 118),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5290,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6566,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),(R Z7197 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3710,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1095,Z5304,Z1095,Z1095⟩,⟨(R (R Z1761 u66 66) u97 97),Z6618,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2431 112),Z7205,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z365,Z4769,Z365,Z365⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5666,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1977,(R (R Z6813 u19 19) u118 118),Z1977,Z1977⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7335,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z593,Z4941,Z593,Z593⟩,⟨(R u32 Z1424 32),(R Z6082 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2166,Z6949,Z2166,Z2166⟩,⟨(R u123 Z3038 123),Z7487,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z762,Z5143,Z762,Z762⟩,⟨(R u96 Z1546 96),Z6324,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z7079,Z2312,Z2312⟩,⟨(R u123 (R u119 Z3254 119) 123),(R Z7631 u19 19),(R u123 (R u119 Z3254 119) 123),(R u123 (R u119 Z3254 119) 123)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3827,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1126,Z5434,Z1126,Z1126⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨(R u112 Z2473 112),Z7231,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z404,Z4806,Z404,Z404⟩,⟨Z1317,Z5907,Z1317,Z1317⟩,⟨(R u48 Z2038 48),Z6845,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7378 u118 118),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5007,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1473,Z6142,Z1473,Z1473⟩,⟨Z2185,Z6974,Z2185,Z2185⟩,⟨Z3105,Z7512,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5184,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),(R Z6402 u19 19),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,(R (R Z7102 u19 19) u118 118),Z2335,Z2335⟩,⟨Z3393,(R Z7668 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3880,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1177,Z5469,Z1177,Z1177⟩,⟨Z1911,Z6763,Z1911,Z1911⟩,⟨(R u113 Z2515 113),(R Z7273 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4857,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1350,Z5985,Z1350,Z1350⟩,⟨(R u112 Z2076 112),Z6890,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2939 113),(R Z7415 u19 19),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z678,Z5067,Z678,Z678⟩,⟨Z1497,Z6194,Z1497,Z1497⟩,⟨(R Z2237 u99 99),Z7013,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3147,Z7549,Z3147,Z3147⟩⟩,⟨⟨(R u67 Z968 67),Z5233,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u32 Z1629 32),(R Z6440 u19 19),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z7129,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3458,Z7715,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4751,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1215 32),Z5540,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1943,(R Z6788 u118 118),Z1943,Z1943⟩,⟨(R u116 Z2673 116),Z7310,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u67 Z547 67),Z4897,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u123 Z1390 123),Z6042,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2139,Z6918,Z2139,Z2139⟩,⟨Z2987,Z7441,Z2987,Z2987⟩⟩,⟨⟨Z720,Z5103,Z720,Z720⟩,⟨Z1513,(R Z6274 u118 118),Z1513,Z1513⟩,⟨(R u112 Z2279 112),Z7052,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,(R Z7585 u19 19),Z3182,Z3182⟩⟩,⟨⟨Z1029,Z5264,Z1029,Z1029⟩,⟨(R u96 Z1654 96),Z6494,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R Z7175 u19 19),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3591,Z7800,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3724,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨(R u51 (R u35 Z1771 35) 51),(R Z6634 u118 118),(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,⟨(R u112 Z2435 112),Z7214,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z377,Z4776,Z377,Z377⟩,⟨Z1287,Z5730,Z1287,Z1287⟩,⟨(R u35 Z1995 35),Z6819,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u119 Z2815 119),Z7342,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z606,Z4957,Z606,Z606⟩,⟨(R u32 Z1432 32),Z6102,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,Z6956,Z2170,Z2170⟩,⟨(R u123 (R Z3049 u115 115) 123),(R Z7493 u19 19),(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z771,Z5147,Z771,Z771⟩,⟨(R u96 Z1556 96),(R Z6350 u19 19),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2317,Z7084,Z2317,Z2317⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7638 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3858,Z185,Z185⟩,⟨Z1138,Z5438,Z1138,Z1138⟩,⟨(R u116 Z1863 116),Z6738,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2477 112),Z7238,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z472,Z4810,Z472,Z472⟩,⟨Z1335,Z5958,Z1335,Z1335⟩,⟨(R u48 Z2047 48),Z6860,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7398 u19 19),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨Z1478,Z6170,Z1478,Z1478⟩,⟨Z2193,Z6981,Z2193,Z2193⟩,⟨Z3121,Z7519,Z3121,Z3121⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5197,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1582 32),(R Z6407 u19 19),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z7108,Z2339,Z2339⟩,⟨Z3399,(R Z7681 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3884,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u119 Z1187 119),Z5476,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6767,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7291,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z518,Z4868,Z518,Z518⟩,⟨Z1355,Z5997,Z1355,Z1355⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6900,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,(R Z7422 u19 19),Z2962,Z2962⟩⟩,⟨⟨Z692,Z5071,Z692,Z692⟩,⟨Z1501,Z6222,Z1501,Z1501⟩,⟨(R u48 Z2248 48),(R Z7028 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,Z7565,Z3154,Z3154⟩⟩,⟨⟨Z989,Z5241,Z989,Z989⟩,⟨(R u32 Z1642 32),(R Z6448 u19 19),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z7136,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3464,Z7731,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4755,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1229 96),Z5601,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1954,Z6795,Z1954,Z1954⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7317,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u67 Z558 67),Z4906,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1398,Z6048,Z1398,Z1398⟩,⟨Z2146,Z6929,Z2146,Z2146⟩,⟨Z2991,(R Z7448 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z735,Z5110,Z735,Z735⟩,⟨Z1517,(R Z6297 u19 19),Z1517,Z1517⟩,⟨(R u112 Z2286 112),Z7056,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u118 118),(R (R Z7592 u19 19) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1042,Z5269,Z1042,Z1042⟩,⟨(R u96 Z1658 96),Z6506,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z7187,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3616,Z7816,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3741,Z160,Z160⟩,⟨Z1108,Z5368,Z1108,Z1108⟩,⟨Z1818,(R Z6678 u118 118),Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R Z7219 u19 19),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z382,Z4790,Z382,Z382⟩,⟨(R (R Z1305 u73 73) u81 81),Z5743,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u119 Z2013 119),Z6826,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2822 119),(R Z7348 u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z614,Z4981,Z614,Z614⟩,⟨(R u96 Z1450 96),(R Z6118 u19 19),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2177,(R Z6961 u19 19),Z2177,Z2177⟩,⟨(R Z3075 u59 59),(R Z7500 u19 19),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z775,Z5160,Z775,Z775⟩,⟨(R u96 Z1560 96),Z6362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R Z7090 u118 118),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7645,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,⟨(R Z1145 u118 118),Z5442,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1873,Z6745,Z1873,Z1873⟩,⟨(R u112 Z2481 112),Z7245,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4817,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1339,Z5970,Z1339,Z1339⟩,⟨(R u112 Z2061 112),Z6868,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z7403,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5058,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1482,(R Z6181 u19 19),Z1482,Z1482⟩,⟨(R Z2212 u59 59),(R Z6987 u118 118),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3132,(R Z7526 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z922,Z5211,Z922,Z922⟩,⟨(R u96 Z1602 96),(R Z6421 u19 19),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,Z7115,Z2343,Z2343⟩,⟨Z3436,(R Z7692 u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4734,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u119 Z1192 119),Z5491,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1928,Z6776,Z1928,Z1928⟩,⟨(R u116 Z2665 116),Z7297,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4873,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1359,Z6017,Z1359,Z1359⟩,⟨Z2115,Z6905,Z2115,Z2115⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7427,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z702,Z5089,Z702,Z702⟩,⟨Z1505,(R Z6242 u19 19),Z1505,Z1505⟩,⟨(R u48 Z2255 48),Z7039,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7571 u19 19),Z3158,Z3158⟩⟩,⟨⟨(R Z1015 u52 52),Z5253,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1646 96),Z6462,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z7151,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3512,Z7747,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4759,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1238 96),Z5614,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1963,(R Z6801 u118 118),Z1963,Z1963⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7322 u19 19),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z568,Z4921,Z568,Z568⟩,⟨(R u123 Z1404 123),Z6058,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2154,Z6935,Z2154,Z2154⟩,⟨Z2997,(R Z7463 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z739,Z5124,Z739,Z739⟩,⟨(R u32 Z1521 32),Z6302,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2301,(R Z7063 u118 118),Z2301,Z2301⟩,⟨(R Z3210 u118 118),(R (R Z7607 u19 19) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5280,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z6542,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2408 48),Z7191,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3620,(R Z7847 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3761,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1115,Z5423,Z1115,Z1115⟩,⟨(R u35 Z1825 35),Z6720,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u48 Z2462 48),(R Z7226 u19 19),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z395,Z4802,Z395,Z395⟩,⟨Z1312,Z5809,Z1312,Z1312⟩,⟨(R Z2025 u99 99),Z6832,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 Z2833 119),Z7361,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z621,Z4988,Z621,Z621⟩,⟨(R u96 Z1458 96),Z6126,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2181,(R Z6968 u19 19),Z2181,Z2181⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7505,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5175,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),Z6374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2331,(R Z7096 u19 19),Z2331,Z2331⟩,⟨Z3335,Z7660,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1151,Z5460,Z1151,Z1151⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6752,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2485 112),Z7265,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z501,Z4836,Z501,Z501⟩,⟨Z1343,(R Z5979 u19 19),Z1343,Z1343⟩,⟨(R u112 Z2070 112),Z6886,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7410,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5063,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1486,Z6185,Z1486,Z1486⟩,⟨(R u123 Z2227 123),(R Z6996 u118 118),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3139,(R Z7541 u118 118),Z3139,Z3139⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5224,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1606 96),(R (R Z6429 u19 19) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,Z7121,Z2347,Z2347⟩,⟨Z3452,(R Z7707 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z310,Z4743,Z310,Z310⟩,⟨(R u32 Z1206 32),Z5503,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1933,Z6781,Z1933,Z1933⟩,⟨(R u116 Z2669 116),Z7306,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u67 Z543 67),Z4881,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R Z1383 u59 59),Z6030,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6910,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2978,Z7434,Z2978,Z2978⟩⟩,⟨⟨Z706,Z5094,Z706,Z706⟩,⟨Z1509,Z6250,Z1509,Z1509⟩,⟨(R u112 Z2269 112),Z7043,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3166,(R Z7578 u19 19),Z3166,Z3166⟩⟩,⟨⟨(R u116 Z1022 116),Z5260,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1650 96),Z6467,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R Z7164 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3543,(R Z7760 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4763,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1245 96),Z5636,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1973 u118 118),(R Z6807 u19 19),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2726 113),(R Z7329 u19 19),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z581,Z4928,Z581,Z581⟩,⟨(R u32 Z1414 32),Z6070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2159,Z6945,Z2159,Z2159⟩,⟨(R u123 Z3031 123),Z7471,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z747,Z5139,Z747,Z747⟩,⟨(R u32 Z1531 32),Z6318,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2307,Z7070,Z2307,Z2307⟩,⟨(R Z3235 u55 55),(R Z7615 u19 19),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z1090 u81 81),Z5293,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1749,Z6567,Z1749,Z1749⟩,⟨(R Z2427 u175 175),Z7199,(R Z2427 u175 175),(R Z2427 u175 175)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3715,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1096,Z5305,Z1096,Z1096⟩,⟨(R (R Z1762 u66 66) u97 97),Z6619,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),Z7207,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z366,Z4773,Z366,Z366⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5712,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1984 35),(R Z6815 u19 19),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7336,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z594,Z4947,Z594,Z594⟩,⟨(R u32 Z1425 32),(R Z6083 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6951,Z2167,Z2167⟩,⟨(R u123 Z3044 123),(R Z7489 u19 19),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z763,Z5144,Z763,Z763⟩,⟨(R u96 Z1547 96),(R Z6330 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z7081,Z2313,Z2313⟩,⟨(R u123 (R u119 Z3255 119) 123),Z7633,(R u123 (R u119 Z3255 119) 123),(R u123 (R u119 Z3255 119) 123)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3829,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1127,Z5435,Z1127,Z1127⟩,⟨(R u116 Z1858 116),(R Z6735 u19 19),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2474 112),(R Z7233 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z405,Z4807,Z405,Z405⟩,⟨Z1323,Z5915,Z1323,Z1323⟩,⟨(R u48 Z2039 48),Z6847,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7389 u118 118),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5015,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1474,(R Z6150 u118 118),Z1474,Z1474⟩,⟨Z2186,Z6975,Z2186,Z2186⟩,⟨Z3108,Z7514,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5185,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),(R Z6404 u19 19),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2336,(R Z7104 u19 19),Z2336,Z2336⟩,⟨Z3394,Z7670,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R u119 Z1178 119),Z5470,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1918 u97 97),Z6764,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7275,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4858,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1351,Z5986,Z1351,Z1351⟩,⟨Z2079,Z6891,Z2079,Z2079⟩,⟨Z2946,(R Z7416 u19 19),Z2946,Z2946⟩⟩,⟨⟨Z679,Z5068,Z679,Z679⟩,⟨Z1498,Z6202,Z1498,Z1498⟩,⟨Z2242,Z7015,Z2242,Z2242⟩,⟨Z3151,Z7551,Z3151,Z3151⟩⟩,⟨⟨(R u67 Z970 67),Z5236,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u32 Z1636 32),(R Z6445 u19 19),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),Z7130,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,Z7717,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4752,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1218 32),Z5541,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1946,Z6790,Z1946,Z1946⟩,⟨(R u116 Z2674 116),Z7312,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u67 Z555 67),Z4903,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u123 Z1395 123),Z6045,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2141,(R Z6919 u19 19),Z2141,Z2141⟩,⟨Z2988,Z7443,Z2988,Z2988⟩⟩,⟨⟨Z721,Z5104,Z721,Z721⟩,⟨Z1514,Z6282,Z1514,Z1514⟩,⟨(R u112 Z2280 112),Z7053,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,(R Z7587 u19 19),Z3184,Z3184⟩⟩,⟨⟨(R u116 Z1030 116),Z5265,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1655 96),Z6501,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z7176,Z2401,Z2401⟩,⟨Z3596,Z7802,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1102,Z5312,Z1102,Z1102⟩,⟨(R u51 (R u35 Z1773 35) 51),(R Z6635 u118 118),(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,⟨(R u112 Z2436 112),(R Z7215 u19 19),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z378,Z4777,Z378,Z378⟩,⟨(R (R Z1301 u73 73) u81 81),Z5733,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2001 u55 55),Z6821,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2816 119),Z7343,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z607,Z4959,Z607,Z607⟩,⟨(R u96 Z1440 96),Z6106,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2171,Z6958,Z2171,Z2171⟩,⟨(R u123 (R Z3050 u115 115) 123),(R Z7494 u19 19),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z772,Z5148,Z772,Z772⟩,⟨(R u96 Z1557 96),Z6354,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,Z7085,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7640,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1142,Z5439,Z1142,Z1142⟩,⟨(R u116 Z1864 116),Z6740,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),Z7240,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z475,Z4811,Z475,Z475⟩,⟨Z1336,Z5962,Z1336,Z1336⟩,⟨(R u48 Z2048 48),Z6862,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7399,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z648,Z5039,Z648,Z648⟩,⟨Z1479,Z6174,Z1479,Z1479⟩,⟨Z2202,Z6982,Z2202,Z2202⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7521,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5203,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1599 96),(R Z6408 u19 19),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z7110,Z2340,Z2340⟩,⟨Z3432,Z7686,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3885,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1188,Z5479,Z1188,Z1188⟩,⟨(R (R Z1923 u69 69) u97 97),Z6768,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2556 113),(R Z7294 u19 19),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z519,Z4869,Z519,Z519⟩,⟨Z1356,Z5998,Z1356,Z1356⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6902,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2965,Z7423,Z2965,Z2965⟩⟩,⟨⟨Z694,Z5072,Z694,Z694⟩,⟨Z1502,Z6230,Z1502,Z1502⟩,⟨(R u48 Z2249 48),(R Z7030 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,(R Z7567 u19 19),Z3155,Z3155⟩⟩,⟨⟨Z1001,Z5242,Z1001,Z1001⟩,⟨(R u96 Z1643 96),Z6450,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z7145,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3465,Z7741,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z334,Z4756,Z334,Z334⟩,⟨(R u96 Z1232 96),Z5603,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1955,Z6796,Z1955,Z1955⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7319,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R Z561 u73 73),Z4910,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u123 Z1399 123),(R Z6050 u19 19),(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2150,Z6932,Z2150,Z2150⟩,⟨Z2993,Z7450,Z2993,Z2993⟩⟩,⟨⟨Z736,Z5116,Z736,Z736⟩,⟨Z1518,(R Z6298 u19 19),Z1518,Z1518⟩,⟨(R u112 Z2287 112),Z7057,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u118 118),(R Z7594 u19 19),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1044,Z5271,Z1044,Z1044⟩,⟨Z1712,Z6529,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z7188,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3617,(R Z7824 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z1112,Z5388,Z1112,Z1112⟩,⟨(R u35 Z1819 35),(R Z6686 u118 118),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2458 48),(R Z7220 u19 19),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z383,Z4799,Z383,Z383⟩,⟨(R (R Z1306 u73 73) u81 81),Z5744,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u119 Z2017 119),Z6828,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2823 119),Z7350,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z616,Z4983,Z616,Z616⟩,⟨(R u96 Z1451 96),(R Z6120 u19 19),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2178,(R Z6963 u19 19),Z2178,Z2178⟩,⟨(R (R Z3077 u52 52) u59 59),Z7501,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z777,Z5163,Z777,Z777⟩,⟨(R u96 Z1561 96),Z6363,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2328,Z7092,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7647 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,⟨(R Z1146 u118 118),Z5454,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6747,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2482 112),Z7247,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4828,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1340,Z5974,Z1340,Z1340⟩,⟨(R u112 Z2064 112),(R Z6875 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z7404,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5059,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1483,(R Z6182 u19 19),Z1483,Z1483⟩,⟨(R u123 Z2218 123),Z6989,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3133,Z7528,Z3133,Z3133⟩⟩,⟨⟨Z927,Z5213,Z927,Z927⟩,⟨(R u96 Z1603 96),(R Z6422 u19 19),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,Z7117,Z2344,Z2344⟩,⟨Z3437,Z7694,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z300,Z4736,Z300,Z300⟩,⟨(R u119 Z1194 119),Z5492,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1929,Z6778,Z1929,Z1929⟩,⟨(R u116 Z2666 116),Z7299,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4874,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1360,Z6018,Z1360,Z1360⟩,⟨(R Z2130 u97 97),Z6906,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7429 u118 118),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z703,Z5091,Z703,Z703⟩,⟨Z1506,(R Z6244 u19 19),Z1506,Z1506⟩,⟨(R u48 Z2259 48),(R Z7040 u19 19),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R (R Z7573 u19 19) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z1016,Z5256,Z1016,Z1016⟩,⟨(R u96 Z1647 96),Z6463,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R Z7153 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3514,(R Z7749 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4760,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1241 96),Z5618,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1968,Z6803,Z1968,Z1968⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7324 u19 19),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z569,Z4924,Z569,Z569⟩,⟨(R u123 Z1405 123),Z6062,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2155,Z6938,Z2155,Z2155⟩,⟨(R u123 Z3026 123),Z7465,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z740,Z5125,Z740,Z740⟩,⟨(R u32 Z1522 32),Z6303,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2302,Z7065,Z2302,Z2302⟩,⟨Z3211,(R Z7609 u19 19),Z3211,Z3211⟩⟩,⟨⟨Z1070,Z5283,Z1070,Z1070⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6550 u118 118),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),Z7194,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3762,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1119,Z5431,Z1119,Z1119⟩,⟨(R u35 Z1827 35),(R Z6726 u118 118),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u48 Z2466 48),Z7227,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z400,Z4803,Z400,Z400⟩,⟨Z1314,Z5879,Z1314,Z1314⟩,⟨Z2030,(R Z6834 u118 118),Z2030,Z2030⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7372 u118 118),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z622,Z4989,Z622,Z622⟩,⟨Z1463,Z6127,Z1463,Z1463⟩,⟨Z2182,(R Z6970 u19 19),Z2182,Z2182⟩,⟨(R u123 (R u116 Z3087 116) 123),(R Z7507 u118 118),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5176,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),(R Z6382 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,(R Z7097 u19 19),Z2332,Z2332⟩,⟨Z3337,(R Z7662 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3877,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1162,Z5464,Z1162,Z1162⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6753,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),(R Z7267 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z504,Z4840,Z504,Z504⟩,⟨Z1347,(R Z5980 u19 19),Z1347,Z1347⟩,⟨(R u112 Z2071 112),Z6887,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R Z7411 u19 19),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨Z1488,Z6186,Z1488,Z1488⟩,⟨Z2228,Z6998,Z2228,Z2228⟩,⟨Z3141,Z7543,Z3141,Z3141⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5225,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),(R (R Z6431 u19 19) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,(R Z7123 u118 118),Z2348,Z2348⟩,⟨Z3454,Z7709,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z320,Z4744,Z320,Z320⟩,⟨(R u32 Z1209 32),Z5506,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1934,Z6782,Z1934,Z1934⟩,⟨(R u116 Z2670 116),(R Z7307 u19 19),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z544,Z4887,Z544,Z544⟩,⟨(R (R Z1385 u19 19) u59 59),Z6034,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6912 u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2979,Z7436,Z2979,Z2979⟩⟩,⟨⟨Z714,Z5095,Z714,Z714⟩,⟨Z1510,Z6254,Z1510,Z1510⟩,⟨(R u112 Z2273 112),Z7046,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3167,(R Z7580 u19 19),Z3167,Z3167⟩⟩,⟨⟨(R u116 Z1024 116),Z5261,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1651 96),(R Z6474 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R Z7166 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3572,(R Z7762 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z353,Z4765,Z353,Z353⟩,⟨(R u96 Z1247 96),Z5637,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1974 u118 118),(R Z6808 u19 19),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2748,(R Z7331 u19 19),Z2748,Z2748⟩⟩,⟨⟨Z588,Z4929,Z588,Z588⟩,⟨(R u32 Z1418 32),Z6074,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2162,(R Z6946 u19 19),Z2162,Z2162⟩,⟨(R u123 Z3032 123),Z7473,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z748,Z5140,Z748,Z748⟩,⟨(R u32 Z1532 32),Z6321,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z7071,Z2308,Z2308⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7617 u19 19),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5298,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1755,Z6602,Z1755,Z1755⟩,⟨(R u112 Z2428 112),Z7201,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3679⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40028 ok40028)
