import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s19971 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 738678858701897736) (lf 1155209) (lf 1155209)) (node (lf 3959857203) (lf 8707773006888699510796) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287955624935450) (lf 1062977062656868402) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3514795)) (node (node (lf 79724190736521) (lf 1157552657650221078) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 693635709294297108) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 6862891440528599253016)) (node (node (lf 51129237069837) (lf 630578717978099720) (lf 51129237069837) (lf 51129237069837)) (node (lf 8560262142083443769540) (lf 8707773012386257649686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9372026984762365821102) (lf 8043699236229295472668)) (node (node (lf 101716168335497) (lf 8560172030501967134728) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436416017) (lf 8560181053094384680996) (lf 5436416017) (lf 5436416017)) (lf 2089199) (lf 7527055302971760164908))) (node (node (node (lf 39585103085577) (lf 747686058225090572) (lf 39585103085577) (lf 39585103085577)) (node (lf 12416639143) (lf 8707538820807587446798) (lf 12416639143) (lf 12416639143)) (node (lf 8389369885) (lf 8781695123058330501190) (lf 8389369885) (lf 8389369885)) (lf 3375485)) (node (node (lf 954862087519273109) (lf 1157536165915082788) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564857) (lf 891794094777843732) (lf 1564857) (lf 1564857)) (lf 136904835670185) (lf 7896107267041817853976)) (node (node (lf 86441664369572614550765582) (lf 6124985639985762959368) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128657491853515) (lf 7453232287984164061210) (lf 128657491853515) (lf 128657491853515)) (lf 3031090) (lf 9297933719155262193694)) (node (node (lf 33538124898341) (lf 7453124193896525578252) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972254741) (lf 1044926379994791974) (lf 48933972254741) (lf 48933972254741)) (lf 3383707) (lf 8043618181331607306286))) (node (node (node (lf 41783321034765) (lf 88520215838734) (lf 41783321034765) (lf 41783321034765)) (node (lf 12416524441) (lf 882783596853936142) (lf 12416524441) (lf 12416524441)) (lf 14967070879) (lf 6862891436130552741904)) (node (node (lf 117659959279767) (lf 127554154201130) (lf 117659959279767) (lf 117659959279767)) (node (lf 5100863557) (lf 8781713109969049321492) (lf 5100863557) (lf 5100863557)) (lf 68726792233005) (lf 8855148809891132719132)) (node (node (lf 28590255439909) (lf 693629112761401352) (lf 28590255439909) (lf 28590255439909)) (node (lf 8117504253868195217548) (lf 1071941381091901466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114652855) (lf 7527109338470707314718)) (node (node (lf 8707709976289488437388) (lf 7453178237092054122508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1540282755513507862) (lf 108856349179946) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3522845) (lf 8043699252721969889338))) (node (node (node (lf 42884040622095) (lf 88520618491924) (lf 42884040622095) (lf 42884040622095)) (node (lf 4094074909) (lf 8781532962685419290638) (lf 4094074909) (lf 4094074909)) (lf 2105565) (lf 7527046280379342618640)) (node (node (lf 50031738724379) (lf 1157554859760517188) (lf 50031738724379) (lf 50031738724379)) (node (lf 126458200178887) (lf 909809593067323414) (lf 126458200178887) (lf 126458200178887)) (lf 69276749652046) (lf 8043591149838238384156)) (node (node (lf 126455515512999) (lf 8781397851398063046664) (lf 126455515512999) (lf 126455515512999)) (node (lf 131405532717255) (lf 7305658340891777351716) (lf 131405532717255) (lf 131405532717255)) (lf 17114685627) (lf 8043744273325080887326)) (node (node (lf 1071961176731410574) (lf 1062926485121482764) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5973401625) (lf 1071967769371164714) (lf 5973401625) (lf 5973401625)) (lf 3506497) (lf 9372026965513663807564)))) (node (node (node (node (lf 1220749) (lf 1157532865501102088) (lf 1220749) (lf 1220749)) (node (lf 33538661834789) (lf 5682263785514463297550) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794251) (lf 8560181070686570725444) (lf 1794251) (lf 1794251)) (lf 3457393)) (node (node (lf 1220629) (lf 738678859909857306) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 8781343814799604269076) (lf 12819325111) (lf 12819325111)) (lf 1908841) (lf 6420178589958019465240)) (node (node (lf 85837127663781805736230924) (lf 8781280757807751200776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8560262142083443753096) (lf 6125057707475405668378) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129856946281) (lf 9150566931048665137180)) (node (node (lf 6789194545579406164104) (lf 8560181037701221892104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948559) (lf 8707773020082839044132) (lf 16174948559) (lf 16174948559)) (lf 1056893) (lf 7527172396562072010796))) (node (node (node (lf 13490266249) (lf 891801246301208588) (lf 13490266249) (lf 13490266249)) (node (lf 3825655833) (lf 8559982882616152113166) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 8781713139655863271498) (lf 14832804045) (lf 14832804045)) (lf 3473789)) (node (node (lf 47832447000599) (lf 91270269976614) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548449) (lf 7453367392674450538516) (lf 1548449) (lf 1548449)) (lf 1117020816129196200) (lf 9372026936926361485336)) (node (node (lf 8191210140627843104910) (lf 7453151213295266594824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 51132458688581) (lf 84665751126042) (lf 51132458688581) (lf 51132458688581)) (lf 16980287669) (lf 8043564129339985739806)) (node (node (lf 59926403915789) (lf 6051198665889813790732) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368581) (lf 7453367402570055188518) (lf 14564368581) (lf 14564368581)) (lf 3490065) (lf 9371765743541136310324))) (node (node (node (lf 13758505101) (lf 882783600947789838) (lf 13758505101) (lf 13758505101)) (node (lf 33539064487963) (lf 1062927584633110542) (lf 33539064487963) (lf 33539064487963)) (lf 778329) (lf 6346391609265000529936)) (node (node (lf 31337759301641) (lf 130852689133610) (lf 31337759301641) (lf 31337759301641)) (node (lf 14295834821) (lf 6125057705276382412822) (lf 14295834821) (lf 14295834821)) (lf 68177036410924) (lf 6862945485923151052828)) (node (node (lf 99517413531813) (lf 8559982879317617229832) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898083468) (lf 8707745992987516633114) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136354878636214) (lf 8043618172535514284062)) (node (node (lf 25841409253391) (lf 7453223273088327909388) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384967) (lf 130849266090026) (lf 14564384967) (lf 14564384967)) (lf 3424553) (lf 9298140900131284402234))) (node (node (node (lf 113261375783055) (lf 1044923634168954900) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107741) (lf 8560199055398266290190) (lf 8389107741) (lf 8389107741)) (lf 1777825) (lf 7527055287578597376016)) (node (node (lf 49481915793435) (lf 1157552660871446598) (lf 49481915793435) (lf 49481915793435)) (node (lf 57729259987013) (lf 1044917583901769750) (lf 57729259987013) (lf 57729259987013)) (lf 69276682272814) (lf 9371765730346996776988)) (node (node (lf 31338833174565) (lf 909801896485928968) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 891802890870800420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 138554170359994) (lf 9371927861033094037534)) (node (node (lf 3288702993) (lf 909804095509250060) (lf 3288702993) (lf 3288702993)) (node (lf 8120901705) (lf 891820483057057842) (lf 8120901705) (lf 8120901705)) (lf 3490125) (lf 9372026971011221946454)))) (node (node (node (node (lf 1613973) (lf 1071931486762811400) (lf 1613973) (lf 1613973)) (node (lf 12685058213) (lf 7305577264003856629774) (lf 12685058213) (lf 12685058213)) (node (lf 6241869909) (lf 8707773037675025088580) (lf 6241869909) (lf 6241869909)) (lf 3473779)) (node (node (lf 46732801187861) (lf 882794047985975322) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 7305658332095684329492) (lf 12819292319) (lf 12819292319)) (lf 66527500509225) (lf 7379454317788934766616)) (node (node (lf 17044242358287) (lf 639585917232857096) (lf 17044242358287) (lf 17044242358287)) (node (lf 5235114059) (lf 7453223280784909303834) (lf 5235114059) (lf 5235114059)) (lf 111225898279995991998988336) (lf 6862945487022662680606)) (node (node (lf 8560118009301034123400) (lf 8707773004689676255240) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027399313) (lf 891803990382428198) (lf 14027399313) (lf 14027399313)) (lf 2105597) (lf 9371846803936382615596))) (node (node (node (lf 110512261243017) (lf 1062938032141598732) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 7453223274187839537166) (lf 3825541145) (lf 3825541145)) (lf 6376087639) (lf 3383707)) (node (node (lf 47282624118807) (lf 909818394999078950) (lf 47282624118807) (lf 47282624118807)) (node (lf 2105529) (lf 7453376399873705295892) (lf 2105529) (lf 2105529)) (lf 15906726091) (lf 6715326497336932417564)) (node (node (lf 270361) (lf 675614714251886600) (lf 270361) (lf 270361)) (node (lf 59929625468997) (lf 1044919782924959770) (lf 59929625468997) (lf 59929625468997)) (lf 16913170612) (lf 9371729702649489375262)) (node (node (lf 130304007577765) (lf 7453151215494289850380) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810645) (lf 7453376409769309945894) (lf 1810645) (lf 1810645)) (lf 3473689) (lf 8043618185729653817398))) (node (node (node (lf 13758734477) (lf 1062938032275816462) (lf 13758734477) (lf 13758734477)) (node (lf 11584834534455804051482) (lf 909805195020877838) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1056857) (lf 8043492064049366286352)) (node (node (lf 84122774184073) (lf 141303082745906) (lf 84122774184073) (lf 84122774184073)) (node (lf 47834058006599) (lf 747680004334469142) (lf 47834058006599) (lf 47834058006599)) (lf 1135039063399415980) (lf 7527046286976412385308)) (node (node (lf 30239724216359) (lf 7453223270889304653832) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104534087) (lf 8707755000186771390490) (lf 52232104534087) (lf 52232104534087)) (lf 13872528070709319761976) (lf 9371783745845017919518)) (node (node (lf 61026049777679) (lf 7453232280287582666764) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761479) (lf 1062957271447273514) (lf 1761479) (lf 1761479)) (lf 3408175) (lf 9298077857433082495048))) (node (node (node (lf 9346855575561) (lf 747686058896179222) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 8781695092272004923406) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 8043618164838932889616)) (node (node (lf 981886983952629915) (lf 1157552661139882058) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99135754527527676485877768) (lf 8560172038198548529174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735727) (lf 7896044218846057807900)) (node (node (lf 57727112241161) (lf 882780298319118344) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 891802890870865956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14020102025498287898684) (lf 9371765736944066543656)) (node (node (lf 7583703057) (lf 7305793435686459179020) (lf 7583703057) (lf 7583703057)) (node (lf 14564384969) (lf 1071964470836232242) (lf 14564384969) (lf 14564384969)) (lf 3424599) (lf 88520216551438)))) (node (node (node (node (lf 22541666230281) (lf 1157507577001721868) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796967) (lf 675618012786769934) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 8781713136357328388164) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 14295441557) (lf 1071945232335880218) (lf 14295441557) (lf 14295441557)) (node (lf 516153) (lf 891794094777778196) (lf 516153) (lf 516153)) (lf 128108608430249) (lf 9371765728147973521432)) (node (node (lf 52228882915343) (lf 8559928836122088685576) (lf 52228882915343) (lf 52228882915343)) (node (lf 129207314784459) (lf 747682203357724698) (lf 129207314784459) (lf 129207314784459)) (lf 9445818464107210014896) (lf 6641602572536254922782)) (node (node (lf 3087368235) (lf 5534662810227242549260) (lf 3087368235) (lf 3087368235)) (node (lf 1753300) (lf 1071947978161602598) (lf 1753300) (lf 1753300)) (lf 3449251) (lf 9298086849239174463532))) (node (node (node (lf 42333143965709) (lf 725162012908371982) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 7453232281387094294542) (lf 12416639145) (lf 12416639145)) (lf 8523604055) (lf 7379382255796850196496)) (node (node (lf 100066162573463) (lf 1071947981584711718) (lf 100066162573463) (lf 100066162573463)) (node (lf 9445588753034933305504) (lf 8560199058696801173524) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1941613) (lf 7600770212876601507868)) (node (node (lf 1319065) (lf 8781325793804024987656) (lf 1319065) (lf 1319065)) (node (lf 112713566560397) (lf 891797393312727066) (lf 112713566560397) (lf 112713566560397)) (lf 17114800311) (lf 6863008537417445982238)) (node (node (lf 1062952877965025444) (lf 7305586270103599759372) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1745045) (lf 8781559997477323096102) (lf 1745045) (lf 1745045)) (lf 3391773) (lf 9371900852629469298742))) (node (node (node (lf 25840603766799) (lf 738678859507204116) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 7305793436785970806798) (lf 4094124085) (lf 4094124085)) (lf 1827025) (lf 7379454313390888255504)) (node (node (lf 7969822190145161560200) (lf 909834887673495620) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5772001351) (lf 8781397859094644441110) (lf 5772001351) (lf 5772001351)) (lf 69826572574799) (lf 7527055294175667142684)) (node (node (lf 3624255527) (lf 7231871349203642138632) (lf 3624255527) (lf 3624255527)) (node (lf 61029271330887) (lf 8781695098869074690074) (lf 61029271330887) (lf 61029271330887)) (lf 17114833131) (lf 8043708244528061857822)) (node (node (lf 105015105872015) (lf 882782497342308364) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430036119) (lf 1062958370958917674) (lf 14430036119) (lf 14430036119)) (lf 3375425) (lf 9298239987019668127816))) (node (node (node (lf 44531361898505) (lf 909809593067249686) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341815) (lf 7305586274501646270484) (lf 4228341815) (lf 4228341815)) (lf 15638257863) (lf 7600977371862391160848)) (node (node (lf 15944730714125) (lf 1157554862176436328) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502125705) (lf 8560181045397803286550) (lf 119310502125705) (lf 119310502125705)) (lf 140203773452463) (lf 9297996768450533867548)) (node (node (lf 92919941079177) (lf 1062924286098292744) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448841) (lf 7453367401470543560740) (lf 5436448841) (lf 5436448841)) (lf 1720445434923434078) (lf 9371846801737359360040)) (node (node (lf 11879686313) (lf 7453376395475658784780) (lf 11879686313) (lf 11879686313)) (node (lf 16711884953) (lf 1071965570347876402) (lf 16711884953) (lf 16711884953)) (lf 3375457) (lf 725156514947497992))))) (node (node (node (node (node (lf 1220745) (lf 88519813185544) (lf 1220745) (lf 1220745)) (node (lf 3959873587) (lf 8781559983183671934988) (lf 3959873587) (lf 3959873587)) (node (lf 14832853195) (lf 1071984262045827122) (lf 14832853195) (lf 14832853195)) (lf 3539297)) (node (node (lf 97316511015053) (lf 1062938032812687382) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341879) (lf 7231817312605183361044) (lf 8523341879) (lf 8523341879)) (lf 1892551) (lf 7379400274593406222360)) (node (node (lf 85837127537679366701088780) (lf 7305541231908302716936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7969930299079227113608) (lf 8781559988681230073878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9372026984762097385646) (lf 9371864809538799108124)) (node (node (lf 128105521160359) (lf 8707745983091911983112) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965201) (lf 8707755005684329529380) (lf 7583965201) (lf 7583965201)) (lf 2089151) (lf 9371765739143089799212))) (node (node (node (lf 39585103151113) (lf 88520081621004) (lf 39585103151113) (lf 39585103151113)) (node (lf 12819292327) (lf 8781325797102559870990) (lf 12819292327) (lf 12819292327)) (node (lf 14832853205) (lf 8781713137456840015942) (lf 14832853205) (lf 14832853205)) (lf 3391869)) (node (node (lf 1237015) (lf 1044925284308811812) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 909808493555761172) (lf 1564833) (lf 1564833)) (lf 1117024664621465800) (lf 8043681219631762702360)) (node (node (lf 87421577519247) (lf 666607514460258312) (lf 87421577519247) (lf 87421577519247)) (node (lf 128657491869899) (lf 8560036932408750424090) (lf 128657491869899) (lf 128657491869899)) (lf 16980582613) (lf 9371720695450234617886)) (node (node (lf 24741897609229) (lf 8559928838321111941132) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 1062940778772709414) (lf 51132995510293) (lf 51132995510293)) (lf 3408145) (lf 9371864819434403758126))) (node (node (node (lf 41784394776589) (lf 88520215904270) (lf 41784394776589) (lf 41784394776589)) (node (lf 16711622809) (lf 891790796242894862) (lf 16711622809) (lf 16711622809)) (lf 14967038159) (lf 7379400270195359711248)) (node (node (lf 1253401) (lf 141302814277674) (lf 1253401) (lf 1253401)) (node (lf 5637734469) (lf 7305604289999667413014) (lf 5637734469) (lf 5637734469)) (lf 68177238007884) (lf 9150296715071022415900)) (node (node (lf 2953117733) (lf 7231817306008113594376) (lf 2953117733) (lf 2953117733)) (node (lf 8707800064226900869260) (lf 7305793443383040573466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114521783) (lf 7600896314765679738910)) (node (node (lf 1433647) (lf 8707556834106585333772) (lf 1433647) (lf 1433647)) (node (lf 14564384967) (lf 111055640870954) (lf 14564384967) (lf 14564384967)) (lf 3359007) (lf 8043735281518988918842))) (node (node (node (lf 42884040736783) (lf 882794047583322132) (lf 42884040736783) (lf 42884040736783)) (node (lf 8389107765) (lf 7453376396575170412558) (lf 8389107765) (lf 8389107765)) (lf 1810593) (lf 7600833256674315042832)) (node (node (lf 50031738740763) (lf 1071964470836232225) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646665) (lf 1071939182068580374) (lf 1646665) (lf 1646665)) (lf 69276749652014) (lf 6863008536317934354460)) (node (node (lf 126456052383911) (lf 74770146476040) (lf 126456052383911) (lf 126456052383911)) (node (lf 113813078204559) (lf 7453232293481722200100) (lf 113813078204559) (lf 113813078204559)) (lf 139654890078426) (lf 8855419026968287068190)) (node (node (lf 8781505959783715618958) (lf 1071933684510441484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973385289) (lf 1062977062656868394) (lf 5973385289) (lf 5973385289)) (lf 3522881) (lf 9372062994310682837068)))) (node (node (node (node (lf 1351821) (lf 1157533965012746248) (lf 1351821) (lf 1351821)) (node (lf 29140480991253) (lf 666610812995141646) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698504347) (lf 8707755023276515573828) (lf 14698504347) (lf 14698504347)) (lf 3482023)) (node (node (lf 29139004497941) (lf 747686059164614682) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 7453223277486374420500) (lf 12819325087) (lf 12819325087)) (lf 66528037642313) (lf 6862900447727854010392)) (node (node (lf 8117414157133615939732) (lf 5460875831733246869512) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 738675004102967322) (lf 1663051) (lf 1663051)) (lf 62129856946257) (lf 9298140883638609985564)) (node (node (lf 8560118009301034123428) (lf 8707754990291166740488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948557) (lf 8781559996377811468324) (lf 16174948557) (lf 16174948557)) (lf 1056889) (lf 8855337969871575646252))) (node (node (node (lf 92919001391241) (lf 909815644810723340) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 8707556835206096961550) (lf 8120639543) (lf 8120639543)) (node (lf 14832803997) (lf 8781713156148537688168) (lf 14832803997) (lf 14832803997)) (lf 3506557)) (node (node (lf 47832447049751) (lf 141298384584742) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105533) (lf 8560172037099036901396) (lf 2105533) (lf 2105533)) (lf 1117024664621220008) (lf 6346391615862070296604)) (node (node (lf 1318945) (lf 8559955857719852957704) (lf 1318945) (lf 1318945)) (node (lf 59928551710789) (lf 882790193923702810) (lf 59928551710789) (lf 59928551710789)) (lf 16913465556) (lf 8855220868584682405918)) (node (node (lf 59927477723149) (lf 666609713483513868) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777877) (lf 8560172046994641551398) (lf 1777877) (lf 1777877)) (lf 3522833) (lf 8043618184630142189620))) (node (node (node (lf 95118293082253) (lf 891801246435426318) (lf 95118293082253) (lf 95118293082253)) (node (lf 33539064422427) (lf 1071934784022069262) (lf 33539064422427) (lf 33539064422427)) (lf 778321) (lf 6862900443329807499280)) (node (node (lf 84628054252200188107210772) (lf 107756703334433) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14295867589) (lf 7305649325995941199894) (lf 14295867589) (lf 14295867589)) (lf 132507057873069) (lf 7379454319987958022172)) (node (node (lf 12148088997) (lf 8707556831907562078216) (lf 12148088997) (lf 12148088997)) (node (lf 1695823) (lf 8781532969282489057306) (lf 1695823) (lf 1695823)) (lf 139653413519542) (lf 8855274911780210950174)) (node (node (lf 61026049810471) (lf 8781388846397831544844) (lf 61026049810471) (lf 61026049810471)) (node (lf 14967038151) (lf 891820483057057834) (lf 14967038151) (lf 14967038151)) (lf 3457321) (lf 9371927876426256826426))) (node (node (node (lf 927837191354318991) (lf 1157552657516003348) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 8707773007988211138574) (lf 12685107373) (lf 12685107373)) (lf 2105553) (lf 7600842263873569800208)) (node (node (lf 49481915809819) (lf 1157554859894734918) (lf 49481915809819) (lf 49481915809819)) (node (lf 40136939708425) (lf 1071939182068645910) (lf 40136939708425) (lf 40136939708425)) (lf 132507192090799) (lf 7379535384781250838556)) (node (node (lf 22542605918217) (lf 1044909887320309768) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 909817289648717860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139653681987770) (lf 9298239963929923944478)) (node (node (lf 7583703085) (lf 1044912086343630860) (lf 7583703085) (lf 7583703085)) (node (lf 5973286937) (lf 909834881834975282) (lf 5973286937) (lf 5973286937)) (lf 3391829) (lf 9372026973210245202010)))) (node (node (node (node (lf 1613989) (lf 725157614727577612) (lf 1613989) (lf 1613989)) (node (lf 12148056213) (lf 7453151216593801478158) (lf 12148056213) (lf 12148056213)) (node (lf 6241869901) (lf 8781560013969997512772) (lf 6241869901) (lf 6241869901)) (lf 3375481)) (node (node (lf 46182978224149) (lf 909815645750247450) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819226783) (lf 7453232284685629177876) (lf 12819226783) (lf 12819226783)) (lf 61579698176040) (lf 7379481339386699038744)) (node (node (lf 34636696870935) (lf 7231763262812585050120) (lf 34636696870935) (lf 34636696870935)) (node (lf 6040420427) (lf 8560027925209495666714) (lf 6040420427) (lf 6040420427)) (lf 111225898279995991730552880) (lf 7379454321087469649950)) (node (node (lf 8560118009301034107016) (lf 8781559980984648679432) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8855378520966094717072) (lf 909818389160345638) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2105593) (lf 8855355984270085161004))) (node (node (node (lf 900812294652559497) (lf 1157554856002420748) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639529) (lf 8781388847497343172622) (lf 8120639529) (lf 8120639529)) (lf 6376087631) (lf 3506559)) (node (node (lf 100615985504407) (lf 1157536166049300518) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450145) (lf 8560181044298291658772) (lf 1450145) (lf 1450145)) (lf 1958123) (lf 6862900449926877265948)) (node (node (lf 270353) (lf 7231799291609604079624) (lf 270353) (lf 270353)) (node (lf 59928551661581) (lf 1062934181702877210) (lf 59928551661581) (lf 59928551661581)) (lf 138555109834932) (lf 6862999530218191224862)) (node (node (lf 130304812884133) (lf 8559955859918876213260) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 8707755006783841157158) (lf 14832803989) (lf 14832803989)) (lf 3490073) (lf 9371846809433940754486))) (node (node (node (lf 112711552966797) (lf 1071945231530573838) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107355) (lf 1044913185855258638) (lf 12685107355) (lf 12685107355)) (lf 729121) (lf 8855148803294062952464)) (node (node (lf 7969714099905612644488) (lf 130852689133618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 47284235075655) (lf 7231871356900223533078) (lf 47284235075655) (lf 47284235075655)) (lf 1080994218401956012) (lf 8043555121041219354652)) (node (node (lf 29689901285415) (lf 8781388844198808289288) (lf 29689901285415) (lf 29689901285415)) (node (lf 61028197556295) (lf 8781541976481743814682) (lf 61028197556295) (lf 61028197556295)) (lf 13872528070709319761976) (lf 8043681222930297585694)) (node (node (lf 61027123585039) (lf 8707610877302113878028) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430036119) (lf 1071964470836232234) (lf 14430036119) (lf 14430036119)) (lf 3424565) (lf 9371864833728054919240))) (node (node (node (lf 26939175854093) (lf 88520752709654) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091061) (lf 8781713106670514438158) (lf 16980091061) (lf 16980091061)) (lf 1917158) (lf 7822320286348798918672)) (node (node (lf 119859250954395) (lf 1062960573539254346) (lf 119859250954395) (lf 119859250954395)) (node (lf 114912455614661) (lf 8707745990788493377558) (lf 114912455614661) (lf 114912455614661)) (lf 140203773485263) (lf 8043618171436002656284)) (node (node (lf 26940786647049) (lf 891787497708077064) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 909817289648783396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2072813) (lf 8043618178033072422952)) (node (node (lf 11879702697) (lf 7453367388276404027404) (lf 11879702697) (lf 11879702697)) (node (lf 14564384921) (lf 909835981346619442) (lf 14564384921) (lf 14564384921)) (lf 3359067) (lf 88520619204628)))) (node (node (node (node (lf 40133852274697) (lf 725164211797442572) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772698647) (lf 7231799294908138962958) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 8560199086184591867974) (lf 6241820701) (lf 6241820701)) (lf 3473785)) (node (node (lf 117110136316053) (lf 90170758348836) (lf 117110136316053) (lf 117110136316053)) (node (lf 516145) (lf 909808493555695636) (lf 516145) (lf 516145)) (lf 136905372803273) (lf 7379535382582227583000)) (node (node (lf 52231030431771) (lf 8707502788712033533960) (lf 52231030431771) (lf 52231030431771)) (node (lf 129207314800843) (lf 747682203894595610) (lf 129207314800843) (lf 129207314800843)) (lf 9445818464107209818288) (lf 6862963501421172195358)) (node (node (lf 3892674603) (lf 639588115719241740) (lf 3892674603) (lf 3892674603)) (node (lf 1786068) (lf 882796790993535014) (lf 1786068) (lf 1786068)) (lf 3482023) (lf 9372026947921477763116))) (node (node (node (lf 42334217707533) (lf 725164211931660302) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 8707610878401625505806) (lf 12416639129) (lf 12416639129)) (lf 6376054815) (lf 5829873768000938803216)) (node (node (lf 117658348617879) (lf 107762944606250) (lf 117658348617879) (lf 117658348617879)) (node (lf 1613893) (lf 8707773011286746021908) (lf 1613893) (lf 1613893)) (lf 68727060930637) (lf 7822131141761518780444)) (node (node (lf 1319057) (lf 6051225685288554807304) (lf 1319057) (lf 1319057)) (node (lf 130305886871693) (lf 909811792090644506) (lf 130305886871693) (lf 130305886871693)) (lf 16711999703) (lf 8043600158137004769310)) (node (node (lf 1062946280693858444) (lf 693631311247785996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295802005) (lf 8781695105466144456742) (lf 14295802005) (lf 14295802005)) (lf 3440925) (lf 9372026953419035902006))) (node (node (node (lf 43432789811215) (lf 1157515274120101908) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 7453367389375915655182) (lf 4094124077) (lf 4094124077)) (lf 2105567) (lf 6420241635954756255760)) (node (node (lf 1269787) (lf 1044942876494856260) (lf 1269787) (lf 1269787)) (node (lf 117661570236615) (lf 82466727870486) (lf 117661570236615) (lf 117661570236615)) (lf 69826572574767) (lf 7600842270470639566876)) (node (node (lf 100617059377319) (lf 7305658325498614562824) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 8781713113267584204826) (lf 61028197523471) (lf 61028197523471)) (lf 16980467931) (lf 8855364983772758523934)) (node (node (lf 131403384938639) (lf 891789696731267084) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401685) (lf 1071965570347876394) (lf 5973401685) (lf 5973401685)) (lf 3408193) (lf 9372026963314640552008))) (node (node (node (lf 82209907429036952849072140) (lf 909815645481811990) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 8559964871516177481748) (lf 4228341807) (lf 4228341807)) (lf 15638257831) (lf 9371864802941729341456)) (node (node (lf 33537051025429) (lf 1157555961688080488) (lf 33537051025429) (lf 33537051025429)) (node (lf 128106595147913) (lf 8707754997987748134934) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017742) (lf 9371783744745506291740)) (node (node (lf 128104447402149) (lf 1071931485487251464) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965261) (lf 8560172045895129923620) (lf 7583965261) (lf 7583965261)) (lf 1720445434923434046) (lf 9371864816135868874792)) (node (node (lf 16174686381) (lf 8707754992490189996044) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 1044946171204288562) (lf 1794139) (lf 1794139)) (lf 3408225) (lf 1157502079175065608))))) (node (node (node (node (node (lf 1351817) (lf 88519813251080) (lf 1351817) (lf 1351817)) (node (lf 31889461510195) (lf 8781713105571002810380) (lf 31889461510195) (lf 31889461510195)) (node (lf 1810651) (lf 1071986461069115442) (lf 1810651) (lf 1810651)) (lf 3408241)) (node (node (lf 7674638256168252850316) (lf 1157554856673509398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228243487) (lf 7453178241490100633620) (lf 4228243487) (lf 4228243487)) (lf 1892519) (lf 7526974227183351070744)) (node (node (lf 85837127663781805736280084) (lf 7453115184498247565320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8560226109437932765320) (lf 8781695096670051434518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9372022478413690945710) (lf 8043735265026314502172)) (node (node (lf 128104447402121) (lf 8781532959386884407304) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448525) (lf 8781541981979301953572) (lf 14027448525) (lf 14027448525)) (lf 2105473) (lf 7527109346167288709164))) (node (node (node (lf 13490069641) (lf 88520081686540) (lf 13490069641) (lf 13490069641)) (node (lf 12282290327) (lf 693632411296284686) (lf 12282290327) (lf 12282290327)) (node (lf 14832853197) (lf 8707908148962381332554) (lf 14832853197) (lf 14832853197)) (lf 3416479)) (node (node (lf 30238650343447) (lf 1157552658589745188) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105535) (lf 1044916484390141972) (lf 2105535) (lf 2105535)) (lf 1117024664621465768) (lf 9298059816646293913624)) (node (node (lf 8191075032088930599054) (lf 7231790284410349322248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679437) (lf 8707610884998695272474) (lf 1679437) (lf 1679437)) (lf 16980582581) (lf 6641611579735509680158)) (node (node (lf 59926403964965) (lf 8707502790911056789516) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531274456747122708) (lf 1071947978161668134) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3440913) (lf 9372026949020989390894))) (node (node (node (lf 41784394874893) (lf 882783596853862414) (lf 41784394874893) (lf 41784394874893)) (node (lf 1531963) (lf 909805195020812302) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 7600761199080276983824)) (node (node (lf 13745439023113) (lf 129753177489450) (lf 13745439023113) (lf 13745439023113)) (node (lf 5637767237) (lf 7453178242589612261398) (lf 5637767237) (lf 5637767237)) (lf 61579966644268) (lf 9297870667660967264284)) (node (node (lf 3489988645) (lf 7305604282303086018568) (lf 3489988645) (lf 3489988645)) (node (lf 8707854109071898132620) (lf 7453367395972985421850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139654621610198) (lf 7822257243650597011486)) (node (node (lf 26941189349415) (lf 7231862344203410636812) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777879) (lf 127550328553514) (lf 1777879) (lf 1777879)) (lf 3408159) (lf 8855419042361449857082))) (node (node (node (lf 95668115996815) (lf 1157532866306408468) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094009373) (lf 8560181040999756775438) (lf 4094009373) (lf 4094009373)) (lf 1777873) (lf 7822194185559232315408)) (node (node (lf 31887850700827) (lf 1157555959272161348) (lf 31887850700827) (lf 31887850700827)) (node (lf 44535120453701) (lf 891795194289471510) (lf 44535120453701) (lf 44535120453701)) (lf 61580100878382) (lf 7379517370382741323804)) (node (node (lf 126456052433063) (lf 882780298319052808) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405532717199) (lf 8560036937906308562980) (lf 131405532717199) (lf 131405532717199)) (lf 139654890078394) (lf 9150566932148176764958)) (node (node (lf 3288719377) (lf 882782497342373900) (lf 3288719377) (lf 3288719377)) (node (lf 8120901717) (lf 1071984262045827114) (lf 8120901717) (lf 8120901717)) (lf 3547567) (lf 9372081008709192351820)))) (node (node (node (node (lf 1613965) (lf 1157552656710696968) (lf 1613965) (lf 1613965)) (node (lf 11363464596172608667668) (lf 666610813532012558) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1794203) (lf 8781541999571487998020) (lf 1794203) (lf 1794203)) (lf 3506545)) (node (node (lf 46731190542357) (lf 88521021145114) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 8707601874500905631764) (lf 17114325179) (lf 17114325179)) (lf 66528037642281) (lf 7379409281792660979736)) (node (node (lf 8117414157133615890572) (lf 5682236760618164142088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081294923) (lf 7231862351899992031258) (lf 50033081294923) (lf 50033081294923)) (lf 62129856946225) (lf 9371927859933582409756)) (node (node (lf 8560081976655523119240) (lf 8781541966586139164680) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432081) (lf 8781713118765142343716) (lf 14027432081) (lf 14027432081)) (lf 1056881) (lf 9150485875051465343020))) (node (node (node (lf 110511187435657) (lf 1044923633632083980) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639449) (lf 8781343811501069385742) (lf 3825639449) (lf 3825639449)) (lf 14832738461) (lf 3539325)) (node (node (lf 47281013456919) (lf 882796797234806822) (lf 47281013456919) (lf 47281013456919)) (node (lf 1515697) (lf 8707745989688981749780) (lf 1515697) (lf 1515697)) (lf 16040960235) (lf 6420178592157042720796)) (node (node (lf 270367) (lf 8707529810309797806088) (lf 270367) (lf 270367)) (node (lf 42336231399437) (lf 891797393312661530) (lf 42336231399437) (lf 42336231399437)) (lf 16913465524) (lf 9150368773764572102686)) (node (node (lf 90673421238059478307651596) (lf 7231790286609372577804) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564368533) (lf 8707745999584586399782) (lf 14564368533) (lf 14564368533)) (lf 3408153) (lf 9371864822732938641460))) (node (node (node (lf 112711552868493) (lf 909815644944941070) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 882783596854001678) (lf 34638576115755) (lf 34638576115755)) (lf 761945) (lf 7379409277394614468624)) (node (node (lf 84628054252200188107210760) (lf 107762944606258) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 116561924391109) (lf 7453223278585886048278) (lf 116561924391109) (lf 116561924391109)) (lf 130307900154029) (lf 8043537106642709839900)) (node (node (lf 98967590600869) (lf 7231862342004387381256) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535523139655) (lf 7453376403172240179226) (lf 44535523139655) (lf 44535523139655)) (lf 2039929) (lf 9150422816960100646942)) (node (node (lf 61027123585067) (lf 7231871351402665394188) (lf 61027123585067) (lf 61027123585067)) (node (lf 1827031) (lf 909834881834975274) (lf 1827031) (lf 1827031)) (lf 3457325) (lf 8855355999663247949896))) (node (node (node (lf 113261375897743) (lf 1157554856539291668) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107357) (lf 8781559984283183562766) (lf 12685107357) (lf 12685107357)) (lf 1712289) (lf 7379508356586416799760)) (node (node (lf 102265185861787) (lf 1071965573770756166) (lf 102265185861787) (lf 102265185861787)) (node (lf 57729259986953) (lf 7305793441184017317910) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735783) (lf 7527109337371195686940)) (node (node (lf 57727112241189) (lf 1062924286098227208) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781587041621250719886) (lf 1044925280483098660) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2072701) (lf 9372026940224896368670)) (node (node (lf 3288670225) (lf 1062926485121548300) (lf 3288670225) (lf 3288670225)) (node (lf 8120901657) (lf 1044942872669356082) (lf 8120901657) (lf 8120901657)) (lf 3424597) (lf 9372063014101892137072)))) (node (node (node (node (lf 882795696851353736) (lf 725160913262510092) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 846777897163456660) (lf 8559955861018387841038) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8389369947) (lf 8707908145663846449220) (lf 8389369947) (lf 8389369947)) (lf 3408249)) (node (node (lf 46182978256917) (lf 1044923634571608090) (lf 46182978256917) (lf 46182978256917)) (node (lf 17114325167) (lf 81367216242708) (lf 17114325167) (lf 17114325167)) (lf 65977744687144) (lf 7379508360984463310872)) (node (node (lf 52228882915351) (lf 7305550239107557474312) (lf 52228882915351) (lf 52228882915351)) (node (lf 6040436811) (lf 8707601877799440515098) (lf 6040436811) (lf 6040436811)) (lf 111225898279994892218925104) (lf 8043537107742221467678)) (node (node (lf 32438747504683) (lf 8781695088973470040072) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698602709) (lf 1044926379994726438) (lf 14698602709) (lf 14698602709)) (lf 2105585) (lf 9371864818334892130348))) (node (node (node (lf 1155085) (lf 1071945231396356108) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 7231871352502177021966) (lf 8120639513) (lf 8120639513)) (lf 8523604059) (lf 3539327)) (node (node (lf 118208171548823) (lf 1157552658723962918) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105521) (lf 8707754996888236507156) (lf 2105521) (lf 2105521)) (lf 16040943819) (lf 7379409283991684235292)) (node (node (lf 1319071) (lf 7305586267904576503816) (lf 1319071) (lf 1319071)) (node (lf 100344827939109294114897932) (lf 1071941381091835930) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114800359) (lf 7379508364282998194206)) (node (node (lf 130303739076749) (lf 8707529812508821061644) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745093) (lf 8560199068592405823526) (lf 1745093) (lf 1745093)) (lf 3522841) (lf 9371864823832450269238))) (node (node (node (lf 918828892453732493) (lf 725162013311025172) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325083) (lf 1062927584633176078) (lf 12819325083) (lf 12819325083)) (lf 106390194915959185433296928) (lf 9297870661063897497616)) (node (node (lf 7969822190145161576596) (lf 891820489163980868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5235081287) (lf 7305658333195195957270) (lf 5235081287) (lf 5235081287)) (lf 1135037413930401964) (lf 6862972507520915324956)) (node (node (lf 3087335463) (lf 747672307753074696) (lf 3087335463) (lf 3087335463)) (node (lf 43435743043599) (lf 8560199061995336056858) (lf 43435743043599) (lf 43435743043599)) (lf 2040041) (lf 7600977379558972555294)) (node (node (lf 91277957943850287122137102) (lf 8781397853597086302220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761431) (lf 909835981346619434) (lf 1761431) (lf 1761431)) (lf 3359031) (lf 8855365006862502707272))) (node (node (node (lf 44531361898509) (lf 882794047717539862) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992669) (lf 675621310784782356) (lf 12684992669) (lf 12684992669)) (lf 16040927463) (lf 7896107262643771342864)) (node (node (lf 119859250970779) (lf 1157554860163170378) (lf 119859250970779) (lf 119859250970779)) (node (lf 128106595147973) (lf 8781532967083465801750) (lf 128106595147973) (lf 128106595147973)) (lf 140203773485231) (lf 8855274910680699322396)) (node (node (lf 57727112224777) (lf 909801896485994504) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965263) (lf 1071946878650040356) (lf 7583965263) (lf 7583965263)) (lf 2072797) (lf 7527172394363048755240)) (node (node (lf 11879702673) (lf 8707745985290935238668) (lf 11879702673) (lf 11879702673)) (node (lf 14564368585) (lf 1044943972181000242) (lf 14564368585) (lf 14564368585)) (lf 3391835) (lf 88521021857818)))) (node (node (node (node (lf 40134926082057) (lf 738678858970333196) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239992635415) (lf 7305586271203111387150) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369933) (lf 8707773038774536716358) (lf 8389369933) (lf 8389369933)) (lf 3506553)) (node (node (lf 14295474325) (lf 882795697723179044) (lf 14295474325) (lf 14295474325)) (node (lf 96718788214909369626001440) (lf 1044916484390076436) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136905372803241) (lf 8043618169236979400728)) (node (node (lf 86440483642843358226989070) (lf 8781289765007005958152) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1053962173398221003) (lf 7231871359099246788634) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9445818464106941382832) (lf 7527046288075924013086)) (node (node (lf 3892690987) (lf 7231763265011608305676) (lf 3892690987) (lf 3892690987)) (node (lf 1786070) (lf 891803990382493734) (lf 1786070) (lf 1786070)) (lf 3514795) (lf 9372080991117006307372))) (node (node (node (lf 42334217805837) (lf 738678859104550926) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 8781397854696597929998) (lf 16711622839) (lf 16711622839)) (lf 8523603999) (lf 6346382602065745772560)) (node (node (lf 963870386419859607) (lf 111061479538730) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 46184589230149) (lf 8781559987581718446100) (lf 46184589230149) (lf 46184589230149)) (lf 68727060930605) (lf 7895918118056491204636)) (node (node (lf 1351717) (lf 6125012661583527231496) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 1044919782925025306) (lf 130306155323533) (lf 130306155323533)) (lf 16711868599) (lf 9371765731446508404766)) (node (node (lf 1062952877965025420) (lf 693631311784656908) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 8781713119864653971494) (lf 1761367) (lf 1761367)) (lf 3473693) (lf 9372062982216054931510))) (node (node (node (lf 43433863553039) (lf 747686058761961492) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 8560172033800502018062) (lf 4094124061) (lf 4094124061)) (lf 1826977) (lf 6641602564839673528336)) (node (node (lf 32437673631771) (lf 1157552660737228868) (lf 32437673631771) (lf 32437673631771)) (node (lf 126457663258823) (lf 882787994900447254) (lf 126457663258823) (lf 126457663258823)) (lf 62129856700463) (lf 8043564128240474112028)) (node (node (lf 127005875364007) (lf 7453232278088559411208) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967751) (lf 747687700915863588) (lf 131405666967751) (lf 131405666967751)) (lf 16980336827) (lf 9298086841542593069086)) (node (node (lf 855780697969049742) (lf 909804095509184524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5973401673) (lf 1044946171204288554) (lf 5973401673) (lf 5973401673)) (lf 3440961) (lf 9298276015816687157320))) (node (node (node (lf 82209907429036952849072136) (lf 909809596758573078) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341791) (lf 8707538824106122330132) (lf 4228341791) (lf 4228341791)) (lf 1958119) (lf 9372026932528314974224)) (node (node (lf 51129237069845) (lf 5239505895649074839560) (lf 51129237069845) (lf 51129237069845)) (node (lf 128106595131529) (lf 8781541974282720559126) (lf 128106595131529) (lf 128106595131529)) (lf 9372026984762366017710) (lf 8043681221830785957916)) (node (node (lf 97318121824393) (lf 7305793433487435923464) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448785) (lf 8781532974780047196196) (lf 5436448785) (lf 5436448785)) (lf 1720445434923302974) (lf 9372026945722454507560)) (node (node (lf 16174686377) (lf 8781541968785162420236) (lf 16174686377) (lf 16174686377)) (node (lf 51133398212635) (lf 1062960569982206002) (lf 51133398212635) (lf 51133398212635)) (lf 3440993) (lf 725160912994074632))))) (node (node (node (node (node (lf 1613961) (lf 882794046778015752) (lf 1613961) (lf 1613961)) (node (lf 1482805) (lf 5534689832924518449166) (lf 1482805) (lf 1482805)) (node (lf 1827035) (lf 7453376426261984362564) (lf 1827035) (lf 1827035)) (lf 3441009)) (node (node (lf 7674638256168252833928) (lf 1071945232067444758) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341855) (lf 8559982885914686996500) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 8043483061248158040088)) (node (node (lf 85837127663781805736280076) (lf 8559919828922833928200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8560262138234951729288) (lf 8781713111068560949270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1974385) (lf 8855419025868775440412)) (node (node (lf 128104447385737) (lf 7453376393276635529224) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448521) (lf 8560199067492894195748) (lf 14027448521) (lf 14027448521)) (lf 1056895) (lf 8043618180232095678508))) (node (node (node (lf 11342651529) (lf 882794047046451212) (lf 11342651529) (lf 11342651529)) (node (lf 855785096552431766) (lf 7231817309306648477710) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853149) (lf 8781695125257353756746) (lf 14832853149) (lf 14832853149)) (lf 3441021)) (node (node (lf 47830836387863) (lf 1157554857613033508) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548465) (lf 7305793440084505690132) (lf 1548465) (lf 1548465)) (lf 1080992019110232232) (lf 9371864807339775852568)) (node (node (lf 8191210140627843104918) (lf 7305577260705321746440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388921925) (lf 8781397861293667696666) (lf 44535388921925) (lf 44535388921925)) (lf 16711852213) (lf 6862972508620426952734)) (node (node (lf 59926403964941) (lf 5534689831825006821388) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200349672429617172) (lf 7305793449980110340134) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3457297) (lf 9372080992216517935150))) (node (node (node (lf 10537279629) (lf 882794047180668942) (lf 10537279629) (lf 10537279629)) (node (lf 33539064487979) (lf 1044913185855193102) (lf 33539064487979) (lf 33539064487979)) (lf 14966972575) (lf 8043483056850111528976)) (node (node (lf 31337759301653) (lf 141303082745898) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 8707556839604143472662) (lf 117111747322053) (lf 117111747322053)) (lf 558507933760585772) (lf 9371657643955939688476)) (node (node (lf 3490021413) (lf 7453178234893030866952) (lf 3490021413) (lf 3490021413)) (node (lf 8707854107422429315212) (lf 8560172040397571784730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139654621610166) (lf 7896044219945569435678)) (node (node (lf 34637770743847) (lf 7305649320498383061004) (lf 34637770743847) (lf 34637770743847)) (node (lf 14564384919) (lf 129749620244522) (lf 14564384919) (lf 14564384919)) (lf 3408169) (lf 9150566947541339553850))) (node (node (node (lf 113260302041231) (lf 909815645347594260) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107757) (lf 8707754993589701623822) (lf 8389107757) (lf 8389107757)) (lf 2105561) (lf 8043555114444149587984)) (node (node (lf 49480036745243) (lf 1157536168196784198) (lf 49480036745243) (lf 49480036745243)) (node (lf 48933166964805) (lf 909809593067388950) (lf 48933166964805) (lf 48933166964805)) (lf 567515133149560878) (lf 8043600157037493141532)) (node (node (lf 1384489) (lf 891787497708011528) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 8781397866791225835556) (lf 131405532684431) (lf 131405532684431)) (lf 139654889947322) (lf 9298140884738121613342)) (node (node (lf 7583703087) (lf 891789696731332620) (lf 7583703087) (lf 7583703087)) (node (lf 5973385241) (lf 1071986461069115434) (lf 5973385241) (lf 5973385241)) (lf 3424585) (lf 9372026969911710318676)))) (node (node (node (node (lf 1351829) (lf 1157554855733985288) (lf 1351829) (lf 1351829)) (node (lf 12416622757) (lf 7231790287708884205582) (lf 12416622757) (lf 12416622757)) (node (lf 14698504347) (lf 8560199085085080240196) (lf 14698504347) (lf 14698504347)) (lf 3391859)) (node (node (lf 46732801155093) (lf 88521021210650) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 7231871355800711905300) (lf 12819292335) (lf 12819292335)) (lf 62129453998121) (lf 8043492068447412797464)) (node (node (lf 1302559) (lf 639585916695986184) (lf 1302559) (lf 1302559)) (node (lf 49483258363979) (lf 7305649328194964455450) (lf 49483258363979) (lf 49483258363979)) (lf 111225898279995991999184944) (lf 9372026939125384740892)) (node (node (lf 8560118005452542083208) (lf 8560199052099731406856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16174948553) (lf 882796790993469478) (lf 16174948553) (lf 16174948553)) (lf 2105599) (lf 9298059827641410191404))) (node (node (node (lf 110512261177481) (lf 1157552656979132428) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 7305649321597894688782) (lf 8120639541) (lf 8120639541)) (lf 16980353181) (lf 3359103)) (node (node (lf 47282624069655) (lf 1157532867514368038) (lf 47282624069655) (lf 47282624069655)) (node (lf 1515681) (lf 8781532965983954173972) (lf 1515681) (lf 1515681)) (lf 1941739) (lf 6641539521041959993372)) (node (node (lf 270365) (lf 8781316786604770230280) (lf 270365) (lf 270365)) (node (lf 59928551710733) (lf 909811792090578970) (lf 59928551710733) (lf 59928551710733)) (lf 16644735156) (lf 9297942726354516951070)) (node (node (lf 90673421238059478307602444) (lf 7305577262904345001996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832804037) (lf 8781532975879558823974) (lf 14832804037) (lf 14832804037)) (lf 3424537) (lf 9372026952319524274228))) (node (node (node (lf 11611119757) (lf 1157552657113350158) (lf 11611119757) (lf 11611119757)) (node (lf 32439015923739) (lf 891790796242960398) (lf 32439015923739) (lf 32439015923739)) (lf 729169) (lf 7526983229984559317008)) (node (node (lf 84628054252200188107194376) (lf 127554154201138) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630279) (lf 8781388851895389683734) (lf 1630279) (lf 1630279)) (lf 1135039063399416012) (lf 6862963500321660567580)) (node (node (lf 1368103) (lf 7305649318299359805448) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 8560181047596826542106) (lf 61028331806791) (lf 61028331806791)) (lf 1693423836756377656) (lf 9297996769550045495326)) (node (node (lf 61026049810447) (lf 7305658327697637818380) (lf 61026049810447) (lf 61026049810447)) (node (lf 14967038103) (lf 1044942872669356074) (lf 14967038103) (lf 14967038103)) (lf 3506477) (lf 9150503904843137646664))) (node (node (node (lf 1187857) (lf 738678859641421846) (lf 1187857) (lf 1187857)) (node (lf 12685058221) (lf 8707908115977032499214) (lf 12685058221) (lf 12685058221)) (lf 9445732885817342951584) (lf 9371765723749927010320)) (node (node (lf 119857371906203) (lf 1044946175029739594) (lf 119857371906203) (lf 119857371906203)) (node (lf 57729259970569) (lf 7453367393773962166294) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735759) (lf 7822257242551085383708)) (node (node (lf 31338833174537) (lf 1071931485487185928) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 1071946878649974820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1711438235534327868) (lf 7379508369780556333096)) (node (node (lf 7583703081) (lf 1071933684510507020) (lf 7583703081) (lf 7583703081)) (node (lf 14564384981) (lf 1062957271447273522) (lf 14564384981) (lf 14564384981)) (lf 3539285) (lf 9372081028500401651824)))) (node (node (node (node (lf 1122313) (lf 725162012774154252) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 8707529813608332689422) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 8781695121958818873412) (lf 6241869853) (lf 6241869853)) (lf 3424633)) (node (node (lf 12147957909) (lf 1062938033081122842) (lf 12147957909) (lf 12147957909)) (node (lf 516157) (lf 882786895388819476) (lf 516157) (lf 516157)) (lf 132506789404873) (lf 7379517368183718068248)) (node (node (lf 34636696870927) (lf 7453124191697502322696) (lf 34636696870927) (lf 34636696870927)) (node (lf 120410416455883) (lf 8781388854094412939290) (lf 120410416455883) (lf 120410416455883)) (lf 132507192107241) (lf 6420241643651337650206)) (node (node (lf 31888924573739) (lf 8781713103371979554824) (lf 31888924573739) (lf 31888924573739)) (node (lf 14631485652) (lf 1062940778772643878) (lf 14631485652) (lf 14631485652)) (lf 3416479) (lf 8855364991469339918380))) (node (node (node (lf 24740957921293) (lf 1071933685786066956) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 7305658328797149446158) (lf 12416639157) (lf 12416639157)) (lf 6376087583) (lf 6346364587667236257808)) (node (node (lf 118209782161559) (lf 1157554857747251238) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105505) (lf 8781541973183208931348) (lf 2105505) (lf 2105505)) (lf 1925323) (lf 7526983236581629083676)) (node (node (lf 1319069) (lf 7453160220494521352200) (lf 1319069) (lf 1319069)) (node (lf 130305886871749) (lf 882790193923768346) (lf 130305886871749) (lf 130305886871749)) (lf 17114800343) (lf 8043591150937750011934)) (node (node (lf 846773498580074636) (lf 675616913275142156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295802005) (lf 8707773021182350671910) (lf 14295802005) (lf 14295802005)) (lf 3375389) (lf 9371873831031705026614))) (node (node (node (lf 1171471) (lf 725164212334313492) (lf 1171471) (lf 1171471)) (node (lf 104466222637210) (lf 1071934784022134798) (lf 104466222637210) (lf 104466222637210)) (lf 1827037) (lf 9371657637358869921808)) (node (node (lf 7969822190145161576584) (lf 1157533969039278148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5771952199) (lf 7453232285785140805654) (lf 5771952199) (lf 5771952199)) (lf 1957999) (lf 7379481341585722294300)) (node (node (lf 3624206375) (lf 747672308289945608) (lf 3624206375) (lf 3624206375)) (node (lf 61028197556239) (lf 8707908122574102265882) (lf 61028197556239) (lf 61028197556239)) (lf 2040025) (lf 8043699237328807100446)) (node (node (lf 97318524477583) (lf 76969169731596) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967038151) (lf 1044943972181000234) (lf 14967038151) (lf 14967038151)) (lf 3359035) (lf 9150666034429723279432))) (node (node (node (lf 26939175854089) (lf 891801246972297238) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091037) (lf 7231799298206673846292) (lf 16980091037) (lf 16980091037)) (lf 1908967) (lf 8043681215233716191248)) (node (node (lf 1286173) (lf 1157555959674814538) (lf 1286173) (lf 1286173)) (node (lf 128107668906183) (lf 7453376400973216923670) (lf 128107668906183) (lf 128107668906183)) (lf 140203773452495) (lf 9150422815860589019164)) (node (node (lf 89464347826477860678565896) (lf 1044909887320375304) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465169) (lf 7305793448880598712356) (lf 5436465169) (lf 5436465169)) (lf 2089087) (lf 9298059825442386935848)) (node (node (lf 16174686383) (lf 8781532961585907662860) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 1062958370958917682) (lf 14564368537) (lf 14564368537)) (lf 3539291) (lf 10805583914)))) (node (node (node (node (lf 39584029343753) (lf 1157515273583230988) (lf 39584029343753) (lf 39584029343753)) (node (lf 11437260579666835947542) (lf 7453160223793056235534) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6241755165) (lf 8781560015069509140550) (lf 6241755165) (lf 6241755165)) (lf 3539321)) (node (node (lf 117110136348821) (lf 909817295487451172) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 1071938082556952596) (lf 1564861) (lf 1564861)) (lf 132506789159081) (lf 7822320290746845429784)) (node (node (lf 86441664369572614550798350) (lf 5682263782215928414216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128656686547147) (lf 7305658335394219212826) (lf 128656686547147) (lf 128656686547147)) (lf 9445818463007429755056) (lf 8043555122140730982430)) (node (node (lf 1417261) (lf 7305550241306580729868) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 909818389160411174) (lf 1744981) (lf 1744981)) (lf 3547567) (lf 7379508373079091216430))) (node (node (node (lf 24191134990349) (lf 747686058359308302) (lf 24191134990349) (lf 24191134990349)) (node (lf 12416622761) (lf 78068681359374) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 6420169578360718196752)) (node (node (lf 117659959230615) (lf 141300800765994) (lf 117659959230615) (lf 117659959230615)) (node (lf 46184589230149) (lf 8781695095570539806740) (lf 46184589230149) (lf 46184589230149)) (lf 62129722466349) (lf 8043492070646436053020)) (node (node (lf 29140078370853) (lf 693629112224530440) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898132676) (lf 1062934181702942746) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114652887) (lf 7379535385880762466334)) (node (node (lf 1062952877763625100) (lf 7231817308207136849932) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232641372183) (lf 107756703334442) (lf 52232641372183) (lf 52232641372183)) (lf 3490077) (lf 9372080996614564446262))) (node (node (node (lf 43433863667727) (lf 1157516373631746068) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107771) (lf 8707745986390446866446) (lf 8389107771) (lf 8389107771)) (lf 1810641) (lf 6862963493724590800912)) (node (node (lf 50029859676187) (lf 1062957275004371012) (lf 50029859676187) (lf 50029859676187)) (node (lf 126458200129735) (lf 891795194289405974) (lf 126458200129735) (lf 126458200129735)) (lf 69826438094895) (lf 6862999529118679597084)) (node (node (lf 100067236446375) (lf 8707610875103090622472) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858267791) (lf 7231871364596804927524) (lf 114912858267791) (lf 114912858267791)) (lf 17114685659) (lf 8043735266125826129950)) (node (node (lf 1071961176731410598) (lf 1044912086343565324) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120901719) (lf 1062960569982205994) (lf 8120901719) (lf 8120901719)) (lf 3473729) (lf 9372062992111659581512))) (node (node (node (lf 82209907429036952849055752) (lf 1044923634303172630) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341883) (lf 6125012668180596998164) (lf 8523341883) (lf 8523341883)) (lf 16040911047) (lf 5829873772398985314328)) (node (node (lf 33537051025421) (lf 630578717441228808) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107132035209) (lf 8560199059796312801302) (lf 128107132035209) (lf 128107132035209)) (lf 8855513644349823500462) (lf 9150485866255372320796)) (node (node (lf 128104984289447) (lf 7453367386077380771848) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965257) (lf 7453376408669798318116) (lf 7583965257) (lf 7583965257)) (lf 14093889002892771967038) (lf 9372062974519473537064)) (node (node (lf 3691421747) (lf 8560199054298754662412) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154291458074) (lf 1071967769371164722) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3490145) (lf 725162012505718792))))))
set_option maxRecDepth 524288 in
private def p19971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac415581f90292005c0e0804b0d32026c10a404b806a163c2ca87bb0b261ef401487b309160fa41bf8585046a154c30b8599009a04c42d286e9009619bc0f8807e809b00d42c785950f76164c3de80290f66122c1f485910f7e16146478099097619bc02687b4812f163c2ca87bb0b261ef401487b309160fa415e85910f7e11ac23088f9097a12ec3c187b5012e0d2401a804d00a619bc3748099046608bc3b887a90292050204bc58f0b2a1eec2c887bf057a164c3de80290f66122c47c84bb0f6a12f43c1850f07d20ac415583bb012e00d402680530cde1ba404c852d0466216c3b840978b1e16543dd85930f7a00a43d9848b0b221efc15e88f9097a1e0c15a82ab037900a62c985910a560b242c780970f6a00a400b846b056e0ad4085808706e219ba085c0090052005c233846b0606163c2ca87bb0b221efc04b87b509760af415b82b110da036434c80c5110a0f4c05f40978052005c2ca859308d6119c04b850f058e311c18440978a1e0af404b832505c60e7c16382bf11c1025e15e858f0b2a1eec2c887bf08d6118425e8783012e01441a440998b22163c3df8269084216543dd838303e204cc2c987bd0b0a0adc2a986150c2e165c2cc85b90b4a17f4083807b08aa036c08c805719121cf204bc58f0b2a1eec2c887bf097a1e0c04b8029002e164c3de858508ce118415b82b105560aec16387b907ca106404c84890aa618542cb85eb074e022406c8699011a324204cc5910b1e1efc16385930b2a1eec0148017097a1e0c15a82b10216064a014c2bd0b1e164c3de85950f7616443df846b08ce0ad41588099091212343b88029101e0c240c984bd09761e0c3da8149058e14ca1b8c58f0b2a1eec2c887bf09760af415a82ab106600ec0de87828053163c2ca87bb0b261ef404c848d00521dc2085c1490a65026615e858f0b261ef42ca87bb0b221efc235846106e212f425d87830f6a025c2878c95069200d402680530cde1ba409981f1084209a41bd85a30b2e16e4083810902160fb434c8c590131025e2c785930f7a119c15b82b1046a08bc1ba86990f52025c06c450f8b261644295437b806a0134337813319250dc62c785930f7a0af4407837511f20bec47582e306e20f7c16b4375846608d43b880310d310dc615e880f11f20bec17e858f0b2a1eec64b83710c0e166430b85930f7a16142a94371857a163c2ca87bb0b0a11ac230845b0a2a143c1bd83750706135c3da87b70cde0d240408370992f07bc0f88771005e19ba04cc467056e0ac404c80d8992b0af42c785950f7616443df82c70f6a12ec40782fd11f1042e06d82bd0b1e164c3de85950f7616443df858508d6118415b82ab0112042c3748553191e03e430b84bd097616643c187b50b4a0d24026866f03e2324e1c1807e99231ba4029810c991f09a421085530ae21854463c6250c450af615e813d18850af615e80890b1e16543dd8c910ee207bc2c987bd0466323c25c858508ce0adc15888c70aa6113c1f685150d32181c06c8599002e17240bb4c47988e129215ec5850b22163c3df85930f7a323c64887710466324c15e48c78b1e16543dd81ef0b261ef41198591118e133c2688c8f0972161423582b7056a185c30d85990b36181c2e5851502ee0e0c00b866f009a021a649c3e50832154c1d285cf0c290af664885950b22231c2678c8f0b1e1ee415e83b910d50af62c787b90b260c942ca84ab05c60b1c15e4865840e14b215ec2bd18822192648c5950b22231c268819f191e164c0b3852d08e6081c0a48477028305044524c8f918e163c2c987bd0b2a1eec2c8846b08ce1224246848b0ee21ecc26884cf0a56323c16383008b6b167c2da4c8f8b26164415a82b108e614b424381490315231e2c984710b1e151a281c8c71066068c45345018a0611c42804c8d824603ba645c3d305c111162c7844508dd07e60fc814903113226152845b0251321e2c384110669216e0a482148a3f165428f485990b6216415c4c858bb60a72641c31706890fce1f983f7073118be0a481928bff167c30145f98b32185a2f4c4550b7218942fd45cf8c4a17aa2d0c59d0bfe115219ac4550bf21684317857c835f107426081af066a173c30085e8990318c43174c7f8b2e18542a74c7d895e135263dc4af103f1214239481d903e207415c426f83f209bc0a481b698f318642e94c7788f611ca63ac48708e531ce2578472915711c42b5485f86aa0b5242ec85d10be0ae2454c8a911560ae2638c48117fd0a26144825698df0ed41cd4c6d864a0c4a635c48108e5035e09c80d698d312cc6324c6788fe11ca632c47d08e5318e1dc839a98c3160423e854a8baf18c42eb4c5f896611ca2bfc5870afd31762c48421053a04242ed8c5b8c4a16e23d3c58d0a261e9614e86090c16177a3d1c5950b22163c3d387a509761e8a62cc46b08c2001c000834898af07240ce4c55821e03aa074c0f901d1314e0e5819898a30ef42a24c4f83a20562626c2e905a9312e2c9858f05620a942a2854707aa089a624c0f90129311e2ca859308d6119c23c8303095531161da852a9887164c2c882b1055614b410a8c418b2616441dc852a987f0d4c18a4c3d8b26163c1e8854498770b1c19f4c3983520cbc61bc0f9008930d619582c49867164c2c8852c98630f4c1ce4c2f86a60b62616c1cb0339) (ReplayFast.packedGroup 6 0xbe163834880571e9428a402981c203743b440278b1e165415b85ab08c20aac013870f18820432013c0790b22163c2ca87ef04d210842d585930fda16142358461010a1f9c01386a907da08d401481ef00560d12014c12f0b22163c2ca87ef084209a404287e700e600a408385ab056a0aac01e879b037a163c2ca85910fde108413480850fce009c35485930fda0fb411a8585005712e40178570805316e42cb86150b1e165404287e7004e1aa42c987ed07da08d42e5402780e601e401380a30b22163c2ca87ef04d2108409785ab0b261fb42c2846b08ce118415b82b505620aac06a809b01121ebc08285bb0b7e16642ce85d30c5600a42b8813d097207040154073804e028c2ca858f08ce116c15b82b1054a036c093876d01be1fac0398076810b009c05185910b1e16543f782690842164c3f6858508ce0adc15883e50ade189c2cc85ed074a022404680d50d5101e62c8858f081212dc2b140778bba1aa203ac5bb0b3217b41d240738b1e1654152845b004e028c15b81270eda029c1ca87e8806309a4210856f005f31fc311402d88ee11ca015c345013e00ba013c0270b2e188c2c8858f0b2a1fbc13484210b0a15ba014c22f0419009e2c8858f0b2a1fbc134812f0b56164c3f6858508d6119c15b82b50b5a185403987af004e1aa41f68235019a032c00b808d010e1f9c33e801900361df43ed8029027a05243cd80370056167c184402b83d20aec163802f06fa06ba014c585056a0ac42cf8192804f163c2ca80730f5e164c2c88467056e0ac401380d5013614aa013c6150b56163c2c985950fda161423582b7056a00b43f483df004e19f404385c900561df41198550804f163c2c985950fda00b43f483df0bf617142c887ef084204bc2d5858500620a64119822b0efa00a401380b301a21db421d8455024201e403a87fa8063163c2ca802d0fd218542c785930b2a1fb41ef85ca804f0adc1588467004e0362016c58f0b2a01cc3d786150bb616443f78269025e16ac2c987ed0b0a11ac15b82b5016a02dc3b6802904560a0414e802d01a2026c04387e70cfa0f940f681e90aa61df43cd8489083900b62c7859500e61ebc2e2812f0b56164c3f6846b08ce0adc15a82b101b200b4018867d005602142e484ab00ae21ac41780f9023900c62d585950b1e07b40f4877d04de1e6a016c5950b1e00b4018867d03da1df2039c5db0b8a16b42c8858f0b2a1fbc134812f0b56164c3f6858508d60adc15a822f0b8e1aa42ea844907be0fa43f487db0bd202d405b876d00520a0414e812100ae021433e807300ed17a623382b70562177662080d480e716542c7846705620a6c0f680730efa0484018876d016a035a03bc58f0b2a164c3f685d507d21f6c1ef87e9089216b42e386a9045e176c2e285910fde09a409785ab0b0a206405a80b70eda00a4140829d024207b403b877d00621fea2eac58f0b2a164c3f6822f0c2a172e2c2854e8b9300ac016837a8b8f08bc09783ed0116032a2e1c60b0b9516ce2c98591188916be30c85ae8b570ac4155800b0012085461945a78bba0a722d1c47908e5167e24485508b3704c4067807f0a6716bc30c85a48a1f18c42ea45038bd2041a267c6010b6512462ca858f0902076c27e437f91d223c41a988fa857b09a4084404b857a012c46b82ed11b90dee2ca858f06f6122c1bf437b8b2a163c1bd87da883b0ad4158862e8833166c2d343bb8c62170a1b8c3710b26163c241854686e3164c2c782b1054a089c24183d90a890af602582ef0579027e2ca85910b1e027c1b887ee86ff12443be437b891a1de21bac4550aa617e42fe4371897e1e7204fc5950b1e027a15ec2eb11d1027e25d84c10f3501362ca859308d6119c15a82b103120c0c23d84a2805f00bc04f858f0b2a1f842c887e5057a12f40268794857b143c04f839f057a0b1447042bd813e234401788a70b1e0af43d6820b077621b215ec2b105560eec10a42678b2a164c23d81850949084e2cf85aa83df0ad4017858f013e16443f285950fc20aac0e08795097a140a0e9c5650ac605062068256805f002c017410b853a17742cc86170a9d00be04f82b5055606f42c785930fc616543f0810b09161f4c246877b005e19ec04f85910fca118415b82ab0f2a12f441980370e06003c086402f88d60adc15a802f010d042e08581f90b1e05043d6813d0b261f8c2ca821304ce1dec25584a508ea08cc2c785910fca0aac23082b7021a1c0c1348421025e119c15882bd0cf6074c00b801901b21a9a0e9c5950b1e1f841c181ef0b221f942c282b5054a05dc2e385c90b2e166431185a50bba181c2b8807d053a144c02b81d303c61e8a15ec5950b1e1f840f785930fc6161423582b7056a021c00b802d02ee1a9c2e583ed0b36186c2a942678b1e05040a587ac83f316542c9847b02f612920a0c5930b222192085c2ab013e0ad42c785950fc216443f288f9097a06f43ca409f8b22165425784ce813316e431285ac812f166c304404d856a0aac0dc404b90162024174880c8053143c2c785950f76164c3de80290f66122c1f4837f057a16443df858508ce0adc158852d00961e0c0f584bd04ce145430286070b2e166431186170ae2154c210841d046a1ba43da8699013e316406c404b812e164c2c885950052128c296847b0956143c15e858f056a)) (q (ReplayFast.packedGroup 6 0x145c26942f7830608840b14027804e0bda15cc0270c050ad601385fa84ab009c12a4177804e05da158c02708dd01e615c802780f2009a155c0df0df10a9626c831083f31c043ab80dd0f81074e20680ee830f1e1436880dd0e39031e26086d0816f1aac38f80e10e35026e02d8310810b041c04f84190b790136063848e804f02dc013814f0549009e0268085004e22d4235845b06d20dac2598490810b009c02688b5013602140e9802711f207e446e814186560c42042c09b010a074c01388f903f216542c882b50556004c0dc87990f2e12ec188409b804e23a40fc85950b1e0dfc1aa850103b6213a042c1d3004e23e44618085034e002c417404d83f205042ca859308d6119c25284a3009a0ac40c3809a85fb0d4c16a42b183a622dc2ca81410b26128c17184a5056a0ac40c482fd0bb622ba026c5b3009907e61b880b7004e23c42ca81410b26074c0fc88a1094a059c47a88bf0bbb06940a14371816e0dc40e188b3028216542c985dc86e322cc0a085950b26163c1b880b711ce009c45f88f10396128c47b82e30a0218861a582d486e322cc0a085950b260dc42eec02711e212940b381548af31f2406e870a8983037c38e4461865e1e4a180c5f90a3102262d0861d026102160e9808511f1012e0b58156804f16cc0e980270096164c2c888e10a56014e1cf82c2804f012c24481d30b2a1644235846708c2009c2d9833f0602014c25f84c10fb1014e2ca85910f9a12f43e84027891211ac2338089009616542c98591004e014c3ee86210fb1014e2c9804b0bba014c31084bb0af21f3a029c1d30b2a11ac23085b3067e235c19587cc804f012c2c985910a5a009c2ee81d30b2a11ac22d82b50556014c310878b03721aa426b835306d21f52354c595028211cc2bc87cd00260cac25988e48c43012c2c985910a5a074c15a82ab091a18843c781490eed18862c985910a5a074c15a82ab097615e43c481490ee915e60e9846b08c216cc19f405383a616542c98591056a0aac3eb878d0fba14240de84bb0f9e014c37f842104d215bc3108c810af210e416b402783a6163c15a82ab004e05243c845dd91ce012c0a085930b1e1aa2281c5dd0539012e05b84890b66310c002804a825f04bc132803d0a0505260a481b88df705b40aa41d3895e074a374c4ad08e51b3e0b68156810f07440aa4025804a021a354cc5105ad13ee25684fa8d4f12c418f469983ee144a33ec40d073519ee17184a68cf30d4c188466f910221fc15c464f8ade18c64638c848c5f0cac1628313073e0fec1cd4627873e0e62312c47508e5188e1cf83968c370ef430cc40d0739185e23f82dc8c2314a42b4460f865e0cac4f241fb83f6144a304c47b0c11183608780b08c170bac4a4460982f60582303c2ef0bb5010e0d3804285ef0f4c64582df070e0bda302c2c5073e0e6a17bc2df073a0bdc2fd45d58baa0b02301c39b07320f0c2fd435d86ba17c2300c3fb18d917fe1cf82c487670ecc1cd45d585c617522fec1690f4d17ee202840708dd17d61da839887130e2428945f38a12124a0bfc17f02c117c617982dc8bdb05ac0a145eb839e06622f4c1c902b1179e122836c8bcb06940a345e3839206622f0c2ed05ad177e1778944885f0314057425584a6095415c4277885e09dc08645dd918e15ba2edc32b058117660d285cc8baf0bac16b45d38712174a2eac5ad05b9174e0fe851e8b9b05d40a145cb83b605822e4c1650b8f070c0cc45c5833217060b385bf838605822dcc4b318cd130e2b68507098516b61a583108b570cbc18845a986aa0b622cfc27f190d00c62c480308afb04bc62e422f87ce08ba0d7c58d035d0af609782bc8aa3162c2a84107825e041a082c12f0209040e0978102821304bc084457b8b0e15f22bcc5870af1153e2c3857a8263162c2a7407f826601fa03dc13300f5033e09880ce819704c406540cd826203322b7c5890add14462c685108b3b17942e045998c1617322cbc6190be1161630c85ec8ae318642f3451b8c4a146a2a9c6250be9148631885f28a3b1844290451b8c1e148222ac60308a914662fe8454853b17ec22a422b8bc20a72096c5df0539047e096811e80fb04cc03e4121825a0482027c04f0455027e099809e810f04ec0434127826a049a28ac5950a39144e2ca851a8957165428c40d982720362069c13901a5049609a8124825304d4094448f853a11542ff85e284a30a7412885d70bb111962ec829c88770a742f285e287d3048c033437388fe0d9c170436d824603d2133c37308b20db2026c1f9028216542c984a504ce0132152c1411895074e2c8858f05560a940e9437b82e2055a0a0c2a50b1e11c42c885650ac60aac0a040278b26163c013837b07d2123c3ef441d824603021f4c5930b1e0dec3bf43e5824601b21efc34b06290df61de82d8860f1b3c01c865e860b069c0cd42b785d20b0213ac6690cf2017c32741e3890a078a137c05b00ba1ca2119c11100c508be097808d0462033a115c09d04ea04320f7c30508ca0c1a0f3c58d0a2506be0f38510821b04dc086417787e2110c1c3846e823b04cc01c841f021103561198176816f120c61e40b58c1a02ce30085a8813f07c41c1807a813716cc18140898b660c02042c1a5114901de31580738c0216fa014c0290e1a1bec07186c6805300a43a880df0f95) (ReplayFast.packedGroup 6 0x4ec04881390c7204dc321815300020024005866d055e0aa415982a30ffa1fcc431885901da05741ca80c90ce6106c1f38099027604e431c81370c8604ac0818697046205cc13080cb032f16bc2d34099852e0a6404c810882bb04ec09a864d026e190c077867701be215a064c2af02a6002415482a30566002c42c80010ffa0244336886302ba05ac42e816702ea21a423d8161038605cc09d81350c9a04e431c80c901da1fcc09b864302560e54339841b0d2e098409f810900e608ac13e819710c103b609d81350c9a04e431c80bb0cea029c42a409182a6002400080910ffa03b400c82a9055e002c15982a310b219b4081886282bb0aa415782b305462164081c13b026e0b04192815d028503b60a980090cda024409b81390d06112420d8091020604e409a868d026e1a0c06f80dd0d361a8c2ae86a5057a01cc31580ec820704e409b868302a60024048866d0892106c08144498586218a081c091027204dc34181030b7a10642dd85850b6e0eec0a9800910ae04d434683a50892113c34a811f053601ea34ac135026e03bc205886707f604e4346805b062903b62ae86a5017309a42b7409182a619b405c800b001200040768139026e1a0c34a809105851a5615782a90272085434a4697827604dc1608147064a05760cf805481db201c44e80ed048a008c0b3816b02ea22b446d847b02c6085c466820b040903b609c81350d1a04dc34180ed0d36037444840b982a6000433681350272057440380c5003221d405c82170d2e055c456415d82a6002c00480010d3e05722d2c5510bf2169234fc13b026e0b0419282c300aa023c349c19f028d0576157813b026a04dc15981391002031400c886f0172057435a86cb0312056c03286930dad057609c81351002031443780b900320abc09d82b3011605743b787350312056c032879f0d27016441e415d855e0aa410a41538cda04d409b882702ba054c35a878d027604d40a9864d02ba1a4c3368827055e0aa415982a30efa205234bc139026a1e2a0a9c15d0cda209c157813b026e0aa415982a30ef2054c3bf86430ee21a4c3fc80050d3d054e34b81528d3f1ddc40e469782ba1de43368827027604e434b87f900661e343ab815b0dc91a5e3bc815d0ee21a7c34b4779902a000c3fc87710efe1de23c5c22501711df6007877d10391de640a80030ff21dc434f8779040a20923bcc66d0ef2209a34bc69710491dde161808f02891a5e04582048d2704ec09c8167003200cc3fc415d827604d409b81390c721a0c34681530d3e1ddc34b869302ba089440b80af077a0b7c41482d5027604d41a5805b00ce204a3bfc135026e091406e80ed10351a7e0a982170d3e059c389c48502c51a7e09c8135042e02e440b871302a61a7c0bc800f0ff2180c40a469f827204d410b80b9102e19b441382af05520acc151881d0f161fe400188150f1a1a343bf80ab0d420e5434f809102891e3604682c28f1719b441382a305660abc154881d002e00543bec1450ef304e409b820700a60282389c13502721c4c052869082a70abc09d813505520acc151813910421de401987f90efa2054007881d02d6196438986910eee054c10b80a50172205a3c4c39f040e02823bbc13b026a1dda3bec13b02721de401987f910421df43488171105a1e1623b87838aaa12a23bfc139026a1a3409b80ef0d46037c40d477d8ef204ec09c80330ff204d406288170ef70f5405d4779904204d409c8775042e02e440b821d10491dde0e1805900ca204a3bac16702ad1dc609d81370272190c34180190d961d5c0e186e5042e056c0a988208dcb04e409b8683026a1ad405c86e5014a205a3abc137026a1ad409d87570c8519b6157813b026a04dc15981390026001c0068011102a1fe433686430d6a1a0c0628019102e1b2c05c818902b61d5e03287750dad19b6003800d0ff219b40b387568cdb001c00687f90022205400982af027604d415482b302721dc4062808b102e02e410a866d0e6a1dbc0c4815b00ca1e7c3bac05910251dc6003800d00461fe23abc00d002600443ab8771102a0a8c15982af0552207409c8215104a082c34a4771902a0abc09d82a90116006410a866c8eaf205415782a902721a4404582150edd1cf611d8162884f08fc11b8162854f048c1b680ed084e04320dfc2fb05b906ee0dd82a7037d14ce1ad8c4c83cf07c41c181e6819b08d41f680cd0a6601f238fc059050a048238dc23903e6056c0c8470f846a04c21fac3f507de0b7a0d8c1b3036201e22c7c4870b1e0b841f883088b9712042e547038e061c36386835706b62fca386cbff06aa2fe2275c48109d51c0e52b8a4f06a62942380c50909891bfe19682c4885b10b408646a985de0b02353cbf505d62fb21a3c17b08f6058a1a1c34708be0d0a327c2eb0581180e0628022894312840c945fb88120e722e9c18502c116ce1ab83148b2b10941a045938906322a2c8c16b02a9163e24382dc8a0311c426a84d10716145227fc3ef0887110c15844eb89fa14142e9816089970b5c0118157077a030c10b80be898308740ab4497896e0c82248c4b30c49114e226845108a609fc327446f87aa0e621fcc3370d4d090e1fc824301b111ae26584eb0a25119e28f8513092e317a04cc0990195116e204832086ff11d428b84fe86e31094214839a86d7))) (q (q (ReplayFast.packedGroup 6 0x2f40528883110e14242aa866e819b13d4039c4f908e5006609d81370062037c3208675026a0a6c143811702260a1414080290daa1b8c08485390dea19dc1c180cd00321b240ad8581058d00c6018846d056601cc3e280cb8a260286248851e80e704e4018869d00e61f1c1f68235014204dc379813b0ce204d43a4812b05520acc0f883830cda15e406780cb04c2099407d80ff0f561e1c2cd801902921dca067c1390d3a04ec33881350e9204dc143811702260a141408029019a1e843d881fb002e006438d87728197033c1c181f1091e08ac07e81010166133c04f81110195033e0f8811b0232045411580b3099e19ca039c0a1006204e434e8137027619c409a8749019e01cc1188229045a1dcc3d887ab093a14e43e28029070610f409c869d026e1bcc09a87490256149c29287c30af2106c1f38502814300c409a8749026e11b4159858d0b0e16243e280290af201fe2ac851309da11ca039c03101aa033c03981390d3a04dc379813b0ce204d43a4812b0456321426788c701421dcc00c822f00fe1f0a050c03101aa033c039813b0ce2127405083830f89035609a8749026e0a1c14080290a721ec2067c13700621bcc09a874904c209a43d585250af1028609c869d026e1bcc09a8749025608ac64284cf118e01fc3e1841b07ce02342478115019501fe2918579084215ba039c13b0ce207b40f88773093a1f12018c13b026a04ac32180a101ba0974328803108a211341f383eb07da1d7c3a9876500e601fc067843b03da07c438a821f0ec5033e09a822d0a4e1cda03fc1350c5a148c1244073826a04dc13c827f0e7614e40144031826a028406e813b0ca20974321812b026e00c438a801903da08c40398029025a1d8c2c68383032e09e439d85390eca123406785a500fd033e11881ed003204d409b82a9056600d401b80f9016e033c0e085b1027a170c06a4197846207b400c822b032e02cc106412d827604d4328812b08da0acc28984ef02121d64035872906ee09bc13d87f1025901ce3218231027604d406e865103da006412e812b08da0acc2c3827f032e10ec11580f90c6a02cc03f844b070615fc3b184d70a2500c609a80a101ba04ec3288643025604dc0fc8031053208a411a822d0e761d9439b849d0ec60e0c29c80290a7a1d8421c857b0c661684292864c8063028406e8135026e01cc13c827f0e7600a412d8767026a14e40188764858f0acc15181de84b715642a08472821311b415984f10a2501ce05080dd027604d4328813708da0acc03981e903ca07c405b87290ec611ac28984f10ad501ce05080dd026a042439b86430276194409581f904ba169c2d7822b0166006c039843b0bde18b412d85290ebe106c08e41098256028406e81f904ba169c2d7864301160424067411d811a047416083a684b7028412e80dd026a1934124c56f0ecd087e23682b3093e147a00dc01b0702033c106c0f900fd07e609a858d0b161d8c24e8764821304d405080dd02761944321846d0566006c3a981090b1a119c3b14109814204d406e86430276194400d8753002e022c12e8469025604dc2368463087608ac2f78073023a07e4084875f058e0c2419f8499021712dc239410988da118c20d8109006a0d2415d83a68143190c157813b026a04ac09b82b302721afc323827d02161c2c10f85250a461b84050870504b208b404783e70fe6065c366849d0e0e07c42d385af18f2033c1068017003604f425086fc832f00640f68197019d087e09b810b0e1604d435f827d0c8611b41598709046a0fb410f851f0e0e153c12d825904921b4c37085970d9a1234467459785520acc0a4454f826e04ec32381f107da08d42c5812b0876187c387450f9192230428488c4843f04dc384858b055204d435f827d0276191c095846d0566122424885510a26187c38381f10876096c12c86d30dc207ec2b58471029212920fdc5590059042e09a81370d7e09f4321825f043e1c2411a83ed0b1204dc09d8647026a04ac236810b09121544309861f190210ec0f481e503e21b4c36e870703f613c426b854f0051042e2c481370276191c095846d0566147c0858706843f15b410f856688cb12cc2b4421f84be162409a81370d7e09f409d86470c8604ac23682b3027214e429b86e7017a029411485810a261c1c43981f1049e1194287821e878314642cb83c08d0704ac0444681827604d432581f10e9519de09a81370e9a037c37b42ab826a04dc1554675826a04dc09c868101be1a2a336c269046a0fb40f8866d042616d421d8117022619ce04f80f90195042e0f8810a8cdb187c098464d81ba10843b34643826a04dc09c868f01ba1a1a1bac58b046a0fb41ba449d88da0acc24e851e825b01f420c812c85570aac3a742959126206c197889683c70a5427c81e28c73068c0a145bd87ee03622c2c1cf09c9157619b8320870f0b7c1c382e089ff0c841c28322889312bc2b9856886e310941a24363870a0dc41ce84ff07350af623c82f5094d0a5e0bd84a682e7077c032415d8352050a0a9c1670951040e09d813500cd03b609d813506c6019a064c2eb0121029e10e8158813315542964091827604d409b81390cda024432186390c9a02640468673014e0e54077867701be1e3444840a7827604d432681390c7204dc32180bb0cea029c3c688748133) (ReplayFast.packedGroup 6 0x3c400c8897111a01cc0d281a71112002c40d4073826a04dc0788019111a01cc41d8199027604d404f4073803204d409b80f1111a006c02c81988063155425140298aaa129200dc019026a04dc078801b005200c42c08897113214240fd8894806300c4039825d003604d409b80f10032225c23288990ad212dc449888d00fe021425d80a8811f16b4081408986ae0c42042c45d027604d4154846d05661d9c32a8721082e06f401a808500ae0d5c1b7875c80ff097409d813505660a8c25e8195034e1d9c32a872f082e021402b81e080e700a42c08031026a1d2420b813b0c9600a400d813701e2006444b846d08c622642848895005a12dc2ac88930e9e09a425d874106220d141ab8035010900a600d8019026a04dc07880ab0ad6159c44c84b700521d4426d80730e4d00a609a813701e2006444b801b015622642848895055215ac25b8567006204ec15982a304ba00a420b807f0cae02240f08057010a00d401b81bd0e450226446813505520acc39881cb032a222c3918609037101fe20b889711321424286850b0fea04d4095813904fe10d426d80730d1201fc392852506ea1cb2039c2b30546078408182b30546077c44b88990a12225444682a908e2141c22e813508da0da403982f5057a128c008817b0a4a215c44481b9111e082c0d2871880e7224c44b889106560a92014c899112604d43b484d90629006e014801b026a01cc2598089011e1d6a044c46d05660282039c0290036006409a813701e222642bb84e08053006c00c8135026e03c42b584b71126225c188832b052a0034448401b803204d409b80f108da0acc151834b003600a4055851311321db426f872b02060782014c46d0566032c1a5813b026a194c3b5855900e61cac035802880e715dc0e184e300e6226200dc34b003204d409b80f10ada006c44c8569096e02944494031826a04dc23682b30062032c3604031826a04dc0788019112e00c444c80890d8a12ec2b484b7112602a6188834b014b0d5c081883a813f070c0324089826a04dc0788019112e00c444c8509112a04ec31d838303e204e433f86bf0d661fd409581fb0d8e09fc21a807f0d5e149429486c30d760fb42cf407f84b208b41008250806304dc09d81350c76006407880ab18be13e427b86ad00d61ae4014c05d1075006e2b68464803300640558581003304d409b80310032038c07080a50d8204e433f801b08e200a429f802d0a8202f435e86b10152221c441850910fd00a6455801b803604dc018801901c604ec09a80e10c760294360838303e2163409c867f025601fc362841504be15bc31585a107ce0f841f686bb0d7a1b0c29385370d5e00a4116845280ff006c09b80310032038c09d813501c218ec05286c1070607c42c681390cfe04ac03f85250a521b0c35d8473046a0fb420885590a32168401485f904fe154411584890496143a03fc4630552006c09b80310032038c09d813501c218ec05286c103e2163409c867f025611b415982a30d5e0964116802f005215ac13f84b7045610ec05986350afe136c35681e100ae027c01a8345037a1adc01d80b6805f1564239401b806200640718137026a0384218843508661af401486b9005e00c409a8137086a16040144019827604d423682b30032192c00d838307021d2c233873e803704d400c80310cea04dc359801b0cee0fb403f84170256022401484350b4218743874089806219d400d867707da08d403f8135026e00643598417025602240188135003210c421987470e8600bc279808f89ee11ca017c53f0216117423683d106d1006e03f8135003200c409b80cd005e006c21884350e8e14dc014407f826a006409b846d056616342c385890e9600a403f874e805f04d400c81370d6600c433a83e707c20fac3a287470e7e14dc014808f0d0200bc293853d0a461ccc39c82ab04c6022c11682830af900be09a813b0c9604dc359846d08c600d401c802f0e81023e23682b3011d033609a813b0c9611b4159838307021d2c39f808f8936147a00dc031026a04dc00c86b3082e04ec3258675025611b415985a1053a11543158c5b0b9e084c2da808f0e96147c24e849b0e221cfc0f682310035023e0188135026e006435984170276192c33a81f1026a04ec32581370d6602e43a785230a4a1d14399822d04c2006c08e4019806219d409d8135025604dc06f84370c8200640148587014a1bd41c180cd019e19dc29185250dde1b7c20883e7011e0a742e783a4819f118c00c856b096e11c409d81370062037c32080a50dea0e0c09a80290b0e10dc33a846d046a0fb406e80fb09161bac06a81370062037c05280cf0de903ee09588ef0aa20ff418040dd8a9a04ec09b86410dea0e0c095846d08c6122425185510c3a168406ac41308221bb461d86ee819b00642b340ab896615aa052c46d0566032a00cc1370062037c23682b30032032c37a40198b0200c406f813700321b5409d8641086e19d4052867707da033c20a86f90ab211cc387853f0a82184c37886e3077602ac38f4019803200c421b80df0cea04dc15980cd014a19dc1f680cf082a1be42ac84730e1e14fc0f185410c261bc402b86e3077602ac09040cf806219d41f68235027604dc06f86410706163421b8682814b0a8c09b80df0cea0abc09a82a9056604e429c85370dc6)) (q (ReplayFast.packedGroup 6 0xacc63984a088cf11ac43d436f909616cc47641b984fe0c540dc8852836b31a40da41b7826a04dc36d80590d7106d61b7809108ba0abc09d82a908da0acc151836903be040c25181b5036e22f446488a91082208c0dc81d10cd601c40028802836f024425181b508ba11b41b7836902060acc15181df033e04ec09b849f08ce06dc47688b910a620d41aa81c9094906de23382b30546077c09d8137037206dc41f88130396129636d80390cd506de0db819889470acc04882a90943002c0de446788ce212c04488ec893f22c42f1884c86df16e424c836f033e2324469819711310dbe1b78499826a04dc0e9436f86de0acc15184d703be04ec09a8065108220fc421829310750dbe22e846d09ae015c1b78593055e0a8c11383d10906152c23985610abe00620dbc2af05520acc151849881230aa415981b7001a024224cc1cf03a222a20dcc35306ae212a048c1b901210f7e23c8c7283730acc15481b9062f12bc016409185660aa40db800900020c5c01a819f08d211b4184809107be0bbc40087fd028e082c40243df833e228c0a388690416233a18bc2b3055206e40cf84af11760c5c00c8323848a066a18bc8d907f604ec09a831711aa09fc42383df00cd0c5e45d813b026a0acc1518c7508e622b423f85e303be01944234051857604d409b82a908da118c151805106820c8c18b8498893b208c41288171036093c075432385520acc02881bd099a118c23682bb06821024191449b84ae006224cc01903a6095a247c4b7103d123622e813b026a11b4032806703b60da2245c3fb048a0062235c887011220e2233c2790cf2214a148c3fb18c507ce0b181f302c905f60be81d702c1049614880bf0249056e147815a88cb089c242816088b70f5430c4271877a0e620f5c271021906be1d8839a835b07ac2cc8097035a072c0d744578396055208dc3cd07390406080811a824f01940938068804705ac3bb802283ef0a3c0fb807888ab0314049411b87de046a229c32d0625111627f8445064508f611b823d0a59114621f82b0889b07240e88bc88897068c2f1402b8b1a00aa07dc4b701f5076624281d8870312dc1c0428789060a1a078c47901e1111e03183fb048a043c07a426b84d6095a221c5730ac510f623d810a887711ec0c28162871311dc05982fb071110e61f68400886f15cc63e4435862e134a219c57309a1100616a840102a90a7625b829c83b3088c0ec816488631554295415f842e059c0af4429896a319220fc55b0a61106e0b38782882b0e4418444138a2e129a200c1670cf50fb628384e487c3068c0cd43d983861bea1e4c62305850f1e08880b081d7044407543bb840e051a1c4c555006212a40fe8388874f155429743a5833e06621c1c5550a890e062598be084670d5c119437f8396029a1bac55b0a550d8e1e880a086930cac189433587b20dca190c16d010d097e07c825e863f093c62b4301849e067217cc1a503310bde2b885ba8467073c11942c785de180a15ec17504550ab61e88c60825f04bc0b042ab83921bea152c19f0b8d0a762078320853715dc273429986ae139214ac1a50bd50a4e1278c2c850f0f2417c82de850b0874627428382e2055213fc355062909f619a84e084030694100427b9492172c5f3427986aa0c42137c1a3028d09960d18201828e08040cd4127888e049a131c34b06f909860d4814684bf0ccc0d4804484bb05b431c425b838602da0e0c1c10a95096619282c484a30ccc162424983b613aa11ac333058108c619982b6845f0d6c0e88232845b073c0ce422b84160512114c20b043f05ac0a24213834a066a106c20b028d07ee0d285c5028507e60d285e283e30d6c16c41ed841617920f1c21d0d9d07062bb84e8837f06940cbc24f0335030e0618092832705840b282390325063e17682d4831b115c22f836883030bac16a415b83ea01e20a4c2ed02ea180a099c293024d04be0b385f2825b0ba415b83250c420c7a090c07b0925047e0b6816b1231047619585d4822f0ba408b411b864613fc22141198302058a08bc2eb123104260e586fa8203108c214832081ff0ba416b40fd878e0e6207dc409016a0d8c19140f185f60b7a071ca5106562952070c2eb0585037e19280dd85c60b02015c1330055035620f812e804f11e4013407b83e201ea018c477006100a623b80288173108405c40cf89621572066c18f055a0632065c4ad06fd02f623b82f6816f069c0cc40b5896e116a059c479037d02ae24382de809f10ac02740a985de0b0a03fc211029901ee1c1807b016a01fa052ca6514e20d4c53440a189060b82015c1f1070600aa04fc46d0566155403985148033112400c408d895a145c23a84fc81170f441ce4085895a189203fc1f10a2101ce2568c64803712c419d8320803304dc03f801b026a03c400c8897111a0694005888880370aa4159801b0372002c03f401b80fe00d40398019026a04dc078801b0276015432f86670c7a0c9413e8437082e097408385b70776148408f8401011222642c080aa80ff01cc00c8135026e03c4446889702760aa423684630566206c0de81a700fe0d1414a866080ff04d409b80f1003201cc15982a9037a225c446881b034e04ec32f86670c7a097420b801b086e04e431b830b096e10042fb859d020a022c046865d0c221992039c135026e) (q (ReplayFast.packedGroup 6 0xee41cc4129888204a20d5c1ab03322f640d489da83572e0c4e381a716d106660d281a313f5062e1c28c82830f145c27d417788ea104a0adc97105d225ca09dc6a702730bb41778be8826f082c5cd41358392072c03d4125824a04a2095ca8d034e26a203bc077020904565f7832d17f9040e08181a903462cca081c9c3034a26ea050c48701420e1c21f8078806f02ec06083f7006d006600c815a820300640fb40fb80320402075c0190889036600c80fa819300640d840278032009a063c019057102d600c82b4813f006412a4091803205da03cc0190561015600c8078807b0064241842307a20e1c22882e08073048c20e80bb006f08ec06c401989320062019c3d10c31006624f82a3006e00e4159800d18d2077c04f801900aa0e6200cc2a90546095c00c83fb007200441e880c9007a00cc449403d83720dba01bc039090a11cc15482b30546095c00c803d001a12c418c84b5063606f408181e1006e032201ec039001a00e4634848508e612bc01e805f87a217d201ec46d05520a8c12b801906e202441fd845d05660da424681e100be00de01b803d107621041278842813f04ec09a806480ab0ed401c4051896200b201cc05500720c94162839f00a20166204839a80a301641cf846d08c600e419f84af00aa01442b9852b013e134202cc05504b200e202ac05507f6006415482a308d5015602a88470072127c081834b11b20c94187405580aa128402b80eb048a102400c405580720c9418988d8807302d4048803900aa209c466813b026a04dc15482a31176016424c889104ae093c183818680b300e445d81a7086e237a02ac13b026e0b2a01cc49f007101060b38638807304ec09b804100720154165881a80ab00e409d813701220154415813b026e015433e839f086e30d4418404d8bfe19f201cc039065a0ccc4798091086d00e6020813b026a00e40488499111a224c18884370696225c12d806a807301040268091018e10dc0488115117a23cc0d381990086016401c41158122044c462831106260d2c1fd80370032070c122819c822730d4088c39f0cf9031e048888d11260c4421b834b112e096c01b404d909a02444208313086e0fec4288019034e0c8a019c03310ce213407c811101ca122c0c5404183b604d409b8091086e0104007804d117a231444d832d0352031c189404d801e01341488452809b04dc09c88f3113e09443c4826e8083024409b8041009a219c47980f90666069c368404d81b60aa4151845307f6126a020c091006604d4095813702721fdc45e8861118a0cb407c82510da21adc020868507420e8c18881e90356045408983770099076e09d813703ba02440ed8055105606740e1813b026e015409a8233102601ac1a58141086e20c2119c0330466315c41a8821055f12cc63541dd83b604ec09b824f0122015441241db827604dc1658822807304ec09a81370e3a1aac01c8648832312b4633418b8222039a02fc05f093a204a076c1a7032d0326412881b104620d4409809b849e08b2019c09b00be00cc192809110f604ec09b8055102e0cbc21b8882813700cc047c325016900ce02f808f10f612dc02f803318ca221a019c05f019220e401981cf10e500ce07684d700be032441c809b102e023c43d813b05660a8c0198337000e1ffc03881e10cd100ce02f809b102e032441c803310ee21d40ed87ff00e201841a5818b01ba11e416e418b88d211b42c78309031606420edc05f0136205c002887310de05ce0d181988067017c157813b05520acc151813906b60b5403082e300e21ffc019816702aa21c40c2866f000e14cc43a40ed80be026c40b8883016e21ca064c05f027604d40648873011e21ec03281db110e019c1a581c30136205c27280b7033a06642838883048a067c21a80188193017c047887b0136205c09d81350192221c1b2887300d6070c05b80731105032626b813b026a0acc15181728137017c047887b001a21d401a80c910ee026c1b080dd0c2d026e02f8873011e21ec01a800d019221dc0768839110e073c1d2805f006a04dc09d800d019221dc076883910e6221c0e7800b10de015419d82f91105023e09d813708da118c1858091011e015404d8473095e003419f409b811e0c2c048813b026e015401a805f08da118c159800d01920cfc43b857308f211fc280408f811e0d04185805f08ce12cc635805f10720c2c0488873027604d415982a310e207740e4865b01361c5a251c3fb06250d0602f881710e60c2c048846d08c6068c0d3886f110612bc2b984d500260d02250c135026e1282064c05f102e21d400080c90ffd128620580ee81d7017c448884701d621d20c8c13b027200cc02f82af05520acc15187ff10e219bc40b8839032205c403886588323017c15782a905660a8c3ff866f05de21d20c5c2af05660644002818a84eb070c0aa403b87aa0e7201bc13b026a04dc01d827509421e0401b86d88943016402e8754819311a423682cf0606032224fc2a90546102400c846b8932095a165c09100a906de165839a836b0ef416b405f826a04e43bd405b876a11ba01ec841060a214201dc13b026a06d401d805b007a192402f865a80b704ec09a81370c7e017c31d403b826a04dc01d805b00721aaa0dac1b5007206da0dac13b026e198c01e8644812306d424280910552) (ReplayFast.packedGroup 6 0x2a2210acb3f0a122d02081cb410522250206ec2f501ba08541da846f037208dc2398c7302050dd61c6855706e9040e1da8c6f0ab600342988103077508de11b8b1285eb017c06e429185da0bf2138cb2d05220bf211bc2bb076a100c13885e11275085601780dc8133001c17a8098805f00442aa83b504e610c41d38215005e08da069c0c501a61a42121c34b05c6090c18a423d89222cd41d68b5a830f05b40ff40dd81ba054c0c3823d078907fe0ff8144878b317c23984af08462d245a18b4716960f14595442388460cac212816d0bba0adc596442596b219e45a7442396ae2d6c5a8841d86a6313211ec15301ba061c62f8473095e08f45958b47047f04245a5423d8472096c11e4187961a2c4c1548b0f05d208fa046c5810a2e061c046834b0386100220dc21706770f54630425b86560cea11ecb5b158e2ccc0e580a7167d03760a98c7318be089c11e825b05ba03740d283ad18a62d2a1d6c1a5065617fc1d640dd84b615545958a8116520cac115816701ba12a2103c3d5040d0b7601683b918c6156c218425b96a22d6c5998353039610e211ecb0d162a0b745874227805a155401383d104b615242c18559047a089a1e6cb4108ae2ca21e2c50906a6072c27242b382d6115a0bbc3b50566031a06fc17701be0daa1d1c32b04f10b7e19682b685bb124458b835302810a3614682de854731cc592423f85fa317c58b423987a60a8c618418985c605da04cc4770aaa00b40c484a9047208fc2a3802f013108862428225073a152c2af847282a7054c1588b4d07320e7c1108b5508360ba4161422182a6081e0b2839c830702f42124165805a157c12d415385622d341e2815302ca0ef40028947083a05e6002817b00260c0a0b2cb1102ca2d14006801113822cec542826f165d05961588b4d02ca10845aa4165962205e41de83d5158a05945a280070022251c2178a8482cb05940a982210a7a0f341e2847b040e06141b680290952040417f83a304e505960a9847b05ba2d14211816482f3054c10b8183085a05e4389442d85622d344a38183042e054c1de8347083b17845aa4183883a2d145888b3b00222a14105818316aa056c00389468307085c20e8b4500220ed40a9847b02c6060c212c273042a0e9a211c1c3001a27040b98b2e883b108c588821705bb054c21d820785762cec15883c50606059c0a2820704160e9c1dc8a8482a72c840a98b5505ba1b3c20e8b1088472d541588b4d08430ef407f441d800a0dec4a342dd96420b7459d415382a62c8216ec21d07aa2b120a9c47702a62c4416e801316890b760a98b1105620f1459d83d5158a087400282bb0eea0c0a0a9c3d5078a0f345628b3b043a1554025894705ba0ee41d88a8500f208ac17f815285bb155421883a7040e05140b384a90aea0bfc03c428d851a0b7220dc5f51689104e0b08699005106be20281ae8807001c58643f781422c3c2428c6902162c5c58883f586a60df61be839d07f60c521f9c3bd0be90f5e174885e814b02941eb8c2706aa30821ebc35b06ae306a146c35f051904960d281a313d902ee09280ba81f70e6c07d839c870b120437440d387e6034a1b0c3b50bea024416641bd880606f2179c1cb016d01ae087806a85670bcc16683850be10a361eb82b280cf0a34135404f809e0d82012c3e500ce07d401243db876a0cfa1e7c079016a0f3c1ce43c387aa128c1ce433b8946022a050c48501160f440508398861f0cec18783c302ea2eaa1e5c4b508e50f2619286a8878705ac18743af82e2124a137c20b04dd08461088054875b0eec1d343a3876201e20ffc1ff02ad0e86637827f87f609fa1cbc3e307b61a821c8c221068d0dae256836a871f07240aa438d87560f141cb438782e2115a058c21d0161010602081608483090439e438382da08aa0e0c21703810dde1958c3505820e7c171803086e30e7c19f429983a20a620f9c1d7064607ca050c42307ea0282181c55508ee00a4254838f0605056e0ba8144827304e40ad429788f60a5a0c5c42503150d7623f835c86df0d9c30b436d88f6174a139c5550a5609cc1d340af849e081200ec2d7015e00740ab4345835217b2024c38d00920d1211bc2370a8d0da61ad835518510d960d481a317cd0d8613b84d486830fc41c8807884d32abc0e58a96825704ac0d181a5136901de13480b9084201da19fc5730a5612bc239853b07310cee187898102da2562018c431098600c2191c2230442015215cc2eb05710c7625b840906390c6e17582fc810302040934319843a0dea099c067026601a2187c94d16f605c45af4309940206944e441fd86be0bcc16d41898aaa11c401884a903fa0622183c4af0885061e23a818685c30f2c1d7807885970c9421b423385d208cc07f42b984660b5a136c2eb05a60c541de824387f60f22086cc8d06da09b408640bf817e090c2a442b588ee106a159c3c300f107ce24281d903e60152158c48305530f441ce82a387320b841c3843f08460fd403c4291927e2cb41768b3084b711dc1c140fd8666069c26440f5875a03f2077c0f501de09b421642578666193a0edc1db02a909561ea85fa847708ec174860a8477177c5a74233877a189c16141f787f618120f4c16d028907861db867c83bb0ee433e41db80ba00820dec3af073506e65618b0f169e2ce40f18b1e8363))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc078411d943e29a40f18a5081e30a8c06d8a4f14ca05b4260822f1439030e03180d901e200445318a590c5e0284533403d800e018c08e80c300c600f40ed42179346078c4cc41db949e0376508838314c9030e061806301ba00f452781bf0205047601e8a5882070c5c53340dd94860f7c23c811d1491030e03180d9007a298a031c0630186036408180dd050a076c17a85a883b70a6c0b58157042e13040ed8011044d0a6e211829b131e264c0f186cf083624da142c0d900220a140b581db02ae130410b8423044f2bbc19d8226850b036421184910509037608180c301ba0c7c158898902da0c840f18157131a106c49a42ab885a2f62081c0630186036408180110556076c2118bea8557108c4ba406380c6037406182ab08460ab418fc16b03fd0ab615683830562249a156c31f12d50aae0318423020703741558381071a0dec10b82ad02050e362dc8bf48703021c0b5838f17910aae06e80c3055625ec2dc897285570c844bb406381ba030c06c838d0776018c1c0816b04860aaa1ddc0d9018603741fb838d88060e040b5822b05622ac21c0c98f070624a214dc0870642263a06ec0c301b203742118491050a05ac043838f070200b2142c29b1325089e4bf80871825037606180d901ba0a14113849108ee31cc1c683bd07aa0eec49a808715f90e361ce85f507f616cc143cc230c5e3032142c227130e021c20940dd844e03720bbc47902ed037624880c301ba2fe2113c479029e089a061c003018508be06880f5079e11640dcc3d50175030e1178287078e108c06181b9007a0a140f1838314f10a166348c2083730a142d981b907f6022a061c31f01b60f542378c69073a0e7c1c684070416030c05d43c78846081c23b8c73007a10fc14283c6887f2b7c53c81ed15f510d62488c128827124460f422f81b210d4117841318d20aaa117c47718e6081c248829b045e07e461444358002036401e8bd5089627e21fbc06307ed0a1e06c8435050d10ee2488bfe886b108c5e181c902aa05a40b68bff17f607e40428bfc845f2b841178be088470d541be4287884600f604583d1050e00f41cc442f87a206c2211c103000e036421180f1062e2fa43178bf6885b18bc0fc8bca884b0d5c015442397e603c61e880f087ef2fec5ff816d0485018e1ad81d1045e0c8462782d900c60fdc57f42ab97c20aac613441382d20c845ee440397f610061558bc2853711dc1ad81d1189e0b642008217077a141c14d854a87ef085c1de810f01810e9e0e483a6878f124461181f917b50bc610f81e905e10eee10e83c6850329340fc8bee82d3178c1ad81a50057072c2f183bb071e0c8462781a1050205a42c2802b00c10f36008810c878b068c6298bf08777072403143b998d22fc21d9cc69155d0e9e37d82f918010e365058a9d06422a7a1b1c1cb02e50d7612780e882bb0d740b6838302ba2f1a1aecbc517c60c761058260826b124c09a802085ff070c03442f5877a06c2170c40918dd09c62488a6084c712445e9425b92f602144bc4249877201620edc16b03020bac0ed424388fa098a11fc5fb00b20ef41cf82d9058a0d2c192831c847b0e7c1284237873e0cfc600421597ee2f040d28bc10bc6293a0ebc39f067e308a0dccaf906422872081cbf5149e0aac5e040dd949e25cc043c16b010d02861dc833e80b7028402f815301ba040c0eb805b0372121423e8b27163a0d4c0c78007127906e60b6847d079a06e423e823f00220e0c11b41b982da2cac594801104562a0202dc15300be028406e810300b612142418b1e80b7053c2418b4300b606e20ebcb47167a004454381d7090a2c8a0ebc20b043e001c4a441038206075c10a848508fa10745934215820605b423e81ff0799075e0818485090611f45968b1f02122d4a081c483169e11f41fa8b5881bb028402f815316162c4c2418b0f090a11f45848b17070e0d4c49d8c4d0805028623b805e8103090c637405f8102054c050823d01ba00bc0a9805f18e6040c0eb81a50429090e1fd8c3e842b0044003820d123d075e63980071295040e08181a50bb2051c1058011150d040e5a88b5702ea0bb431c818f10be01ee249835300f6008206ec02f00be0374003893e81bb005c1388c5f166902065948153014231cc11e81d701ba017c59c8b3f034a00bc59e81031282317c59f8b41042a0d4c2f584e50b5628940e180811379040e00b8c5f020508f61fb80dc8103076404041d7844203720ddc35d05c2031a0bfc1d702fd02ae17f84128143028405580dd161a31cc5a48b47165617644a181a5037612cc2c085c709d506ee5a48b0d165606945a380dd02a62d2c28485eb144e00040be8343137e06ec2558460815702845868c7316922cdc16e8a8303da2caa050c0dd07ee02840a9824318e602ac11e82f509661604124862f04b50bd60a982f506560ada17ac41d16b5090e63980ab169e2cb45a881a5065631a43808b5281570f441b18243015508f63178b56814303741fb8153014231cc3178b5107ea08f2110c3d504410a8e20283b284b72d5c5a883d71455037606e8b0904b62c646398b25034a004453f820d1635096e06e82f5163a054c151832b04b60adc58f42f581ba2c8c58482f5005e2c7217ac15318e62c941d68b1884c71604259815702aa085c0e18c6104c6141211bca810212) (ReplayFast.packedGroup 6 0xa405981b1037207220edc1030c5e27820e4c0d900b600040e483170356065a0e4c10313b506c601481b1037311e417d81af051906c6059800113ce040e19681f708a502ce05980d900b6031c5ea824f0426021a07fc1470352021a059c0d90166037c634897505662ffa06fcbd5018f11e415440b381b200a4059849101b200045ff836313d102ce5e68bd507be02cc0008bdf06be277411e80c681970eb44c540c381960a941b540bb98d22632017c477005d00de0088ab6805300a406c803700c7016c026c3b50cf900a601480d9006e016c031804d01be030c05d867d03ba283c1c183f503b6297205dc0c3009a036401b805b0052018c06f80ff0362186400483d5017503fe06e861907aa085c23b83ad18e6269206ec26f00e9030e06c803700b600a403180c303ba00cc06e40c3809a036401b805b0052018c06f80ff018600240dc40c38416087c0a381a50206000406141b994220f7c11340ff81b200dc02d81dd009a036401b805b0052018c019899f04de284206fca5b0066298c06f80ff14d1037e30c83bd01be268400481911425037e13781dd14250136031804d1482036401b805b01be291c07fc4210c31037e06c803701fe016a026c0df00c6290401480d9006e016c07f804d0c3200241de8a0b032308ac0b4c16703220b5a07fc03314850136026899a81bf018c06c8a4480c706e40314099957601cc55e4087862e3072031c0d9006e016c0318bcd0c320f441de85a91795018e06c803700b6018c01480870132037c1c1861900660ef42d48bd681bf077407f81e31539021e031802901b200dc02d80df010e08ac0b3803302d2217c0c8c2e30f0905a623b8c730555021e0ee80010922248c0438a9e81bf036401b805b00c6026630c83bd000225a42eb803317a9018e01481910052018c06f838301b200dc02d8169179e013404c41698052036404c802900c6037c06c803700b601340b4802b179505a61058479028e31cc0d48bd081bf00a4031820b01b2072422589f303d2051c0a289ff033e0c240b384af01be168c501816913f107261058099039207a45ee41c98416051c0d4831717bd06e601481918392067410185e882570f54576409993b2277404c818713bd026631789e109220f7c4f183f513b5018e04c8062820b0cfc5ec4077865e06a426480770089026606c803703ba016a026c32d0099018e04c89ab01b226c40e4819d0bc609140cf806302550266225809881ff064407f407583460cb42298147008a0b141608411041204141f180748133036454d80d9006e026402d4191952e0f5c54e40ff953229d41e98618813300ac0198a988057186c2d44029813228fc014802b01322954529816d0bb9026601580d9006e016c04c816d08020e3c5e3867d076a18bc5df4099805200ac1d38bc4805700a406c803700b600ac5298619077a28fc04c819107b6293c07f8a4c813305b422b8a56811712bc1f6843280c711243008436805700ac0398062805700ac0148bc5011616040c8830704fe2fd2045c4b9084a300a031c44d0df500ae01480d900c500a624883170116036401482cf0e0600ac52b8a3f14aa072c1888591065624440038a4c805702640fc802b1809026623b844d08722f22014c3170052295c51f8a5503960be2014c08b062e053c10a80290a0e08a404c838905020e3c1d681b884530a645e44177977e00344eb4029845205dc014422997920e240438962837305ac4bc417782ce0e3a045c0d9006e016c2068619077a2f0c528808b02ee07e45fe417797e6021438182d882b3072c0ac412998d22afa08fcc69160904765558007125503d66348be481a32fd42dc8c0280c7100c528403d856a130201bc0d900c600dc068803d01ea0ae408e83f5002205ac1218a60823b05ac08e85f5077a1784529822b142904765078a5d057a293207aca690572296c528811d0706284c1db846e807b03d401b8063007903d603180d901ea0b7450940f581a205ac03180d904562942068c0f501a2018c06c82dd02ee04a4008811e8253028431782bb14aa04a40f18a6e82ef0b7408e40f580c6034401b80d901ea04741fa80bb023e31a4003891c823f05dc50d40bb817608a419f839f05860b14174832514a610dc105869281eb018c01b80f5007b0fd401e862f08ee12440178a6081eb018c06880d91426287c528820b043a02bc52240d1845e00dc03180d901a203d41fa8003023e090c48e40f581b2018c01b822f01a229a40c38a5081a30a8c07a83cf01a200441fa827100060a12068c45901b6245c06881b8850b0fd4317891d010a246a117c06301b200dc103822f07ea0a1423783b518d2298214dc3a9079d0a1601b806307ea08a4237839f00e60b0c1748a70845318bc15d8a6f044e05b4114422f942629a41c18a5083b712441da8a6083630fd4317803d89220c5c539403780c6036401e81b1085e00da0bbca4d03c62972094ca1b0c5e288201bc1b102d6005c06d8177006e02ec115816b1432294c1e882c70bea293205dca07141a078c50a403798620f4c2038399017600dc2de82a1025105de0d8816b02ee0f7c0ed8227045208ac52642298c5e08ac52a4227941e18bc50b41db942608a452841b1863e293a01ec063007a0ac448a40f187a606c2061c91702ee0f7c489862f123500f6031803d0186)) (q (ReplayFast.packedGroup 6 0xd3428e81430df6124c0d081ac8147002405180d3154502c61748975083a176c4bd807312f101de17489e9083a176c03b409381262fec0b582eb08ae176c601807318010266017802701b22f0c5e2841d17920adc1958073178d019604c825d0132068c032802717da001c2f68976813301945df809912c60d141ed8bc6813301940038bbe80cb026412e8064813300bc06c806505be2f0a032c02701b22fec196862f046e0b12025c9b3000224aa017c2b10096011c01780c702121764032404b808e0974017404785622f02017c02705622fd2011c027005e2ba40b6802315b609744db800112620e1c1218aea805f00a406c802f02da026402d840d0cfa012c0234099804600bc0598099005203640588099016605b416780d1001a000409c84cb12e103464f2814307b60492058c2e901a20b54160830d016103464f48001057225d2059c25d013302640bb89d700020ae44b14099813202cc0088099177d02ce0138a9502ba0f6c5df409985be03645e1402f8046009c5e2802f13d6024c00682b917d900be01480d9006a00bc02d806b881a19f401fc04b021900be06c802717f600a40178aa5007e00445f6403f865a193c0018976805f068c07c837d02e60d2c0e18c37007e0c34037806b01cd008e04c8027005200bc01180b315d22bac0b6836f06e60d9c1f881bb15b618e44db8001082a0f6403440b38052009c06c823907a630c423f861901a20fec02d80b11791008e0138ae5178202cc4f380c701aa003409d8aa100462fa2059c02704ba2fd2017c0b3021200ba063c9e7000225ca017c0b30052036c56d8bc107a60e641cf80c7005e02a45df40db81322b6c0148bc107a630c41cc83fb018e114c5df40d5801203c44f340c7986210141e981fd053502ce04c802717ea2ba41e98c3107320fec1cf831506960b6c17182c905862fb204cc02901b202645738bf3066a2ffa04cc09901b204245e140b182da0c541a581430df6070c0ca8c5500d9026601380d917f5024e4f5800112ed02364ff8001131d01de4f6807313dd01965fb807317f100be0598962804f00bc0ee8026809702746464027805e1034637804b005e19f41cf8619077a103401480d900ca026401380770126031c10583f503da025407b81d3191a043c058808c818f07e449240938cfa0e7c30c83bd01b6175c049820b05860b641fa82c5028e0b9c1728351012a124440880d4812718641de867d073e175c61a820880ef19f41cf8619077a103406d8001021a024c03b820b07ea07b404a808d018703dc10e860d03a501de53b89ad0982029c03b82d702ce09a40c48aac8127024c10582c304de0b641fa82c5028e0b9c1728351012a124441b80d4812703744d381690981009e04c804b01b200a401780650cfa0e7c30c80c30126009c06f820b018e1154019897c818f031c57640df924a05ac0fb40278146009c0954093805e19f41cf80db0126031c0e340c38cfa0e7c06d80010372030c553826f13e1030e061809384161bfc04940c38dfe26ba04cc04b01b200a401780650132030c06f83f503d1037e30c83bd0cfa0e7c2eb8c3507ea096a061c02f018600cc5f440c3805200bc06c80650cfa0e7c0638973186a0b1408385ec813319f41cf8619077a00040dc8099018612440f140c385b2040c61a82c507ea0d2c4f68325018627ba04ccbe90dfe279a032c6190cfa0fbc1de80650132037c07f820b059e089c0a240ff9552175c49440df81be082c10f8033130d037e0198ab0813318641de8beb12ea031c2eb8bf280cb19f41cf8619077a000403281b901be064455489b103460944629809881bf27e4558820b01fd01964f481a318a610ea025c02f081a31bc06f802f0c3219f41f783bd081a00a406c8215042e076c114816b008e019410e804a80cb175c56e404782463234086804704ea0192114c2cf124608ac113c1670605076e0178619077a037c06c821507ea076c1314217977e085c00085d712c5085e1cf86ff13ad085654d819117850436646842b0219037e017804d005e037c33e839f018e2f2c162832b08ee31cc5ec40df81b2037a109cc6915f9082618b892c811b11dc0464025824600920fcc16b0b22090c13441f7952e115c1d941e989222fc20e3c31f124d041e0cf82cb17ed0236579808d15e902ce00089d68127051c16281a106520c9c1618093012a0fac08382f705e100be01780b283630f6c61440b3836202cc06c805b038e0c5c0fb81e9177e0c7c4b241e9837e06942f68970838f03640f483f50912000418b81f706fa0d3413181bf034a0be40cd88cb0c1e050c0e381c5049617f426241f797a2032c5f741e9979a07a4000897f02d6115c21a41e993e6068c6298434836302cc06c805b03620fd431782b903ee07a4065825a83ef18bc1fa800103b6040c06589ed010a27ba0edc001062e076a0f4c96f010a25b20e4c10313c506c605980d900b606c415c896912ea06fc18b8990836300040d881c90922032c5ff41c983960a4c0b989e883630c5c00189dd17be097c54d40cb860207fc0cb8151027e02ba059c0c70362036402d80b301962f2c5f4830103960722065c49103d20c7c4b3847718e6032a0f4c97317820acc5fc41b1805206e40d841e3977e0f144f241b18362036402d8bcb000227c40d1819717d107262488c0c8363) (ReplayFast.packedGroup 6 0xbac5e940f1881a12140858c6f002a2f3400080ef807e25a204fc1dd18d20074242809f18e619f41cf8619077a31a4242804d002a000407781fb185e2b044cb820b08a903be242810b01de07b4554803f125103be608803f1321027e634801d090a31cc1108485013e07ec53e409f844231a4242820b01de17941fa8b06802b103433e8619090a00540be809f01e610ac13b81eb0ace14dc29640ef8416042c2f28b0081d30e145f740e782760b52012c0251709039600e8b7e807f0bac01f40df982207b455440dd98f62fda06dc1fb1809033e19f8437073e0962062c48503f502fe1a985aa813f1214129809f0646046205ec32b0c9d01060e18040815b30640df8bd281570e7c07040a78962207a02fc48500bd01560ec8083017a09cc02a408388f605fa038c18501561e12030c2e905d6263a02ec23b0581009626b8025003a0ac45b8805d16c201845bb8b69056203645bf837f159600044e3806f80de114a030c00700490176158801d004a001c5bb848f16fe121463982b10c5e2e0a012c01d05622dc44a7802516ee0174517806116c203640e88b7f0b66029c1fd803b159501861588b6901362c3c33e839f01522e040258b830c5e03645bf405d856200740128b7716d20ac45b8805d16c2072c180837f161e0674565840d0bcd0176158894f00ba2e040308b7f0d5202a419583711705018620483c9092d0176158804b08f62e0c0858b7f03060e7c61a4025803a0ac44a78b7100c22d8406c8b7f004a28bc0e880a705062b2c5c083d508ee0172012c2b1003a2da4158801d00c22d8406c8b7103960dfc1808acb161e009433e4061803a0ac44a78b7116d201c4517809b161e01842f54071803a0ac45b48b7100e2076424283db076a2e0c33e846f161e093c0ce83050386271c041819280e30ed40c1406196d2073c0388b7f06ae018400689c680e3103c14e80cf067206aa036c39f08a901a620580fa80730d4c0cb830105b20c5416a8311039a0f741df83fd06f212fc13e401d803a00e40348b7d01b200045c58103139501a65be82b912a500e601c80d907ea2daa031c3fb0b65012e23d8c7280730fd401c806301b22b345b982b912a200044e4837f16c6012c034805a80970ae44a8800113920dfc5b1867d073e0944025406b85d606d41ce406384aa2dcc12a80631462073c1ad830100da016a031c25516e60954031805b052608845b1406380c600040354063807203641108b6316e6072c4a882eb0602016c01fc1b50c3100e600e80d916f1007e0e18300803b001c00f895316de0b845ba803f159e013401c8b67043a0fcc00e403980b6093c242800d13960c1401c403f803e2dd45b782e1007e018a037c3fb0075018e02d824f001a036c1ed8b8c807f007c170803f1716018c1be403f802200fa031c01f16de0b845c5834b06aa28cc00683e507d200440e181f5033a077c122829f054d00e66398b8c804b0ea40068025072a00e200fc081003d00fe242822507aa02fa00fc01f05c22dca00fc2e1003e02045b5401f81020b8400f8b630526018a00fc03f003e01b40a98069001a2722036c61b05b1007e1ad8a3100e2007c5664069849e0c14025cc7b1711007e006801113922a2c00f8153049e035c074401f801a27240088a8b018a007c0e180b7033a2e24122840d0cfa12bc07981b70095007e1a5806d00d2043c03780ad05a2007a038c00712a100fe01f80dc80c301c403040dd87e60b6201fc2cf06960d6c518800d13920044545803f03860c0402d840d004900fe1f2806d02a6043c12780f901c9009601f8123002203bc1e682cd08be063401240db860a272a06ac337037a035206bc3fb18dd03561b083f881a70d6c16a40d1881631ba066c2ed02e20b540108155069601bc17f40cb82e20bb416a815509ba0eba061cc7317a102ce2d98357039e111c11640b1865a0222051c1a30bd50276101819c8107020c09340998482035a04ac2511405024e30c8152811b04440a9407789222fea03ac20b15250196566802315ad01761ab81d10382313a027c5ab065e02dc02e8042809702740274033856205e2017c3ab06e900a61f38396804704f4011402782e20bbc30381350505008e0178023004e03645ee8029004600bc01383f501e900a6011802f004e0ac45eb4023805e009c06c80290066008c032861903c2000c1de8c0f0bae263a011c02701b200bc0148023157208ac0b5826f011900ce0148027005e03641588c1a8053008c06c80cb00b6077406c80230052032c02d802f004e116c206867d073e0fd4094820b012a03dc0798245040a087408f4029805207740324029806600bc011802700520364025845b00b5012e18080770396082c55f8335156500ce0138023005e0364049805b01260264019804b00ea0472019c67d073e18641de820b012a030c019409982d61304019c03315f1024e127819b00ee082c09f84c114f501de18080af02a207fa032c0d90046032c02d402f830e008e017802300ca024c04c816d00ee0bb42ec81430d9e1bec24a84930a3614740d0821b0c2a06b4227813080ef02640b6809300ee0194051800d01a1028e4f2800112e1026603b8065004e2fb400689ea812701dc032817680ef019401782cf0046009c06c814f05760264049816d05d201dc00080cd03de02c462680a30bb6))) (q (q (ReplayFast.packedGroup 6 0x25d4034c4b100d1019e01b801b00560174033809f12ea2ff42488bc30bb22fea033c06100ba00dc00d807701b2019a03bc97912f60a544b14067807e2faa030c037074200dc02e801b0bea0ed400880d1077a25d42f0818317f50176030805d003600dc033867d03ba0e7c03b8c7b00f6038450781ed14bd01ee4898c35123501de487803f1481019e026801a80c3006c02e803701b2245c026803f14b5017600d80370056006c01b8067009a036430c867d03ba0ef41cf81f100ba0e1424880df00c20b0a02ec05d03da2af2033c01b006e013406c80ef179901760478c12803f102c035401b803600dc00f805d14a231a4052405d8036007c02e80371222019c0838a4c80cf035452a85d9087a294a00fc05d003600dc00f807b00ce029c03b80cf05d6217c05540778bb202241d1807717fd029e14a80b280cf25d44b8835506220c540a0832507f625e421b844900ce0c1a03dc2cf01ee31a43868bff01ae0c5200fc03700ba006c00f80a700f5033e0748bf0814f10f4167813b00a501ee4b884b7087a04b44bb401f81aa03dc03d809f003e301203dc0a70bd601ea059c2cf06b602bc073804b17dd029e0d1800d1201017600d805d147d02961fa8a5680bb006c01b805d17860d540528bbf0302258a052c0f718d22f22044c1e917d901ee634897a80bb00dc00d896300ba2efc17580d3013e2f2202ec09f01ee2f22029c1b50bf5007e21e800d18d2300c02989ee8037007c00d805f121a10f42048a2918c60af4504401b803e00dc00d805d049e06fc04482cf014e0f8403d8c69015a0f6c0258a5d014a0602056c3f514e5029e63d8a6a8113245c48d8385032e24740cf82cb0cf101ee176817500f6063a02eca4518d20fd4525401b803e00dc02e8409087a318c6378089081206fc083891b1216006c13788fc8113297450782bd122501764878409087a318c52382bd1415007e01b805d00be02240df80a7015a0d5418a819707f6067c6318181019e24b4105801e815b029c0df809b015731a404740a7837e026c0538355062a0c440cb83fb064a067c6378437015a124405940a798d206c460940898156029c1aa808904da0376634896e811302bc299808912d60cac025896c814f25a405780a6815702ac1fa8c6917a600441ed800d01f502ae5e680f7014f31a45f0408f9852264c055833e80bb00dc05382cf01ba10f4047805c81bb102421e8c6318de2d1c54182bd1285029e01b80dd01fe041c04d809f037e0b840538c1881ff026c0df801f0416027c49780a1132d037601b80dd01fe041e047864e81ff00dc07f810717a612d463b8bcf057a178417a8a96820f03fc1ad818f087a2f3a07fc011001a035407b809f01f72a7c4f1820b06ca051a07bc3f303e1037606e809f12dd037606e89650a6610f44b540dd8022003406a892311fe0c744b640af86b6060200fc01f015e057c0a240db85ea07c2059cc15031e260a04fc4810795014e0d485cc806f014c01b82b116e1014e158803701ba0ac401b8a4f00a606942f5809e81472fc414a8bee806f0ac42478037145e2dfc6348063970a00940318c6281170d5c0e7808b033e17aa01bc48f0562014c01b8a630146016c206867d03ba31bc1cf8a1114b21bfc4cf8001122a02a4532804b03da299a051c1bf18f6299a01bc48f0562014c01b80a301b6012c07b8c69001a02cc14340f7983a31a40d285eb183d036e0518037091e0ac4029804b00b603dc248805b001a036c04d862f184503de634809b183d028e63480a281b7016c0df8c0a8147036c01b848f0562014c000800d01ee03ec051833f073e02cc60680a9184103ee4c6829518f6262a07bc05b01ee026c0cb8c0d184206940eb80a881ef026c4c640db80a6123c15880f709020e1406d40f980122ac207bcc1f039e0be463d8c1c814702cc61185d9184100de24782b1006e028c4fc8c7b13e203c631789fa81b707ec60e40a380a60ac401b848f18f6028a058c24f07c1028e63480a3009e302c0588c22814730740518c1f090207ea051c1cf016d00de1588053006e0f6c0cc85eb18d227f201bc2b100a631a413780a3006d027e6348bf880a7011c02982b116d1014e04f80d90562290c54c8bd500a6036c105815b17ae11ec62f8bdb01ae16ca06dc00712cd027e04f82b104922f5204fc0110562014e5e5862f18f62f6200ac015090a042c0298c69013e2f0a029cc69003a014c00a848518e60fd406d405398d20054242810b003a03c44f4800d00a62faa078c48518d2010400e409f87ea2f22029c2b912ea00044f48041808205ca00ac48518d20074085801500b6027c02980f1001200441fa89e302062f4a078cc6901e20fd45e981c900020ae44b740f1890a31a40068c7307ea2a7c5f38c3913c5014e242810b013e014c0088bcd0572000c4b44053890a042c04f8c69003a03c454d820b01f22f3407b800112d20bac0a48bdd00a6060a07cc00d01ef31cc4ee826117bd03c6110848502162b8463483f515c5027e242810b002a016c634801d013e00240788009049e121408581bf18f60f84500409f890a042c00a805b18d2007404f8c7303f60c040e1816107ea059c1158ac081e331cc12783e103f60fd4502409f890a042c0df8c7315760c042e0822a802b027c0ee80f118d218641de804d002a000461782d712de) (ReplayFast.packedGroup 6 0x2e4c13280768103257417582d7077a08cc1ce8165176901de00089d080eb00344e8801100262d8c0d4814700ea2e7a026c01d16c100fe2838296803f007c03b8013000d007e158801f00ee001c52c8005003e0ac448a803f14ce01dc24282b10106007c531832b000e11cc01780330d52299201fcc7b00ed00e60178032803f01dc003848518f602642398005005e00cc01f809d0442025404080af012a01dc00380390156013400f4081923a02044894039807202b2057ca1b0102288a056ca470522292a055ca27010228b201cc01310922114530803914bd027603b80070106004c52d403f80ee001c04c848508e600bc019800518f602540418117013a29a45368a4514d6245c01f81530602070c097409d80ee001c2428473005e00cc002811718f6025417e8a73017a247204cc077000e31ec0418005122202640098a4c8133038c3274095855e01da041c48f00ef020c03b80d914720ac451b8a35010231a451e408380ee036451c82b1146e0fd43178094805302745c8401785760b3c041801703de2bfc174800f15ae21f443c848518f6207c580802f05aa0b0416b834f06b20cc404c83bd015200a41e0408395c2003c56b8005126e11ec0bd80af143e020c1a3860903860a3c1d2814d084e0842053caef15e20a4449940a380f6028a052c0a10049028e158809c813f003c0118b76813b003c0118b6881370ac456a4095947601cc51e408985620004006808917222ecc5d381a501b2065c5d88113163d02260448b9912aa2e3c06c831b1725022604a8089034a2eb44af80d906362eda04ac009027a026c0cb806301b202741fa8094813b00fc5d4409b841a248204acbbd177218bc5d74089977a06945cc40878562021a038c0711315021e011807b001e2dc2013c00f0c5e2e0c0428027170101ee011800f003501de0078023008101a6011800f0022019e634802480a300745bb403d867e15cc2588409007a0ec40758306807b155c1d5852a801f002c002800e805b14fc183400f805a003c01e801312e100f6007802d007a004c4b2403d802631a40478984801f003c0168013007a0ac45f4403d81b22fac1fa83b8801f004c158802d001e2f2c6348bd3007a042c23b80cb179d00f64ec8bcd0cf2032c1978bcf08ee030a007c0d9005a31a4028800f00ee023c4718c191826069c18280b70406093412381c506f600f2007c317001d014604789f6807b00f410c816f02ad00f619785ab008a0d343d384c70b1218c405c400f801e31a401e807b00a208741bf837b182d014657783f515e900f61ea803b0c320fec01e838705262d1a01ecaaf06ba2d2a016c03d005a019c1588967120602ec1bf893504aa01bc4c3402d807a00b41588bc113ce01444f3810317e500b6158803d00d2276c0438bd5096e09540168adf06322f5a043c32d0dfe1aa41cf8bd706ee0412034c087096e31a4016825500d208741bf837b1841021e0438c69011e27f2043c10318d2307c1c381cb183602dc0434067856225ca028c42917f2072c05b8bf700a2019a043c08708a60fec23b803b18e6308c1bf8afa807b0ae401e88ff120231a40478908807b0ae406c8095007a25d41968679056e25ec2488976807b023c6348993065a02241e182b705c624e401e8994812b25a4196867901b9023e0e5809d02b1022619682d7077a114c15f83fb0c4501ee606837f15d901de6058c0d05e627c2038c00113f501a657c8935070e2bf2033cbf512e60e1c5fc406381b2016a012c01d0049018600e8b84802b0054003405f827a001a020c0410562006c517405d80e60072020c2b118d2007406c806316fd00de1588aca803f0fd45304007806e001c00dcc690039001e2428c5f0036007c01b8007149a123c52882cf14ae1c0c0a08a5500961074529401b98d2007c003801b006e010400080d90cfa0e7c02e8c7b00be1bfc31789a480bf291413289a080bb036402e8a608083007c003801b006e0104247805f090a31cc030862f0159018652281bf14d501060208a2680bb0fd452d40419482093c1f080011339007e63d805d006e001c00d801f00822ff41aa8311022a00044f6404180c20e8c5e181a503f617ac638401f803e2f1c0338c05000212045e3804113d9019e2f580010249007e030801f090212d400081fb13ae08c463b8bc4803f0184062801f179214cc5e24061977e06940a180a305f2059c24085be80bb006c01b805d00c2123c634836905b20b541de82e90c32016c03383010136070c1b68c2a80cf12140388be280c3017400d803700c231a41d1806700be000430c867d077a0e7c0f8809480cf06fc5f084850a6601c45ee406180ba08fc01b405d806e001c00d805d00c2108c60840618812318c5e88aad000209bc4fa405d806e006c003848f00c21204000806700060172030c00100ce01841aa831500560fec63189ac80cf082c0f6826113b1018660980db155101760fd8a9680570d542d5401f88f601c2003c0070037006c24086e900ba00ac52a805d0056006c24081fb147d006e00d830b006e01740158911059e1c0c00f81811499007e00d805d0056295c0408036803701740158a51003600dc02e802b1222034400f8a4c805700dc030802b0035018603383850036019c030803700ba0b3c03b806905d6007c38682d480d301a45f540778036)) (q (ReplayFast.packedGroup 6 0x9c5bf801d010a033a013c2b100ba00a44e3800900020094013894e805f000c63d82b1009a2d84042823316c9000e0168c7b0046018c158831700e600f403a8003005e273a001c02318f60cfc1d58073035e000c1e7833d086e067c01f82b9000200cc4ab403f85622e440cb8b9c800731ec01e807500e60c5c1588003173a00be1fa802e806700ac0198011044200ec1fd8c3f010100ce008802b044200cc0038bae80670044015801b044200be1198bba8057003c04a401b840e004200bc00700272ebc1fa80808023000c00880150016015401780170036004c0158007006600440018015179a303c07681530c320ef400285e112fd00ce608802f891e000a015c01b002e001c0088003029e31a401580bf00662f4a015c3f51831004e00d8011002e000c00a817b0026001c5e8802f017e00ac5e985cb148100be001801b0026001c21e8bcc8027000c00880150036005c01780130c12070c05b843d182100be0088003002e053c01780bf0067069c197804f060a02dc07685ab00860114189824d06a2079420b81d507fe154c2e8402f8022006c24883f5000e306200dc011002e000c00a80d900aa006c002817b005e0064081800300220054002834702f626441c8822305d6119416b81c3077a0c04049402f8022000c017896904ae2f7a017c32d0cf209e4317827a803703640088233002e006c0818bdc8037015406c80110466005c0818c2501da02341284019834e0ccc11a84c505c600fa00bc007002e000c242810b18d2032c4f9401780220ae400882330006005400b8005092210f448483f51209005e0018011002a0014483401181b2004400c82b1002e001c4f840198022000c158801713f218bc63d89fa802f002c00880170562271c00480668023005c158801100320364025401980aa000c00880d90032052c40f801b073e107c1cd401b8562040c1288c1c8033015401a8011057603641a18003000a006c0a6807f041e06bc63482b1090a207c0b18161005e00640f981010066099c0f78393016a012200dc0030036067c24285c702c1015663d80028023000c00b8c690022001c00d82b118d230342428c7b103e042c605802f180e00cc6048509013100461588b7700220092025c10316fd006e15880071796006c1cf810500b218bc5ea401b8562000c00b8b69000a259c0548bd7009610f45ec8c3517a9005e00184850036005c1058055049e04f415880d900b600b40ee81fb1569015600b820b0006001c00d848501b20f8402a805f056200245538c730c5e2ad202fc2b113e231cc0784055856203e44fc40178006006c2428017028a17040ce40178006006c06c8055027a121463980170562093c02d81dd0cfa0e7c0a381a500e2115455a4055827a121406c803503460f8405885c9048a016c0ee8619081a150c07982770acd006e158809d0562036400d89db02062f52024c11b00f1006e158800300be005c000800912ce2a64105815b17ae11541cf80548007036400d806100ea000c15889cf0562040c055400380360ac4030800300162d82001c06500c201d400d8017056201a4001804912b5000e15889cf03460ac40018091028d01a6030801b056201a4000895a80d3018403a801b002e01261588007174e18bc5d980a1067e01240368a9080c3005c03280bd001e0ac40118c6900c1019600d82b1005100de0028954803701ec03a801b000e31a41fa8baf12c2000408189d48037006c6348037000e0fd45d7862f04662ef418b8bba806f003c18f801c803702cc00d8074802f00dc06c8065011e0054034803701b224dc047800718d2005c577408f856200dc047406980d20ac401b809b15fa10a457b409b800a01a400a8c69159e008c56c406980d20ac456f8005014501a601b82b100d2023e06c8af680d300dc0028015011e020201bc09b00d200dc63483f518f618bc583409b81aa003c04d4069814e03540078068814f035c00380d5006e0c2c6348af5000a029a06bc0d5007300e463b40a3802a2b4401180a281ab00dc06a801b8046006a06ac037002a026e01b83f518d22b62034c00715a500de034809b001e008c01b406985622b7c0a7848501aa01a40fd8c7b15f50356158800b1372121456f80d501ae31cc57d40d7834e0cbc05b87010386182457c40d58562084a069c45313f5020e158808281a301d43178b968147028c5ae40cf84662e1a065c2b113e20fd44fb40c187aa0302062c62f00e9030e0818074811f023c04340658166019205ec37f010d02ee00780628167003c03a40af800e2e3a056c007173502ae0038ba6813b001c5e54099865e069c2624017802e2c0a04ac023003901a65648015006d00b62068619095e00b4239404981420242006c4d509a20e2c2ca400780d20b841ed83b50cfa00441588049003e02641718013059a016c003800d064a01d413c80948133012400f82e107b60ed433e8011056217d4009800d077a016c0038075012a0d541694049801a0122048ca9104162e72024c3b50cfa31bc1cc81af080e0124048834101310126637840701b20ed433e81af07b60b34024818b013311bc09940959766273c5488c3916c101a615880688107021c5ce408181b201d603b8075175101de0418b6305622ec403b808080eb01d41ed8bb681070ac45d88013175200140404077973e) (q (ReplayFast.packedGroup 5 0xac0024007800a005401c8002800b000c0028001056208840088bf7000e2fa4317843d17e50016041801100760f540b28003800e000c00082b1000a0024006803517ee2fd40058b710bb2031a006c009000a000c00082b117ee2fa44f38bf917ea069c1998700801300140018046800b004411082b101b20034001801100760fec002803b07f6000c00082b11766302c069800f00460022006c0750166008c0724005856200141a4809e800b0ac41a48ba68007001c009800d000a000c0008015001600cc5f78bed13ca069c06c8beb0c1e1c02009c017003a001c00780030025005e0018023002d00360018007001a00ac5d7400d844200445f84005800e001400e8003001e2e3c1108011177d00160018005027a0052002c023015d000e001823300662f12001c003000a00741008233010e2e8400a800580160014119803313d5000e002800d00320004001800b13d9006600780010016274a006c0050002007400a8023174602244e940058042005400f8019001a00046008b3f004a102c002806b12f1009615d8115056d008600c801f00022e8c043801f8006004400c800d08b6000405d8b2480330ccc2ff83330582007c2b682e905d60064199839b099206a4010896b000a2db2010c55b08e631dc23a801d001e00da00fc2e900320034010839b07f610c461f801e8043006417480f505c60ccc018401f97ba102c59840198666069c02280fd046a02e4314809708320ccc32782e505d2010c0d380b703ca01f42f581e70989003600f82210022007c0068001002a08cc00c8c01087a31dc5fe84b307ea301200cc2510c5e00641cf805917f5007e00f80210022021c128862f073e016403b40218022021c0008ba2803f0034000801f001e021c1498197034e068c6348b8c803f01bc12a8076801b003400f8001172e009c068401f8002008400f8be305d2014c012401f803e009e11e8058804310f400fc01f00420096000810317bd00863178bc2803f0034119800300362e52006c00f0206008c06c8b6a80130ac40048024800708840084001800e12bc0008473001e00b42b9881f00e600f40058003007600340d9801f0aca0a24135828b0181000e0088002803f15cc2c185350192083c296400380ea2e941fa80828003000403982b1014900060018001004631ec01e80c2800731ec0118001005a2c74050833f151e0e7c09b8c488003009c0118c7b0006036403a8b8f0002007c039808b175d00064e682b1174e12e402b800112b20fd45d7808517560c3c17681210041009e0018c7b056201045af8051138a2ddc042800116f603344a640038006036463d82b1005e) (ReplayFast.packedGroup 1 0x63480030036021c00080070006006c0564001800e000c00d8001000a2e8c06c80c4800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19971 : (runProg 6 (evenMask 217) (s19971,get4 s19971 0) p19971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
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
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s19971 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5974,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u57 Z1261 57),Z7011,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R Z2319 u61 61),(R Z7718 u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3763⟩,⟨⟨Z380,Z6272,Z380,Z380⟩,⟨(R u32 Z1578 32),(R Z7190 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2614 113),Z4910⟩,⟨⟨Z680,(R Z6720 u89 89),Z680,Z680⟩,⟨Z1865,Z7372,Z1865,Z1865⟩,Z2837,Z5160⟩,⟨⟨Z1023,Z6842,Z1023,Z1023⟩,⟨(R u48 Z2048 48),Z7533,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 (R u123 Z3248 123) 125),Z5422⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z6050,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u123 Z1395 123),Z7063,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2364 48),Z7783,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3873⟩,⟨⟨(R Z508 u73 73),Z6372,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1644 96),(R Z7239 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2674,Z5015⟩,⟨⟨Z749,Z6751,Z749,Z749⟩,⟨(R (R Z1922 u69 69) u97 97),Z7415,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),Z5220⟩,⟨⟨Z1100,Z6893,Z1100,Z1100⟩,⟨Z2151,(R Z7582 u89 89),Z2151,Z2151⟩,Z3341,Z5537⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z6122 u85 85),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1456 96),(R Z7108 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2431 112),Z4757⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6470 u85 85),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7283,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2754,Z5069⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z6782 u89 89),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1972,(R Z7440 u89 89),Z1972,Z1972⟩,(R u123 Z3043 123),Z5259⟩,⟨⟨Z1147,Z6938,Z1147,Z1147⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z7634 u85 85) u89 89),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3458,Z5720⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z6186 u85 85),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1531 32),Z7133,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2479 112),Z4804⟩,⟨⟨Z628,Z6552,Z628,Z628⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7335 u85 85),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5122⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6814,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2015,Z7492,Z2015,Z2015⟩,(R u125 Z3146 125),Z5298⟩,⟨⟨(R Z1198 u85 85),(R Z6977 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2249 48),(R Z7663 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3618,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5992,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1312,Z7038,Z1312,Z1312⟩,⟨(R u125 (R u105 Z2338 105) 125),Z7735,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,Z3829⟩,⟨⟨Z459,Z6294,Z459,Z459⟩,⟨(R u96 Z1599 96),Z7198,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2628,Z4923⟩,⟨⟨Z697,Z6727,Z697,Z697⟩,⟨Z1870,Z7398,Z1870,Z1870⟩,Z2841,Z5184⟩,⟨⟨Z1036,Z6850,Z1036,Z1036⟩,⟨(R u112 Z2064 112),Z7541,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5464⟩⟩,⟨⟨⟨(R u66 Z183 66),Z6066,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1419 32),Z7076,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2385 112),Z7808,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3877⟩,⟨⟨Z522,(R Z6402 u85 85),Z522,Z522⟩,⟨(R u96 Z1650 96),Z7249,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2678 u114 114),Z5053⟩,⟨⟨Z774,Z6756,Z774,Z774⟩,⟨Z1929,(R (R Z7423 u85 85) u89 89),Z1929,Z1929⟩,(R u122 Z2991 122),Z5230⟩,⟨⟨Z1114,Z6903,Z1114,Z1114⟩,⟨(R u105 Z2164 105),Z7589,(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3397,Z5597⟩⟩,⟨⟨⟨(R u66 Z286 66),Z6131,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1472,(R Z7113 u85 85),Z1472,Z1472⟩,(R u48 Z2457 48),Z4769⟩,⟨⟨Z573,(R Z6478 u85 85),Z573,Z573⟩,⟨(R u66 Z1753 66),Z7307,(R u66 Z1753 66),(R u66 Z1753 66)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5077⟩,⟨⟨Z920,Z6787,Z920,Z920⟩,⟨Z1976,Z7448,Z1976,Z1976⟩,(R u123 (R Z3049 u121 121) 123),Z5263⟩,⟨⟨Z1160,Z6951,Z1160,Z1160⟩,⟨(R u123 Z2223 123),(R (R Z7639 u85 85) u89 89),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3510,Z5745⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6210,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),Z7146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2483 112),Z4817⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6580,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1821,(R Z7347 u89 89),Z1821,Z1821⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5137⟩,⟨⟨Z991,(R Z6821 u85 85),Z991,Z991⟩,⟨Z2024,(R Z7503 u85 85),Z2024,Z2024⟩,(R u125 (R Z3156 u121 121) 125),Z5306⟩,⟨⟨(R u32 Z1215 32),(R Z6984 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2259 48),(R Z7688 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3677,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z6015,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u122 Z1351 122),Z7044,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2349 48),Z7743,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3839⟩,⟨⟨Z478,Z6310,Z478,Z478⟩,⟨(R u96 Z1604 96),Z7218,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2648,Z4942⟩,⟨⟨Z735,(R Z6737 u89 89),Z735,Z735⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7403,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2864,Z5197⟩,⟨⟨Z1040,Z6858,Z1040,Z1040⟩,⟨(R u112 Z2074 112),(R Z7569 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5472⟩⟩,⟨⟨⟨Z187,Z6082,Z187,Z187⟩,⟨(R u32 Z1430 32),Z7087,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2402 48),Z3881⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6418,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1654 96),Z7257,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2713 113),Z5061⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6768 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1941,(R Z7428 u85 85),Z1941,Z1941⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5234⟩,⟨⟨Z1134,Z6909,Z1134,Z1134⟩,⟨(R u122 (R u105 Z2168 105) 122),Z7597,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,Z3436,Z5658⟩⟩,⟨⟨⟨(R u66 Z292 66),Z6150,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R Z1489 u61 61),(R Z7120 u89 89),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u48 Z2466 48),Z4779⟩,⟨⟨Z593,(R Z6516 u89 89),Z593,Z593⟩,⟨Z1770,(R Z7320 u85 85),Z1770,Z1770⟩,(R Z2782 u114 114),Z5093⟩,⟨⟨Z941,Z6798,Z941,Z941⟩,⟨Z1988,Z7456,Z1988,Z1988⟩,(R Z3077 u59 59),Z5267⟩,⟨⟨Z1167,Z6963,Z1167,Z1167⟩,⟨(R u123 (R u105 Z2229 105) 123),(R Z7647 u85 85),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,Z3538,Z5759⟩⟩,⟨⟨⟨Z354,Z6242,Z354,Z354⟩,⟨(R u96 Z1557 96),Z7159,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2511 113),Z4854⟩,⟨⟨(R Z668 u69 69),Z6608,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1843,Z7356,Z1843,Z1843⟩,Z2822,Z5142⟩,⟨⟨Z999,(R Z6829 u89 89),Z999,Z999⟩,⟨Z2028,(R Z7513 u89 89),Z2028,Z2028⟩,(R Z3184 u58 58),Z5362⟩,⟨⟨(R u32 Z1221 32),Z6992,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2273 112),(R Z7693 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3719,Z5883⟩⟩⟩,⟨⟨⟨⟨Z158,Z6040,Z158,Z158⟩,⟨Z1362,(R Z7057 u89 89),Z1362,Z1362⟩,⟨(R u48 Z2360 48),Z7759,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3861⟩,⟨⟨(R u66 Z500 66),Z6334,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u32 Z1628 32),(R Z7229 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2664,Z5001⟩,⟨⟨Z739,Z6742,Z739,Z739⟩,⟨Z1905,(R Z7411 u85 85),Z1905,Z1905⟩,Z2888,Z5209⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6885,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z7574 u85 85),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3333,Z5486⟩⟩,⟨⟨⟨Z262,Z6106,Z262,Z262⟩,⟨(R u96 Z1444 96),Z7099,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2407 48),Z4741⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6434,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1658 96),Z7266,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2734,Z5065⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6775,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1957,(R Z7435 u89 89),Z1957,Z1957⟩,(R u123 Z3032 123),Z5247⟩,⟨⟨(R Z1143 u85 85),Z6923,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z7608,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,Z3452,Z5692⟩⟩,⟨⟨⟨Z308,Z6178,Z308,Z308⟩,⟨(R u32 Z1520 32),Z7128,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2474 112),Z4789⟩,⟨⟨Z617,Z6538,Z617,Z617⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7328,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2795,Z5106⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6808,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1994,Z7475,Z1994,Z1994⟩,(R u125 Z3133 125),Z5287⟩,⟨⟨Z1191,(R Z6972 u85 85),Z1191,Z1191⟩,⟨(R u123 Z2235 123),(R Z7655 u85 85),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3614,Z5784⟩⟩,⟨⟨⟨Z360,Z6261,Z360,Z360⟩,⟨(R u32 Z1573 32),Z7179,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2604 113),Z4868⟩,⟨⟨Z676,Z6656,Z676,Z676⟩,⟨Z1853,Z7364,Z1853,Z1853⟩,Z2831,Z5146⟩,⟨⟨Z1018,(R Z6834 u89 89),Z1018,Z1018⟩,⟨(R u48 Z2041 48),Z7523,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3232 u59 59) u61 61),Z5381⟩,⟨⟨(R u96 Z1238 96),Z7001,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2287 112),(R Z7701 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3758,Z5954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z5982 u85 85),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u57 Z1267 57),Z7012,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u105 Z2326 105),(R Z7719 u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3764⟩,⟨⟨Z382,Z6274,Z382,Z382⟩,⟨(R u32 Z1579 32),Z7192,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u123 (R u113 Z2615 113) 123),Z4911⟩,⟨⟨Z693,Z6722,Z693,Z693⟩,⟨Z1866,Z7373,Z1866,Z1866⟩,Z2838,Z5164⟩,⟨⟨Z1024,Z6843,Z1024,Z1024⟩,⟨(R u48 Z2050 48),Z7534,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 (R u123 Z3250 123) 125),Z5453⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z6054 u85 85),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u123 Z1404 123),Z7064,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2375 112),Z7787,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3874⟩,⟨⟨Z512,Z6378,Z512,Z512⟩,⟨(R u96 Z1646 96),(R Z7240 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2675 u114 114),Z5016⟩,⟨⟨Z761,(R Z6752 u85 85),Z761,Z761⟩,⟨(R (R Z1923 u69 69) u97 97),Z7417,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u122 Z2984 122),Z5221⟩,⟨⟨Z1101,Z6895,Z1101,Z1101⟩,⟨Z2154,(R Z7583 u89 89),Z2154,Z2154⟩,Z3393,Z5558⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6126 u89 89),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1458 96),(R Z7109 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2432 112),Z4758⟩,⟨⟨Z565,(R Z6472 u85 85),Z565,Z565⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7298,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5070⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6783,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1973,Z7444,Z1973,Z1973⟩,(R u123 Z3044 123),Z5260⟩,⟨⟨Z1148,Z6941,Z1148,Z1148⟩,⟨(R u105 Z2217 105),(R (R Z7635 u85 85) u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3460,Z5733⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z6194,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1532 32),Z7137,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2480 112),Z4805⟩,⟨⟨Z634,Z6553,Z634,Z634⟩,⟨Z1818,(R Z7339 u85 85),Z1818,Z1818⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5127⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6818 u85 85) u89 89),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2016,Z7493,Z2016,Z2016⟩,(R u125 (R Z3152 u121 121) 125),Z5303⟩,⟨⟨Z1199,(R Z6978 u85 85),Z1199,Z1199⟩,⟨(R u48 Z2253 48),(R Z7673 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3619,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5996,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1315,(R Z7041 u85 85),Z1315,Z1315⟩,⟨(R u105 Z2339 105),Z7736,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3830⟩,⟨⟨Z471,Z6298,Z471,Z471⟩,⟨(R u96 Z1601 96),Z7207,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2645,Z4926⟩,⟨⟨Z720,Z6731,Z720,Z720⟩,⟨Z1871,(R Z7399 u85 85),Z1871,Z1871⟩,Z2843,Z5185⟩,⟨⟨Z1037,Z6851,Z1037,Z1037⟩,⟨(R u112 Z2070 112),Z7542,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5469⟩⟩,⟨⟨⟨Z184,Z6070,Z184,Z184⟩,⟨(R u32 Z1420 32),Z7077,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2387 112),Z7833,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3878⟩,⟨⟨Z531,(R Z6404 u85 85),Z531,Z531⟩,⟨(R u96 Z1651 96),Z7251,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2680 u114 114),Z5058⟩,⟨⟨Z777,Z6758,Z777,Z777⟩,⟨Z1930,(R Z7424 u85 85),Z1930,Z1930⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5231⟩,⟨⟨Z1115,(R Z6905 u85 85),Z1115,Z1115⟩,⟨(R u122 (R u105 Z2165 105) 122),Z7591,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,Z3399,Z5603⟩⟩,⟨⟨⟨Z287,Z6134,Z287,Z287⟩,⟨Z1474,(R Z7114 u85 85),Z1474,Z1474⟩,(R u48 Z2458 48),Z4773⟩,⟨⟨Z588,(R Z6493 u89 89),Z588,Z588⟩,⟨(R u66 Z1756 66),Z7311,(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2764,Z5078⟩,⟨⟨(R u66 Z923 66),Z6788,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1977,Z7449,Z1977,Z1977⟩,(R u123 (R Z3051 u121 121) 123),Z5264⟩,⟨⟨Z1161,Z6955,Z1161,Z1161⟩,⟨(R u105 Z2226 105),(R Z7643 u85 85),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3512,Z5746⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6212,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1547 96),Z7147,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2484 112),Z4818⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z6584,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1822,(R Z7349 u89 89),Z1822,Z1822⟩,Z2817,Z5138⟩,⟨⟨Z992,(R Z6823 u85 85),Z992,Z992⟩,⟨Z2025,(R Z7504 u85 85),Z2025,Z2025⟩,(R u125 (R Z3157 u121 121) 125),Z5308⟩,⟨⟨(R u32 Z1216 32),(R Z6986 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2260 48),(R Z7689 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3708,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z6030,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u122 Z1353 122),Z7045,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2350 48),Z7744,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3858⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z6318,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1606 96),Z7219,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4969⟩,⟨⟨Z736,Z6738,Z736,Z736⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7405,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2865,Z5198⟩,⟨⟨Z1041,Z6859,Z1041,Z1041⟩,⟨Z2079,(R Z7570 u85 85),Z2079,Z2079⟩,(R u112 (R u96 Z3309 96) 112),Z5477⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6084,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1431 32),Z7091,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2403 48),Z3885⟩,⟨⟨Z544,Z6420,Z544,Z544⟩,⟨(R u96 Z1655 96),Z7259,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u125 (R u113 Z2718 113) 125),Z5062⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6769,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1943,(R Z7429 u85 85),Z1943,Z1943⟩,(R u122 (R Z2998 u114 114) 122),Z5236⟩,⟨⟨Z1139,Z6911,Z1139,Z1139⟩,⟨(R u105 Z2169 105),Z7600,(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3437,Z5671⟩⟩,⟨⟨⟨Z293,Z6154,Z293,Z293⟩,⟨(R u125 Z1502 125),(R Z7122 u89 89),(R u125 Z1502 125),(R u125 Z1502 125)⟩,(R u48 Z2467 48),Z4780⟩,⟨⟨Z613,(R Z6518 u89 89),Z613,Z613⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7322,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R Z2783 u114 114),Z5097⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6802,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1989,Z7457,Z1989,Z1989⟩,(R Z3078 u58 58),Z5272⟩,⟨⟨Z1168,Z6966,Z1168,Z1168⟩,⟨(R u105 Z2230 105),(R Z7648 u85 85),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3566,Z5760⟩⟩,⟨⟨⟨Z356,(R Z6246 u85 85),Z356,Z356⟩,⟨(R u96 Z1558 96),Z7163,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4861⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6610,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1845,Z7357,Z1845,Z1845⟩,Z2827,Z5143⟩,⟨⟨Z1001,(R Z6830 u89 89),Z1001,Z1001⟩,⟨Z2029,(R Z7514 u89 89),Z2029,Z2029⟩,(R u125 (R u122 Z3189 122) 125),Z5368⟩,⟨⟨(R u96 Z1232 96),Z6993,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2275 112),(R Z7697 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3733,Z5887⟩⟩⟩,⟨⟨⟨⟨Z159,Z6042,Z159,Z159⟩,⟨Z1368,Z7058,Z1368,Z1368⟩,⟨(R u48 Z2361 48),Z7770,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3862⟩,⟨⟨Z501,(R Z6354 u85 85),Z501,Z501⟩,⟨(R u32 Z1629 32),(R Z7230 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2671,Z5002⟩,⟨⟨Z740,Z6743,Z740,Z740⟩,⟨Z1911,(R Z7412 u89 89),Z1911,Z1911⟩,Z2890,Z5211⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6889 u85 85),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z7578 u89 89),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z3335,Z5505⟩⟩,⟨⟨⟨Z263,Z6110,Z263,Z263⟩,⟨(R u96 Z1445 96),Z7102,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2408 48),Z4751⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6454 u85 85),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1712,Z7267,Z1712,Z1712⟩,Z2748,Z5066⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6779,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1960,(R Z7436 u89 89),Z1960,Z1960⟩,(R u123 Z3033 123),Z5253⟩,⟨⟨(R Z1144 u85 85),(R Z6934 u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u122 Z2182 122),Z7619,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3454,Z5704⟩⟩,⟨⟨⟨Z309,Z6180,Z309,Z309⟩,⟨(R u32 Z1521 32),Z7129,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2475 112),Z4799⟩,⟨⟨Z618,Z6546,Z618,Z618⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7332 u85 85) u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2796,Z5107⟩,⟨⟨Z967,Z6809,Z967,Z967⟩,⟨Z1996,Z7479,Z1996,Z1996⟩,(R u125 Z3139 125),Z5288⟩,⟨⟨Z1193,(R Z6973 u85 85),Z1193,Z1193⟩,⟨(R u48 Z2243 48),(R Z7656 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3615,Z5785⟩⟩,⟨⟨⟨Z377,Z6262,Z377,Z377⟩,⟨(R u32 Z1574 32),Z7182,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2605 113),Z4875⟩,⟨⟨Z677,Z6660,Z677,Z677⟩,⟨Z1854,Z7365,Z1854,Z1854⟩,Z2834,Z5147⟩,⟨⟨Z1019,(R Z6835 u89 89),Z1019,Z1019⟩,⟨(R u48 Z2044 48),Z7525,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3233 u59 59) u61 61),Z5389⟩,⟨⟨(R u96 Z1242 96),Z7004,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2295,(R Z7706 u89 89),Z2295,Z2295⟩,Z3759,Z5956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z5986 u89 89),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z7027,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z7723 u89 89),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,Z3827⟩,⟨⟨Z403,Z6276,Z403,Z403⟩,⟨(R u32 Z1580 32),Z7194,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u123 (R u113 Z2616 113) 123),Z4912⟩,⟨⟨Z694,Z6723,Z694,Z694⟩,⟨Z1867,Z7384,Z1867,Z1867⟩,Z2839,Z5173⟩,⟨⟨Z1025,Z6844,Z1025,Z1025⟩,⟨(R u112 Z2058 112),Z7535,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3264,Z5455⟩⟩,⟨⟨⟨(R u66 Z180 66),(R Z6058 u89 89),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u123 Z1406 123),(R Z7071 u89 89),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2376 112),Z7803,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3875⟩,⟨⟨Z518,Z6380,Z518,Z518⟩,⟨(R u96 Z1647 96),(R Z7242 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2676 u114 114),Z5019⟩,⟨⟨Z772,Z6754,Z772,Z772⟩,⟨Z1924,Z7418,Z1924,Z1924⟩,(R u122 Z2985 122),Z5222⟩,⟨⟨Z1102,Z6896,Z1102,Z1102⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z7584 u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3394,Z5583⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z6129,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1466,(R Z7110 u85 85),Z1466,Z1466⟩,(R u112 Z2435 112),Z4760⟩,⟨⟨Z567,(R Z6474 u85 85),Z567,Z567⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7299,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5071⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6784,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1974,Z7445,Z1974,Z1974⟩,(R u123 (R Z3046 u121 121) 123),Z5261⟩,⟨⟨Z1149,Z6949,Z1149,Z1149⟩,⟨(R u123 (R u105 Z2218 105) 123),(R (R Z7637 u85 85) u89 89),(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,Z3462,Z5743⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6196,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),Z7139,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2481 112),Z4806⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z6556,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1819,(R Z7344 u89 89),Z1819,Z1819⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5128⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6819 u85 85),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2019,Z7495,Z2019,Z2019⟩,(R u125 (R Z3153 u121 121) 125),Z5304⟩,⟨⟨(R u32 Z1209 32),(R Z6982 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2254 48),(R Z7674 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3620,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6008,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z1333 u58 58),(R Z7042 u89 89),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u125 (R u105 Z2340 105) 125),Z7737,(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,Z3831⟩,⟨⟨Z472,(R Z6302 u85 85),Z472,Z472⟩,⟨(R u96 Z1602 96),Z7210,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2646,Z4927⟩,⟨⟨Z723,Z6733,Z723,Z723⟩,⟨Z1873,Z7401,Z1873,Z1873⟩,Z2844,Z5186⟩,⟨⟨Z1038,Z6852,Z1038,Z1038⟩,⟨(R u112 Z2071 112),Z7557,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5470⟩⟩,⟨⟨⟨Z185,Z6078,Z185,Z185⟩,⟨(R u32 Z1425 32),Z7078,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2389 112),Z3879⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z6410,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1652 96),Z7252,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2708 113),Z5059⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6759,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1931,(R Z7425 u85 85),Z1931,Z1931⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5232⟩,⟨⟨Z1119,Z6907,Z1119,Z1119⟩,⟨(R u105 Z2166 105),Z7592,(R u105 Z2166 105),(R u105 Z2166 105)⟩,Z3433,Z5624⟩⟩,⟨⟨⟨Z289,Z6138,Z289,Z289⟩,⟨Z1477,(R Z7118 u89 89),Z1477,Z1477⟩,(R u48 Z2461 48),Z4774⟩,⟨⟨Z590,(R Z6494 u89 89),Z590,Z590⟩,⟨(R (R Z1759 u97 97) u114 114),Z7312,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2770,Z5083⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6796,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1978,Z7453,Z1978,Z1978⟩,Z3052,Z5265⟩,⟨⟨Z1163,Z6961,Z1163,Z1163⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z7644 u85 85),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,Z3531,Z5757⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6216,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),Z7148,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2485 112),Z4828⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6586,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1828,Z7353,Z1828,Z1828⟩,Z2818,Z5139⟩,⟨⟨Z993,(R Z6824 u85 85),Z993,Z993⟩,⟨Z2026,(R Z7506 u85 85),Z2026,Z2026⟩,Z3158,Z5309⟩,⟨⟨(R u32 Z1218 32),(R Z6987 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2261 48),(R Z7691 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3710,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z6034,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1354 u89 89),Z7047,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2351 48),Z7754,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3859⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z6326,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1607 96),(R (R Z7227 u85 85) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4981⟩,⟨⟨Z737,Z6739,Z737,Z737⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7406,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2866,Z5203⟩,⟨⟨Z1044,Z6870,Z1044,Z1044⟩,⟨(R u105 Z2110 105),(R Z7572 u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R u112 (R u96 Z3310 96) 112),Z5480⟩⟩,⟨⟨⟨Z247,Z6086,Z247,Z247⟩,⟨(R u32 Z1432 32),Z7097,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2404 48),Z3886⟩,⟨⟨Z545,Z6428,Z545,Z545⟩,⟨(R u96 Z1656 96),Z7260,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2719 113),Z5063⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6770,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1950,(R Z7430 u85 85),Z1950,Z1950⟩,(R u123 Z3030 123),Z5237⟩,⟨⟨Z1140,Z6912,Z1140,Z1140⟩,⟨(R u122 (R u105 Z2170 105) 122),Z7606,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,Z3439,Z5679⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6170,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u125 Z1508 125),(R Z7123 u89 89),(R u125 Z1508 125),(R u125 Z1508 125)⟩,(R u48 Z2471 48),Z4782⟩,⟨⟨Z614,Z6534,Z614,Z614⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7323,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2785 u114 114),Z5104⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6806 u85 85),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1990,Z7462,Z1990,Z1990⟩,(R u123 (R u122 Z3080 122) 123),Z5277⟩,⟨⟨Z1173,Z6967,Z1173,Z1173⟩,⟨(R u123 (R u105 Z2231 105) 123),(R Z7652 u85 85),(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,Z3572,Z5764⟩⟩,⟨⟨⟨Z357,Z6254,Z357,Z357⟩,⟨(R u96 Z1559 96),(R Z7176 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2602 113),Z4862⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6612,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1847,Z7358,Z1847,Z1847⟩,Z2828,Z5144⟩,⟨⟨Z1005,(R Z6831 u89 89),Z1005,Z1005⟩,⟨(R u48 Z2038 48),(R Z7518 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u125 (R u122 Z3190 122) 125),Z5373⟩,⟨⟨(R u96 Z1235 96),Z6996,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2279 112),(R Z7699 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3735,Z5895⟩⟩⟩,⟨⟨⟨⟨Z161,Z6046,Z161,Z161⟩,⟨Z1374,Z7059,Z1374,Z1374⟩,⟨(R u48 Z2362 48),Z7771,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3863⟩,⟨⟨(R u66 Z503 66),Z6362,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u32 Z1642 32),(R Z7232 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2672,Z5007⟩,⟨⟨Z745,Z6744,Z745,Z745⟩,⟨(R Z1918 u97 97),Z7413,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2891,Z5213⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6891,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z7579 u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3337,Z5508⟩⟩,⟨⟨⟨Z267,Z6114,Z267,Z267⟩,⟨(R u96 Z1446 96),Z7103,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2411 48),Z4753⟩,⟨⟨(R Z561 u73 73),(R Z6462 u85 85),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7268,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,Z2749,Z5067⟩,⟨⟨Z883,Z6780,Z883,Z883⟩,⟨Z1966,(R Z7438 u89 89),Z1966,Z1966⟩,(R u123 Z3035 123),Z5257⟩,⟨⟨(R Z1145 u85 85),(R Z6935 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2189,Z7623,Z2189,Z2189⟩,Z3455,Z5706⟩⟩,⟨⟨⟨Z310,Z6182,Z310,Z310⟩,⟨(R u32 Z1522 32),Z7131,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2476 112),Z4800⟩,⟨⟨Z621,Z6548,Z621,Z621⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7333 u85 85),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2797,Z5110⟩,⟨⟨Z980,Z6810,Z980,Z980⟩,⟨Z2009,(R Z7489 u85 85),Z2009,Z2009⟩,(R u125 Z3141 125),Z5290⟩,⟨⟨(R Z1195 u85 85),(R Z6974 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2247 48),(R Z7661 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3616,Z5786⟩⟩,⟨⟨⟨Z378,Z6263,Z378,Z378⟩,⟨(R u32 Z1575 32),Z7183,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u123 (R u113 Z2612 113) 123),Z4900⟩,⟨⟨Z678,Z6713,Z678,Z678⟩,⟨Z1860,Z7366,Z1860,Z1860⟩,Z2835,Z5152⟩,⟨⟨Z1021,Z6839,Z1021,Z1021⟩,⟨(R u48 Z2045 48),Z7527,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3234 u59 59) u61 61),Z5414⟩,⟨⟨(R u96 Z1245 96),Z7005,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2304,(R Z7707 u89 89),Z2304,Z2304⟩,Z3760,Z5962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5990,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1307,Z7037,Z1307,Z1307⟩,⟨(R u125 (R u105 Z2333 105) 125),Z7733,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,Z3828⟩,⟨⟨Z405,Z6278,Z405,Z405⟩,⟨(R u32 Z1582 32),Z7196,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2617 113),Z4916⟩,⟨⟨Z695,Z6725,Z695,Z695⟩,⟨Z1868,Z7388,Z1868,Z1868⟩,Z2840,Z5183⟩,⟨⟨Z1031,Z6848,Z1031,Z1031⟩,⟨(R u112 Z2061 112),Z7540,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5459⟩⟩,⟨⟨⟨(R u66 Z181 66),Z6062,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R Z1407 u89 89),Z7072,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2378 112),Z7804,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3876⟩,⟨⟨Z519,Z6384,Z519,Z519⟩,⟨(R u96 Z1649 96),Z7248,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2677 u114 114),Z5028⟩,⟨⟨Z773,Z6755,Z773,Z773⟩,⟨Z1925,Z7419,Z1925,Z1925⟩,(R u122 Z2988 122),Z5224⟩,⟨⟨Z1105,Z6901,Z1105,Z1105⟩,⟨(R Z2162 u58 58),Z7588,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3395,Z5586⟩⟩,⟨⟨⟨(R u66 Z284 66),Z6130,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1471,(R Z7112 u85 85),Z1471,Z1471⟩,(R u112 Z2436 112),Z4763⟩,⟨⟨Z568,(R Z6476 u85 85),Z568,Z568⟩,⟨Z1749,Z7302,Z1749,Z1749⟩,(R (R Z2758 u53 53) u182 182),Z5072⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6785,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1975,Z7447,Z1975,Z1975⟩,(R u123 (R Z3047 u121 121) 123),Z5262⟩,⟨⟨Z1159,Z6950,Z1159,Z1159⟩,⟨(R u105 Z2219 105),(R (R Z7638 u85 85) u89 89),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3509,Z5744⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6202,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),Z7140,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2482 112),Z4808⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z6572,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1820,(R Z7345 u89 89),Z1820,Z1820⟩,(R (R Z2812 u51 51) u183 183),Z5133⟩,⟨⟨Z989,(R Z6820 u85 85),Z989,Z989⟩,⟨Z2022,Z7497,Z2022,Z2022⟩,(R u125 (R Z3154 u121 121) 125),Z5305⟩,⟨⟨(R u32 Z1210 32),(R Z6983 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2255 48),(R Z7678 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3654,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z6012,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u122 Z1348 122),Z7043,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u125 Z2341 125),Z7742,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3835⟩,⟨⟨Z475,(R Z6306 u89 89),Z475,Z475⟩,⟨(R u96 Z1603 96),Z7217,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2647,Z4932⟩,⟨⟨Z724,(R Z6736 u85 85),Z724,Z724⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z7402,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,Z2862,Z5189⟩,⟨⟨Z1039,Z6857,Z1039,Z1039⟩,⟨(R u112 Z2073 112),(R Z7568 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5471⟩⟩,⟨⟨⟨Z186,Z6080,Z186,Z186⟩,⟨(R u32 Z1426 32),Z7086,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2390 112),Z3880⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6412,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1653 96),Z7253,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u125 (R u113 Z2712 113) 125),Z5060⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6760,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1934,(R Z7426 u85 85),Z1934,Z1934⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5233⟩,⟨⟨Z1121,Z6908,Z1121,Z1121⟩,⟨(R u105 Z2167 105),Z7593,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3434,Z5649⟩⟩,⟨⟨⟨(R u66 Z290 66),Z6148,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1483,(R Z7119 u89 89),Z1483,Z1483⟩,(R u48 Z2465 48),Z4775⟩,⟨⟨Z591,(R Z6510 u89 89),Z591,Z591⟩,⟨Z1765,Z7316,Z1765,Z1765⟩,(R Z2781 u114 114),Z5091⟩,⟨⟨Z936,Z6797,Z936,Z936⟩,⟨Z1983,Z7455,Z1983,Z1983⟩,(R (R Z3075 u58 58) u59 59),Z5266⟩,⟨⟨Z1164,Z6962,Z1164,Z1164⟩,⟨(R u105 Z2228 105),(R Z7646 u85 85),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3533,Z5758⟩⟩,⟨⟨⟨Z353,Z6238,Z353,Z353⟩,⟨(R u96 Z1556 96),Z7158,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2487 112),Z4848⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6606,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1834,Z7354,Z1834,Z1834⟩,Z2821,Z5141⟩,⟨⟨Z997,(R Z6825 u85 85),Z997,Z997⟩,⟨Z2027,(R Z7508 u85 85),Z2027,Z2027⟩,(R (R Z3181 u58 58) u61 61),Z5342⟩,⟨⟨(R u32 Z1219 32),(R Z6988 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2269 112),(R Z7692 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3715,Z5871⟩⟩⟩,⟨⟨⟨⟨Z141,Z6038,Z141,Z141⟩,⟨Z1360,Z7048,Z1360,Z1360⟩,⟨(R u48 Z2352 48),Z7755,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3860⟩,⟨⟨(R u66 Z499 66),Z6330,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u32 Z1627 32),(R Z7228 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2660,Z4992⟩,⟨⟨Z738,Z6740,Z738,Z738⟩,⟨Z1899,Z7407,Z1899,Z1899⟩,Z2867,Z5208⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z6874,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7573 u85 85),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3331,Z5484⟩⟩,⟨⟨⟨Z261,Z6087,Z261,Z261⟩,⟨(R u96 Z1440 96),Z7098,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2405 48),Z4736⟩,⟨⟨Z548,Z6432,Z548,Z548⟩,⟨(R u96 Z1657 96),Z7261,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u125 (R u113 Z2724 113) 125),Z5064⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6771,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1956,(R Z7434 u89 89),Z1956,Z1956⟩,(R u123 Z3031 123),Z5242⟩,⟨⟨(R Z1142 u85 85),(R Z6921 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u105 Z2171 105),Z7607,(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3451,Z5686⟩⟩,⟨⟨⟨Z300,Z6174,Z300,Z300⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7124 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2472 112),Z4783⟩,⟨⟨Z616,Z6536,Z616,Z616⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7324,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2787,Z5105⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6807 u89 89),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1993,Z7474,Z1993,Z1993⟩,(R u123 (R u122 Z3081 122) 123),Z5280⟩,⟨⟨Z1180,(R (R Z6971 u85 85) u89 89),Z1180,Z1180⟩,⟨(R u123 Z2232 123),(R Z7654 u85 85),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3589,Z5783⟩⟩,⟨⟨⟨Z359,Z6258,Z359,Z359⟩,⟨(R u96 Z1561 96),Z7178,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u123 (R u113 Z2603 113) 123),Z4863⟩,⟨⟨Z671,Z6616,Z671,Z671⟩,⟨Z1852,Z7362,Z1852,Z1852⟩,Z2830,Z5145⟩,⟨⟨Z1015,(R Z6833 u89 89),Z1015,Z1015⟩,⟨(R u48 Z2039 48),Z7522,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3211,Z5380⟩,⟨⟨(R u96 Z1236 96),Z6997,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2281 112),(R Z7700 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3741,(R Z5907 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z6048,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z1383 u59 59),Z7060,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2363 48),Z7772,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3864⟩,⟨⟨Z504,Z6370,Z504,Z504⟩,⟨(R u96 Z1643 96),(R Z7234 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2673,Z5014⟩,⟨⟨Z748,Z6749,Z748,Z748⟩,⟨(R (R Z1920 u69 69) u97 97),Z7414,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2892,Z5217⟩,⟨⟨Z1095,Z6892,Z1095,Z1095⟩,⟨Z2136,(R Z7580 u89 89),Z2136,Z2136⟩,Z3339,Z5511⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z6118,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1450 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z4754⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6464 u85 85),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z7279,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,Z2750,Z5068⟩,⟨⟨Z894,(R Z6781 u85 85),Z894,Z894⟩,⟨Z1971,(R Z7439 u89 89),Z1971,Z1971⟩,(R u123 Z3042 123),Z5258⟩,⟨⟨(R Z1146 u85 85),Z6936,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2207,(R (R Z7633 u85 85) u89 89),Z2207,Z2207⟩,Z3456,Z5707⟩⟩,⟨⟨⟨Z320,Z6184,Z320,Z320⟩,⟨(R u32 Z1523 32),Z7132,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2478 112),Z4802⟩,⟨⟨Z622,Z6550,Z622,Z622⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7334 u85 85),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2807,Z5116⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6813,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2010,Z7491,Z2010,Z2010⟩,(R u125 Z3145 125),Z5293⟩,⟨⟨(R Z1196 u85 85),(R Z6976 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2248 48),(R Z7662 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3617,Z5787⟩⟩,⟨⟨⟨Z379,Z6270,Z379,Z379⟩,⟨(R u32 Z1576 32),Z7189,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2613 113),Z4904⟩,⟨⟨Z679,(R Z6719 u85 85),Z679,Z679⟩,⟨Z1863,Z7371,Z1863,Z1863⟩,Z2836,Z5154⟩,⟨⟨Z1022,Z6840,Z1022,Z1022⟩,⟨(R u48 Z2047 48),Z7531,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3236 u59 59),Z5416⟩,⟨⟨(R u57 Z1258 57),Z7010,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z7708 u89 89),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3762,Z5966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19971 ok19971)
