import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s14748 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 88521021702170) (lf 1106053) (lf 1106053)) (lf 11068316686594672459788) (lf 778329) (lf 8855148809891132719132)) (node (node (lf 95117487743109) (lf 76974001569804) (lf 95117487743109) (lf 95117487743109)) (lf 12819325083) (lf 139654621479094) (lf 8043618172535514284062)) (node (node (lf 100615985504407) (lf 945847188595556390) (lf 100615985504407) (lf 100615985504407)) (lf 117661570236550) (lf 3522881) (lf 8043618184630142189620)) (node (lf 8191210140627843104918) (lf 1777879) (lf 7527055287578597376016) (lf 1157552656710696968))) (node (node (node (lf 10134560903) (lf 141298384584742) (lf 10134560903) (lf 10134560903)) (lf 3288719405) (lf 1908841) (lf 6862999529118679597084)) (node (node (lf 42884040622095) (lf 7748380189865518874644) (lf 42884040622095) (lf 42884040622095)) (lf 8523341883) (lf 1711438235534573660) (lf 9372080983420424912926)) (node (lf 84628054252200188107194376) (lf 8560262142083443753096) (lf 3457393) (lf 8855365006862502707272)) (node (lf 3490021413) (lf 14564384969) (lf 8043735258429244735504) (lf 945844441829752844))) (node (node (node (lf 92918464454791) (lf 107762944655428) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674337476628) (lf 2072781) (lf 9371864809538799108124)) (node (node (lf 44531361898505) (lf 84670582964250) (lf 44531361898505) (lf 44531361898505)) (lf 499761) (lf 3449251) (lf 9372026945722454507560)) (node (lf 120409073868939) (lf 7583965263) (lf 3359103) (lf 9372081013107238862932)) (node (lf 100067236446375) (lf 122060556427418) (lf 6862900447727854010392) (lf 88520216395790))) (node (node (node (lf 7379454317793767399558) (lf 747672309900558344) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3825655833) (lf 1153054011328954544) (lf 9371702681051725103134)) (node (node (lf 99516339658901) (lf 8560172045895129923620) (lf 99516339658901) (lf 99516339658901)) (lf 46734412161093) (lf 3440925) (lf 8855337970971087274030)) (node (lf 121506572230797) (lf 119861130461395) (lf 8043483056850111528976) (lf 10805583914)) (node (lf 8560118009301034123428) (lf 6376087631) (lf 7896107267041817853976) (lf 725164212468531222)))) (node (node (node (node (lf 9463472261) (lf 1157516374705487908) (lf 9463472261) (lf 9463472261)) (lf 846773498580074636) (lf 1056849) (lf 7379454319987958022172)) (node (node (lf 6346382602072256233604) (lf 7231871352502177021966) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8389107771) (lf 1693423836756377656) (lf 9371783745845017919518)) (node (node (lf 118209782210711) (lf 91267653287974) (lf 118209782210711) (lf 118209782210711)) (lf 1646665) (lf 3490125) (lf 9372080995515052818484)) (node (lf 270367) (lf 14430134423) (lf 7379517363785671557136) (lf 725162012774154252))) (node (node (node (lf 1171591) (lf 1157552658723962918) (lf 1171591) (lf 1171591)) (lf 7583703081) (lf 66527500509225) (lf 8043600157037493141532)) (node (node (lf 113809185431687) (lf 693636810953408534) (lf 113809185431687) (lf 113809185431687)) (lf 8523341871) (lf 14093889002893577273406) (lf 8855220874082240544808)) (node (lf 7969822190145161576596) (lf 1679437) (lf 3424633) (lf 9372026963314640552008)) (node (lf 99517413499013) (lf 16711884953) (lf 9372062961325334003728) (lf 725160913396727822))) (node (node (node (lf 110512261111943) (lf 141300398506052) (lf 110512261111943) (lf 110512261111943)) (lf 12148056213) (lf 16980517037) (lf 9150566931048665137180)) (node (node (lf 79724190736521) (lf 84670583226394) (lf 79724190736521) (lf 79724190736521)) (lf 1564833) (lf 3383707) (lf 8043618180232095678508)) (node (lf 981886983818403978) (lf 5436416017) (lf 6198790635077291409424) (lf 9298239996915272777818)) (node (lf 1384489) (lf 6241869853) (lf 6346436649659320827928) (lf 725164212334313492))) (node (node (node (lf 10403045515) (lf 74771757088776) (lf 10403045515) (lf 10403045515)) (lf 8120639529) (lf 16711852213) (lf 9371720695450234617886)) (node (node (lf 810733705035423876) (lf 945847186716180518) (lf 810733705035423876) (lf 810733705035423876)) (lf 117111747322053) (lf 3408159) (lf 8043708253324154880046)) (node (lf 8117414157133615890572) (lf 1744981) (lf 6862900443329807499280) (lf 725157614459142152)) (node (lf 8560118009301034107016) (lf 6376054815) (lf 9371927857734559154200) (lf 88520752971798)))) (node (node (node (node (lf 10000375941) (lf 90170758610980) (lf 10000375941) (lf 10000375941)) (lf 34637770743823) (lf 1826977) (lf 7600833263271384809500)) (node (node (lf 7527046286980775231620) (lf 882783596853936142) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8389107741) (lf 16712016089) (lf 8043708244528061857822)) (node (node (lf 963870386419851398) (lf 115454224449578) (lf 963870386419851398) (lf 963870386419851398)) (lf 15638012101) (lf 3408225) (lf 8043735281518988918842)) (node (lf 1319071) (lf 8120901719) (lf 9371783738148436525072) (lf 738678858970333196))) (node (node (node (lf 1122313) (lf 10805133354) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 136355549880520) (lf 8043618171436002656284)) (node (node (lf 7600770206283894702214) (lf 738675006250450970) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12819325087) (lf 1056893) (lf 7379508369780556333096)) (node (lf 32437673631771) (lf 990906280989720716) (lf 3539321) (lf 9371900864724097204300)) (node (lf 98967590576260) (lf 67626072694859) (lf 6346382606463792283672) (lf 747686058359308302))) (node (node (node (lf 110511187370117) (lf 141302814425192) (lf 110511187370117) (lf 110511187370117)) (lf 1515703) (lf 69826572574799) (lf 9372062967922403770396)) (node (node (lf 7674638256168252833928) (lf 84670583521306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515697) (lf 3490065) (lf 9372026947921477763116)) (node (lf 51129237069845) (lf 16174948559) (lf 8043465042451602014224) (lf 9372063014101892137072)) (node (lf 26940786647049) (lf 8389369885) (lf 7527046284777389129752) (lf 1157516373631746068))) (node (node (node (lf 42333143965709) (lf 74774173270024) (lf 42333143965709) (lf 42333143965709)) (lf 12416639129) (lf 138555109834932) (lf 6862999530218191224862)) (node (node (lf 954862087519248516) (lf 7748515307749944885286) (lf 954862087519248516) (lf 954862087519248516)) (lf 112163609419908) (lf 3457325) (lf 9371873826633658515502)) (node (lf 52228882915343) (lf 14295916741) (lf 6346436645261274316816) (lf 738678858701897736)) (node (lf 3892674603) (lf 14967070927) (lf 6346391615862070296604) (lf 738678859909857306)))) (node (node (node (node (lf 13221666949) (lf 1157552658589745188) (lf 13221666949) (lf 13221666949)) (lf 855780697969049742) (lf 1777825) (lf 7379481341585722294300)) (node (node (lf 43432789811215) (lf 945833994456023054) (lf 43432789811215) (lf 43432789811215)) (lf 12685058221) (lf 8523833435) (lf 9150566932148176764958)) (node (node (lf 31337759301641) (lf 1044950569250865194) (lf 31337759301641) (lf 31337759301641)) (lf 14564270217) (lf 3514795) (lf 9371927876426256826426)) (node (lf 1351717) (lf 8120901705) (lf 9371846788543219826704) (lf 141296639754252))) (node (node (node (lf 21991843299337) (lf 141302814277674) (lf 21991843299337) (lf 21991843299337)) (lf 1491124) (lf 1117024664621220008) (lf 9371783744745506291740)) (node (node (lf 7600842271574514024582) (lf 7748380193164053757978) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 17114325167) (lf 2105597) (lf 9371864816135868874792)) (node (lf 49481915809819) (lf 61029271330831) (lf 3441021) (lf 9372081008709192351820)) (node (lf 3624206375) (lf 121510733439131) (lf 8043483061248158040088) (lf 882794047180668942))) (node (node (node (lf 110512261243017) (lf 693629117593239560) (lf 110512261243017) (lf 110512261243017)) (lf 1499303) (lf 69276682272814) (lf 6862945487022662680606)) (node (node (lf 46732801155093) (lf 945846087204552740) (lf 46732801155093) (lf 46732801155093)) (lf 2105521) (lf 3490073) (lf 8043618181331607306286)) (node (lf 85837127663781805736280084) (lf 6107603027) (lf 6420169578360718196752) (lf 88520082333708)) (node (lf 128104984289447) (lf 16980353237) (lf 7379517368183718068248) (lf 945844442366623764))) (node (node (node (lf 41784394776589) (lf 693631316616495116) (lf 41784394776589) (lf 41784394776589)) (lf 1531963) (lf 17114800311) (lf 8043600158137004769310)) (node (node (lf 47832447049751) (lf 1044926379994988582) (lf 47832447049751) (lf 47832447049751)) (lf 13893181575) (lf 3408193) (lf 9150666020136072118318)) (node (lf 86441664369572614550798358) (lf 14832804037) (lf 6420241635954756255760) (lf 882794046778015752)) (node (lf 24741897609229) (lf 17114587351) (lf 7526983236581629083676) (lf 88521021407258))))) (node (node (node (node (node (lf 1138821) (lf 88521021800474) (lf 1138821) (lf 1138821)) (lf 11879686285) (lf 761945) (lf 9150296715071022415900)) (node (node (lf 112709673787525) (lf 945832894944395276) (lf 112709673787525) (lf 112709673787525)) (lf 104466222637210) (lf 16644751542) (lf 8855274911780210950174)) (node (node (lf 100615582834823) (lf 945847189400862758) (lf 100615582834823) (lf 100615582834823)) (lf 13826064518) (lf 3547567) (lf 9371864822732938641460)) (node (lf 8191210140627843104910) (lf 14564384919) (lf 8043564121643404345360) (lf 725157614727577612))) (node (node (node (lf 11208302727) (lf 882796797234806822) (lf 11208302727) (lf 11208302727)) (lf 7583703087) (lf 66528037642313) (lf 8043591149838238384156)) (node (node (lf 42884040736783) (lf 747678910191550484) (lf 42884040736783) (lf 42884040736783)) (lf 4228309023) (lf 1711438235534573628) (lf 7379481348182792060968)) (node (lf 84122774184073) (lf 5235114059) (lf 3482023) (lf 9371873840927309676616)) (node (lf 99517413531813) (lf 14564368585) (lf 9298140877041540218896) (lf 1157540562351046668))) (node (node (node (lf 110510650499207) (lf 1157552660737228868) (lf 110510650499207) (lf 110510650499207)) (lf 12416622741) (lf 2072749) (lf 8043708243428550230044)) (node (node (lf 82209907429036952849072140) (lf 882790194326568986) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1056825) (lf 3482023) (lf 9372062974519473537064)) (node (lf 837756402579759242) (lf 5436465169) (lf 3383707) (lf 9372026971011221946454)) (node (lf 95668787273862) (lf 6241869909) (lf 7379409281792660979736) (lf 88520216494094))) (node (node (node (lf 7379454317793767399556) (lf 7748380183268449107976) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3825639449) (lf 1007699) (lf 6862963501421172195358)) (node (node (lf 117108525703317) (lf 1044925280483360804) (lf 117108525703317) (lf 117108525703317)) (lf 5100863557) (lf 3473693) (lf 9150485876150976970798)) (node (lf 103914386137229) (lf 14363033811) (lf 9371648630159615164432) (lf 141302814277665)) (node (lf 8560081976655523119240) (lf 8523604059) (lf 8043681219631762702360) (lf 738678859641421846)))) (node (node (node (node (lf 10000343173) (lf 90170758348836) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 106390194915959185433296928) (lf 8043537106642709839900)) (node (node (lf 7526974222789667537028) (lf 7748380186566983991310) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4094074909) (lf 13872528070709319761976) (lf 8043681222930297585694)) (node (node (lf 819742003801809030) (lf 945863679390810154) (lf 819742003801809030) (lf 819742003801809030)) (lf 57729259970569) (lf 3391829) (lf 8043618185729653817398)) (node (lf 270365) (lf 14430134423) (lf 7379535378184181071888) (lf 1157507577001721868))) (node (node (node (lf 11208417415) (lf 91270270533670) (lf 11208417415) (lf 11208417415)) (lf 7583703057) (lf 136905372803241) (lf 7379535384781250838556)) (node (node (lf 113810124955787) (lf 7231871356900223533078) (lf 113810124955787) (lf 113810124955787)) (lf 8523341855) (lf 140754602934462) (lf 9150368779262130241576)) (node (lf 7969822190145161576584) (lf 42336231399437) (lf 3449251) (lf 9372062992111659581512)) (node (lf 98967590600869) (lf 1794139) (lf 9372080975723843518480) (lf 1157506477624295438))) (node (node (node (lf 92918464454789) (lf 10805526602) (lf 92918464454789) (lf 92918464454789)) (lf 1482917) (lf 16174915757) (lf 9298140883638609985564)) (node (node (lf 97316510998665) (lf 8560235090792355086362) (lf 97316510998665) (lf 97316510998665)) (lf 2105535) (lf 3408145) (lf 9371783753541599313964)) (node (lf 981886983952621706) (lf 7583965201) (lf 6346364587667236257808) (lf 9372026973210245202010)) (node (lf 22542605918217) (lf 6241820701) (lf 6420223625954293252120) (lf 738678859507204116))) (node (node (node (lf 84671925944459) (lf 945830694041763848) (lf 84671925944459) (lf 84671925944459)) (lf 8120639513) (lf 16980287669) (lf 6862972508620426952734)) (node (node (lf 954848893111279748) (lf 1044926379994726438) (lf 954848893111279748) (lf 954848893111279748)) (lf 117111478853765) (lf 3490079) (lf 8855364992568851546158)) (node (lf 1302559) (lf 46734814781461) (lf 7379409277394614468624) (lf 1157503178686709768)) (node (lf 32438747504683) (lf 6375989279) (lf 9372026936926361485336) (lf 945844442500841494)))) (node (node (node (node (lf 11074117765) (lf 945846092506480676) (lf 11074117765) (lf 11074117765)) (lf 61026049810447) (lf 2105565) (lf 8043555121041219354652)) (node (node (lf 7527046286980976582788) (lf 882783597256802318) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12685107381) (lf 69827377979483) (lf 8043735266125826129950)) (node (node (lf 13745439023113) (lf 127550328750122) (lf 13745439023113) (lf 13745439023113)) (lf 13490495625) (lf 3440993) (lf 8855419042361449857082)) (node (lf 1319069) (lf 5973401625) (lf 7822320286348798918672) (lf 1157515273583230988))) (node (node (node (lf 22541666230281) (lf 115459526115370) (lf 22541666230281) (lf 22541666230281)) (lf 11879653521) (lf 136355549880488) (lf 8855274910680699322396)) (node (node (lf 7600842263877932630150) (lf 7748371185964799000602) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 17114325179) (lf 1056889) (lf 7379535391378320605224)) (node (lf 50029859676187) (lf 1695823) (lf 3375485) (lf 9371927886321861476428)) (node (lf 1368103) (lf 50033349713947) (lf 6862891440528599253016) (lf 1157516373229092878))) (node (node (node (lf 92919001391241) (lf 17247977582) (lf 92919001391241) (lf 92919001391241)) (lf 12416639143) (lf 69826572574767) (lf 9372080982320913285148)) (node (node (lf 1220629) (lf 7231871364596804927524) (lf 1220629) (lf 1220629)) (lf 1515681) (lf 3522833) (lf 9372080991117006307372)) (node (lf 51129237069837) (lf 14027448465) (lf 9371630615761105649680) (lf 9372081028500401651824)) (node (lf 57727112224777) (lf 14832853205) (lf 7600842268271616311320) (lf 88520618491924))) (node (node (node (lf 42334217707533) (lf 945830695921139720) (lf 42334217707533) (lf 42334217707533)) (lf 12416622761) (lf 16644735156) (lf 7379508364282998194206)) (node (node (lf 1237015) (lf 8560172046994641551398) (lf 1237015) (lf 1237015)) (lf 116561655931012) (lf 3506477) (lf 8855419035764380090414)) (node (lf 52231030431771) (lf 117112149942421) (lf 6420223621556246741008) (lf 747686057956655112)) (node (lf 3892690987) (lf 17114587355) (lf 6641539521041959993372) (lf 747686059164614682)))) (node (node (node (node (lf 13221798021) (lf 141298250924068) (lf 13221798021) (lf 13221798021)) (lf 104465417232550) (lf 2105553) (lf 7527055294175667142684)) (node (node (lf 43433863553039) (lf 78073513754638) (lf 43433863553039) (lf 43433863553039)) (lf 16980091061) (lf 8523833403) (lf 9298140884738121613342)) (node (node (lf 31337759285257) (lf 127551536955434) (lf 31337759285257) (lf 31337759285257)) (lf 15638012041) (lf 3539297) (lf 9298239979323086733370)) (node (lf 29140078370853) (lf 5973286937) (lf 7600977371862391160848) (lf 882794047046451212))) (node (node (node (lf 39584029343753) (lf 10805428266) (lf 39584029343753) (lf 39584029343753)) (lf 1523892) (lf 2072817) (lf 9371846795140289593372)) (node (node (lf 1187857) (lf 8560036932408750424090) (lf 1187857) (lf 1187857)) (lf 516157) (lf 2105593) (lf 8855419032465845207080)) (node (lf 102814874558603) (lf 14027448463) (lf 3473789) (lf 9372026966613175435342)) (node (lf 3624255527) (lf 122610245066907) (lf 9371648634557661675544) (lf 88520216100878))) (node (node (node (lf 6198790635083801870468) (lf 7231862342004387381256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499287) (lf 13577380161132323012656) (lf 7379454321087469649950)) (node (node (lf 46732801187861) (lf 90167335796772) (lf 46732801187861) (lf 46732801187861)) (lf 2105505) (lf 3522841) (lf 9297996778346138517550)) (node (lf 85837127663781805736280076) (lf 6107619411) (lf 6862891436130552741904) (lf 88520216551438)) (node (lf 128105521160359) (lf 14832803997) (lf 7379535382582227583000) (lf 1157552657516003348))) (node (node (node (lf 95117487743115) (lf 7748380185467472363532) (lf 95117487743115) (lf 95117487743115)) (lf 67624059232299) (lf 16711868599) (lf 7379535385880762466334)) (node (node (lf 29688827412503) (lf 91266847686694) (lf 29688827412503) (lf 29688827412503)) (lf 14430052487) (lf 3440961) (lf 9298239972726016966702)) (node (lf 86441664369572614550798350) (lf 14295802005) (lf 7600833256674315042832) (lf 88519813447688)) (node (lf 33538124898317) (lf 14967038111) (lf 7600770212876601507868) (lf 945844442769276954))))) (node (node (node (node (node (lf 1138823) (lf 141297579933722) (lf 1138823) (lf 1138823)) (lf 11611185293) (lf 761937) (lf 9297870667660967264284)) (node (node (lf 95118293082253) (lf 76974002126860) (lf 95118293082253) (lf 95118293082253)) (lf 4094124077) (lf 17047404726) (lf 9150422816960100646942)) (node (node (lf 118207768879239) (lf 1044926380397887526) (lf 118207768879239) (lf 118207768879239)) (lf 14362935430) (lf 3457353) (lf 9371927873127721943092)) (node (lf 8191210140627843072142) (lf 122609976631447) (lf 9371729694952907980816) (lf 725160913262510092))) (node (node (node (lf 1122439) (lf 1157540564095877158) (lf 1122439) (lf 1122439)) (lf 3288702993) (lf 66528037642281) (lf 6863008536317934354460)) (node (node (lf 113809185431691) (lf 81368826855444) (lf 113809185431691) (lf 113809185431691)) (lf 8523341879) (lf 14020102025499227422780) (lf 7600842277067709333544)) (node (lf 101715094446217) (lf 6040420427) (lf 3506545) (lf 8855419050058031251528)) (node (lf 95119098552453) (lf 14564368537) (lf 9371927853336512643088) (lf 1044923633632083980))) (node (node (node (lf 92919001325703) (lf 107762944950340) (lf 92919001325703) (lf 92919001325703)) (lf 1515701) (lf 1679533) (lf 8043735265026314502172)) (node (node (lf 82209907429036952849072136) (lf 945840589646675994) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96718788214909369626001440) (lf 3514795) (lf 9372080988917983051816)) (node (lf 981871590655615114) (lf 5436448785) (lf 5756068777307456864272) (lf 9372081014206750490710)) (node (lf 100066833784966) (lf 6241869901) (lf 7600770210677578252312) (lf 141296774627342))) (node (node (node (lf 9597722763) (lf 747672313121783816) (lf 9597722763) (lf 9597722763)) (lf 8120639541) (lf 16980582613) (lf 7527046288075924013086)) (node (node (lf 117110136316053) (lf 945846089083928612) (lf 117110136316053) (lf 117110136316053)) (lf 5637734469) (lf 3490077) (lf 9371846805035894243374)) (node (lf 8117414157133615939732) (lf 14631469267) (lf 6198817656675055681552) (lf 725156514947497992)) (node (lf 8560118005452542083208) (lf 6376087583) (lf 9371864807339775852568) (lf 88520752709654)))) (node (node (node (node (lf 11074084997) (lf 141298250367012) (lf 11074084997) (lf 11074084997)) (lf 25841409253391) (lf 1827025) (lf 9371702679952213475356)) (node (node (lf 7527046280383705464964) (lf 8560036925811680657422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4094009373) (lf 13872528070709319761976) (lf 7600977379558972555294)) (node (node (lf 963857191877664902) (lf 107759522054186) (lf 963857191877664902) (lf 963857191877664902)) (lf 99135754527527676485861384) (lf 3424597) (lf 8043699252721969889338)) (node (lf 270361) (lf 1827031) (lf 8043618164838932889616) (lf 725164211797442572))) (node (node (node (lf 1237127) (lf 141298385240102) (lf 1237127) (lf 1237127)) (lf 11879702697) (lf 132506789159081) (lf 7527109337371195686940)) (node (node (lf 113811198697611) (lf 7748380190965030502422) (lf 113811198697611) (lf 113811198697611)) (lf 12819325111) (lf 2105473) (lf 9297942731852075089960)) (node (lf 7969822190145161560200) (lf 12249052440094493409292) (lf 3473785) (lf 9372081006510169096264)) (node (lf 94569275629700) (lf 51133398212635) (lf 5829873772398985314328) (lf 1157507577135939598))) (node (node (node (lf 110510650499205) (lf 1157552661676752978) (lf 110510650499205) (lf 110510650499205)) (lf 1482901) (lf 16980222125) (lf 9371927859933582409756)) (node (node (lf 7674638256168252850316) (lf 945840591525789722) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548449) (lf 3440913) (lf 7600977387255553949740)) (node (lf 1286173) (lf 14027448525) (lf 7379382255796850196496) (lf 9372081016405773746266)) (node (lf 57727112241189) (lf 8389369933) (lf 7379454317788934766616) (lf 1157515274120101908))) (node (node (node (lf 1155085) (lf 882780298721918984) (lf 1155085) (lf 1155085)) (lf 12416639157) (lf 16913465556) (lf 8043564129339985739806)) (node (node (lf 954862087519273109) (lf 91267652730918) (lf 954862087519273109) (lf 954862087519273109)) (lf 117111747289221) (lf 3506473) (lf 9150512897748741242926)) (node (lf 17044242358287) (lf 12544200349672429731860) (lf 7526983229984559317008) (lf 725160912994074632)) (node (lf 31888924573739) (lf 8523603999) (lf 9372080980121890029592) (lf 1157552657650221078)))) (node (node (node (node (lf 13221601413) (lf 1157540563961659428) (lf 13221601413) (lf 13221601413)) (lf 34637770711055) (lf 1810593) (lf 9297933718055750565916)) (node (node (lf 1171471) (lf 882783599672721422) (lf 1171471) (lf 1171471)) (lf 12685107373) (lf 69827377979451) (lf 8043744273325080887326)) (node (node (lf 31337759301653) (lf 7382581290) (lf 31337759301653) (lf 31337759301653)) (lf 15638077641) (lf 3473761) (lf 9150566947541339553850)) (node (lf 1319065) (lf 8120901717) (lf 7896107262643771342864) (lf 747686058225090572))) (node (node (node (lf 40133852274697) (lf 141301337702442) (lf 40133852274697) (lf 40133852274697)) (lf 16174686377) (lf 131957033337000) (lf 9150422815860589019164)) (node (node (lf 7600842271574581174410) (lf 738675009471676442) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12819292319) (lf 1056881) (lf 8043681228427855724584)) (node (lf 50031738724379) (lf 44535523139599) (lf 3391869) (lf 9372026965513663807564)) (node (lf 29689901285415) (lf 67626072694811) (lf 7379400274593406222360) (lf 88520215838734))) (node (node (node (lf 110511187435657) (lf 639585918843469832) (lf 110511187435657) (lf 110511187435657)) (lf 1564855) (lf 62129856700463) (lf 6346436652957855711262)) (node (node (lf 29139004497941) (lf 7748380198661611896868) (lf 29139004497941) (lf 29139004497941)) (lf 2105529) (lf 3408153) (lf 7379508373079091216430)) (node (lf 51129237020685) (lf 14027432137) (lf 5829873768000938803216) (lf 9372081032898448162936)) (node (lf 89464347826477860678582280) (lf 14832853197) (lf 9371729699350954491928) (lf 882794047583322132))) (node (node (node (lf 42334217805837) (lf 74774978871304) (lf 42334217805837) (lf 42334217805837)) (lf 12416622745) (lf 16913170612) (lf 8043591150937750011934)) (node (node (lf 30238650343447) (lf 882796794617561126) (lf 30238650343447) (lf 30238650343447)) (lf 116561924366468) (lf 3424565) (lf 9298140893534214635566)) (node (lf 34636696838159) (lf 14295916693) (lf 7379454313390888255504) (lf 1157516372826439688)) (node (lf 1417261) (lf 14967070879) (lf 6862900449926877265948) (lf 88521021145114)))) (node (node (node (node (lf 7231862348606289805445) (lf 141298251022372) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 104465417232526) (lf 1712289) (lf 7600842270470639566876)) (node (node (lf 43433863667727) (lf 693635711441780756) (lf 43433863667727) (lf 43433863667727)) (lf 16980091037) (lf 69827243499579) (lf 9371927861033094037534)) (node (lf 84628054252200188107210772) (lf 128107132035269) (lf 3408241) (lf 9372026955618059157562)) (node (lf 2953117733) (lf 8120901657) (lf 9371864802941729341456) (lf 88520081883148))) (node (node (node (lf 39585103151113) (lf 10805526570) (lf 39585103151113) (lf 39585103151113)) (lf 1523894) (lf 1974477) (lf 7600977378459460927516)) (node (node (lf 9346855575561) (lf 747682208726433818) (lf 9346855575561) (lf 9346855575561)) (lf 516153) (lf 2105585) (lf 9150566937645734903848)) (node (lf 120407194820747) (lf 14966972559) (lf 3506557) (lf 9372081009808703979598)) (node (lf 100617059377319) (lf 122060556427474) (lf 6198817661073102192664) (lf 945844441963970574))) (node (node (node (lf 7379382255801213173892) (lf 738665110645800968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819292327) (lf 111225898279995991730552880) (lf 8043537107742221467678)) (node (node (lf 28589181566997) (lf 90168141103140) (lf 28589181566997) (lf 28589181566997)) (lf 9445588753034933305504) (lf 3375389) (lf 9371783754641110941742)) (node (lf 85837127663781805736230924) (lf 49483795300435) (lf 7379400270195359711248) (lf 88520619204628)) (node (lf 128104447402121) (lf 16980353181) (lf 8043618169236979400728) (lf 88520619048980))) (node (node (node (lf 112709673787531) (lf 747674512145039372) (lf 112709673787531) (lf 112709673787531)) (lf 67623924883483) (lf 17047683286) (lf 7527109338470707314718)) (node (node (lf 47282624069655) (lf 91267652993062) (lf 47282624069655) (lf 47282624069655)) (lf 14430101639) (lf 3473729) (lf 9372026949020989390894)) (node (lf 86441664369572614550765582) (lf 8117540287063797563540) (lf 8043555114444149587984) (lf 945844441561317384)) (node (lf 11068316686594672508964) (lf 17114587343) (lf 7822131141761518780444) (lf 1157540563290570778))))) (node (node (node (node (node (lf 9262121092) (lf 747687708901818404) (lf 9262121092) (lf 9262121092)) (lf 12684992653) (lf 729169) (lf 9371657643955939688476)) (node (node (lf 95118293049477) (lf 693632416128122894) (lf 95118293049477) (lf 95118293049477)) (lf 4094124061) (lf 1693423836756508760) (lf 9297996769550045495326)) (node (node (lf 118209782161559) (lf 1044926381203193894) (lf 118209782161559) (lf 118209782161559)) (lf 14362984582) (lf 3490121) (lf 9372026952319524274228)) (node (lf 1318945) (lf 1761491) (lf 7379508356586416799760) (lf 1157506477490077708))) (node (node (node (lf 10134610055) (lf 1044926383820439590) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 62129453998121) (lf 7379517370382741323804)) (node (node (lf 96216999387271) (lf 81372048080916) (lf 96216999387271) (lf 96216999387271)) (lf 4228243487) (lf 1711438235534327868) (lf 8043564134837543878696)) (node (lf 6789122479188201341064) (lf 6040436811) (lf 3408249) (lf 9298239987019668127816)) (node (lf 99517145063557) (lf 14564270233) (lf 9372026932528314974224) (lf 88520082178060))) (node (node (node (lf 110511187370119) (lf 107762945048644) (lf 110511187370119) (lf 110511187370119)) (lf 12685058197) (lf 16980517069) (lf 8855419025868775440412)) (node (node (lf 82209907429036952849055752) (lf 1044919782925221914) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1564857) (lf 3547567) (lf 7527055302971760164908)) (node (lf 981886983952629915) (lf 7583965257) (lf 5829855753602429288464) (lf 9150666044325327929434)) (node (lf 100067236438150) (lf 8389369947) (lf 8043492068447412797464) (lf 725162013311025172))) (node (node (node (lf 10403029131) (lf 882780298319052808) (lf 10403029131) (lf 10403029131)) (lf 3825541145) (lf 16980582581) (lf 8043555122140730982430)) (node (node (lf 117110136348821) (lf 90168141660196) (lf 117110136348821) (lf 117110136348821)) (lf 5637767237) (lf 3359007) (lf 9371864819434403758126)) (node (lf 8117414157133615939724) (lf 14631485651) (lf 6346391609265000529936) (lf 1157502079175065608)) (node (lf 8560118009301034123400) (lf 8523604055) (lf 8043708241229526974488) (lf 882794047717539862)))) (node (node (node (node (lf 13221568645) (lf 882795697723179044) (lf 13221568645) (lf 13221568645)) (lf 61026049810471) (lf 2105567) (lf 6862963500321660567580)) (node (node (lf 7527046286980976582794) (lf 747675611656667150) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 8389107757) (lf 2040041) (lf 8043699237328807100446)) (node (node (lf 963870386419859607) (lf 107760327360554) (lf 963870386419859607) (lf 963870386419859607)) (lf 14027399365) (lf 3375457) (lf 9371864826031473524794)) (node (lf 270353) (lf 1761431) (lf 9297996761853464100880) (lf 1157509776025010188))) (node (node (node (lf 1368199) (lf 107762944606250) (lf 1368199) (lf 1368199)) (lf 16174686383) (lf 136904835670185) (lf 7822257242551085383708)) (node (node (lf 6420178585566483398790) (lf 747680009703178262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819325103) (lf 1056895) (lf 9371729708147047514152)) (node (lf 1269787) (lf 14832738501) (lf 3506553) (lf 9371873843126332932172)) (node (lf 98967322140804) (lf 67626206978075) (lf 6198808653873847435288) (lf 738678859104550926))) (node (node (node (lf 92919001325701) (lf 141301337931858) (lf 92919001325701) (lf 92919001325701)) (lf 1499191) (lf 138554572898476) (lf 9372026939125384740892)) (node (node (lf 7674638256168252850312) (lf 1044919784133427226) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2105533) (lf 3457297) (lf 9371927868729675431980)) (node (lf 15944730714125) (lf 14027448521) (lf 7526956208386795044880) (lf 9298276037806919712880)) (node (lf 57727112241161) (lf 6241755165) (lf 7822176175558769311768) (lf 747686058761961492))) (node (node (node (lf 24740957921293) (lf 8560172030501967134728) (lf 24740957921293) (lf 24740957921293)) (lf 12416639145) (lf 16913465524) (lf 9371729702649489375262)) (node (node (lf 954862087250813060) (lf 882796791396335654) (lf 954862087250813060) (lf 954862087250813060)) (lf 116561924391109) (lf 3391789) (lf 9298086850338686091310)) (node (lf 52228882915351) (lf 12544200349672429617172) (lf 8043492064049366286352) (lf 1157506477221642248)) (node (lf 3087368235) (lf 14967070935) (lf 6198817663272125448220) (lf 88520753365014)))) (node (node (node (node (lf 11074183301) (lf 1044925284308811812) (lf 11074183301) (lf 11074183301)) (lf 61026049777679) (lf 2105561) (lf 9371720694350722990108)) (node (node (lf 25840603766799) (lf 1044913185855455246) (lf 25840603766799) (lf 25840603766799)) (lf 16980091067) (lf 68727731871803) (lf 8855419026968287068190)) (node (node (lf 48929945346069) (lf 8187887658) (lf 48929945346069) (lf 48929945346069)) (lf 15638143177) (lf 3490145) (lf 9298140900131284402234)) (node (lf 1319057) (lf 5973385241) (lf 8043681215233716191248) (lf 88520081621004))) (node (node (node (lf 40134926082057) (lf 127554154201130) (lf 40134926082057) (lf 40134926082057)) (lf 12550856885) (lf 136355079848104) (lf 9297996768450533867548)) (node (node (lf 7600842271574581174406) (lf 747682205505208346) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 17114325175) (lf 2105599) (lf 9371846801737359360040)) (node (lf 50031738740763) (lf 61028197556239) (lf 3416479) (lf 9372062994310682837068)) (node (lf 3087335463) (lf 67626072629275) (lf 7526974227183351070744) (lf 141296773971982))) (node (node (node (lf 110512261177481) (lf 693629114372014088) (lf 110512261177481) (lf 110512261177481)) (lf 12282290327) (lf 69826438094895) (lf 6420223629252828135454)) (node (node (lf 46731190542357) (lf 747687706284572708) (lf 46731190542357) (lf 46731190542357)) (lf 1450145) (lf 3424537) (lf 7600896323561772761134)) (node (lf 85837127537679366701088780) (lf 1728595) (lf 6198808649475800924176) (lf 88519813898248)) (node (lf 92919941079177) (lf 14832804045) (lf 7379508360984463310872) (lf 88520618754068))) (node (node (node (lf 24191134990349) (lf 666609713483513868) (lf 24191134990349) (lf 24191134990349)) (lf 16711622809) (lf 17114800343) (lf 6863008537417445982238)) (node (node (lf 47830836387863) (lf 945847186716442662) (lf 47830836387863) (lf 47830836387863)) (lf 14430101705) (lf 3375425) (lf 9371927869829187059758)) (node (lf 52228882882575) (lf 14564368581) (lf 8043537100045640073232) (lf 88519813185544)) (node (lf 26941055131661) (lf 14967038159) (lf 7379409283991684235292) (lf 882794047985975322)))) (node (node (node (node (lf 9597689991) (lf 91270269976614) (lf 9597689991) (lf 9597689991)) (lf 855780697969049742) (lf 9445732885817342951584) (lf 9371729701549977747484)) (node (node (lf 42882966880271) (lf 7231871355800711905300) (lf 42882966880271) (lf 42882966880271)) (lf 4228341791) (lf 8255135803) (lf 9372026940224896368670)) (node (lf 84628054252200188107210760) (lf 128106595131529) (lf 3441009) (lf 9371864833728054919240)) (node (lf 3489988645) (lf 14564384981) (lf 8043708236831480463376) (lf 141296640016396))) (node (node (node (lf 84122371432583) (lf 17247977514) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 1974445) (lf 8043699236229295472668)) (node (node (lf 44531361898509) (lf 945840589646413850) (lf 44531361898509) (lf 44531361898509)) (lf 516145) (lf 3416479) (lf 9298239969427482083368)) (node (lf 120409073901723) (lf 122059751022734) (lf 3539325) (lf 9372026969911710318676)) (node (lf 96218610196615) (lf 999920078253867162) (lf 6420178589958019465240) (lf 1157552657113350158))) (node (node (node (lf 7379454313395251101828) (lf 7231871349203642138632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282290327) (lf 13577380161131920359472) (lf 8855193846986918133790)) (node (node (lf 46182978224149) (lf 882795691884707876) (lf 46182978224149) (lf 46182978224149)) (lf 1613893) (lf 3391773) (lf 7600959373956556062766)) (node (lf 86322065875085) (lf 120410953392339) (lf 7600761199080276983824) (lf 88521021857818)) (node (lf 6789194545579406164104) (lf 6376087639) (lf 7822320290746845429784) (lf 88520619147284))) (node (node (node (lf 86321394720901) (lf 945832893065019404) (lf 86321394720901) (lf 86321394720901)) (lf 12685107355) (lf 17047683254) (lf 7822257243650597011486)) (node (node (lf 87421443301511) (lf 8560235097389424853030) (lf 87421443301511) (lf 87421443301511)) (lf 14362984648) (lf 3506497) (lf 9372080992216517935150)) (node (lf 7010483411371519295630) (lf 1761367) (lf 9371720687753653223440) (lf 1044923633363648520)) (node (lf 11068316686594672508940) (lf 778333) (lf 8043492070646436053020) (lf 1157552657918656538))))))
set_option maxRecDepth 524288 in
private def p14748 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12f43a98413081e0b3c165806500ce0a0c1e087c50e3a125c3a54023808a00a425b84bb097a1d4420d82db05b20b2c06780230086010407184390f7e20a410c8839041a1bf2022c02502ea12dc25e85a7007e01142f541bf85b20b2c0df821e808b001400084bd096e12ec20782db05b20b54165802d005200bc0c281e70d3e011421887430a2e03dc39d80990f5905d625b84bd0b4e0014000803f0bd6063403686c10066089c01284d302ea130426680c70686145c39d4175806612dc25d84bd0ea209ac1ce818d09ae047c0798005000212f425b840f05b60b2c28b80290e761dac0c280990d3d041629080c681c310842454045897a12dc20d82db05b20bf401282fb0e76033c39485a7006a02643b5403f896e12ec01f804502060414240404581c200fc079806d097a12dc25d84b905b6001c0328067008a2584327869f12de041c3a183e902ea04c4490871c82eb12e425b84bd0ea60a441e8818b059e0b2c0ad84dd0992139c0bc829f05061c7207fc13307821d2a070c41705b60b540088009025900fe16c82d5059e0b2c01f87d0808b104c16d82cf00ce17940b2403f801201b425e84b709721d4c25d8751082e0b6c16a812901a603840038045008e03fc01f801f0d8210e4071869f0b4e09a43b187ed0f7e089c0ba816d129e1ffc0af864e81c30b6c16a84170252034c25b84bd081e0b2c03281850d3e1cdc070864e8e6f12e425b84bd0ea60f440c4806d0d6e1394262853d052212b425347358a6a129a398c51909b11ade148815c81c712f425b80e308461ada071c4bd096e038c394472f85b20b544ae459d884a167238fc40b09ae14ac28944cf8986133a07fc417081e0b6c16a82cb01fe254400f81848a87150c273470f84b208e2381c06712c11b9e1b482e48d6f10a436040e3884a1ada070c4bb0972038c07084708d7312e425b84bb0eaa12f43a9841b082e0c843968423006a1e02320c4bd09720b641678209089d1796126892689a712f425d8439096e1d442f586c10e5210a401b878083bb12f425d81dd0865131e26384d28b3b00cc3c0453782da1efa290c5210999148e01380ce8123106c16d82d90126024403280ce8a431304294848880930b6416a804912b5137e20d82db05b2015c068422987221232042c4bd09720b64167844f010a021e4998208810b01b425c84bd089e021c01884b70e6a12b420d840f05b20b2c1148641010a16740c7822b0696031c49484d1043a0cfc26286e70e5e149422a845a8353137c29b84d4810f12e425e844f040a12ec25b87370e6a0b6416a852103d21ae4212846f10a2021c03381a88a4312e425e844f00da12dc39a84ad0836103c16c82cb084208a432080850b3a063c115834b08be149426284d10186025410e833f0dce026c3974229896e12e439c84ad0826103c16782cb03160f4414884a70a7a1314272815b025e0a0c1e0870f026a1cca043c4b9097a113c25d84b70e6e1ce439a84ad04d208a42128087010a19041e8829112ea129c203853b08be039e2618520810f12ec25b8737097a1cd4212822904d2021c256841705b60b542ce808b0696117c28f84c10a5212341ca839d0e621794073812c835312dc25c87390826103c16782cb05060f0438784970e65021e25c84bd089e12ec25b87370e7212b420b82db05aa06a404380110c82148c004812d0bca0e74296c26b12e9148e25d84b70e6e12f439a84210846259c38f41a9897612dc39b84b90e7212f439a84ad082e104c16d82d5059e148c00681a9034a005c38186b9025a05a413284250bca19041ce89748a470b6416782088a0b1234186852d0a4614124bec013000d25ee25d84b908d925e6115834b018d25de115834b08bd25d614883d1091a129c29389738a6e14d24b8c23f08dd136e26384da92df12ec25b847e92db04d4402c497100925ae174846c92d3105c16d82d50252008409649678836105c00a800906412596089803c92c70e24183484f80d2001a30ac463109d0a3e1478289050a1852147c60f051e18da1efc4b307220f7c20549618596103c0c147cd8276001a287c40b0952150428745bf813602642df47cb85d20f5c19845d38f9a1f2c16e45c58b8a025c2e9495f89f20b1227bc4a909ee0b124aec1a303d1145e17c80068a17019c0444509898e146a279c4c10a5113be29b84ee879b14dc285432d898a145c2054201879a080419684f30a32142227bc4f70a83150c2a0495b805e079a4acc4bf0a4e1222410c37b01d51e4e3c9879105b90a661188299034608223e8c19512a2105c16e44f58a5613d2093c195024d1f3e3e787d105b916f60c881950b79207e40f882105b9255e126823a92ab0ca41914953849203a21d3c24b047104ae0ca83a7025525460ca812a82ff0644158817e929f0a4425883d1058a057427c894d8a6e137a4a5c2c50a42148c27e4949840a06c24a3c31105fd1ede10782170f6d251610681f29287019449d413982da04e24a0c279124524fe0fa81a0927b083c0f7493b802a001a49cc37108d924de10681b6926b0ca4192493180ca24c2499c4bb0972092c23749318052001a495c92b047924be25d84b7070e11f2496c37105e924ae12781ba92530024032801f000d249e25d84b908dd24961c483669247083c0f94921846e11ba48fc25908fd2476427820f1049) (ReplayFast.packedGroup 6 0x1a01fc025096e12e42f289690bda12ec3aa802305b6106c16c807b0e5a012436280290b3a033c2d540378bca12e425b84bb0eaa008c16d841b05b200dc4b485ed012201ec01f872d01a201242d5859d0d8902460128036807f12dc25c85e5006e25a42f68001000a0b6c20d82d9007e01ec39681fd0052033c045407b896e12e42f289690bda00fc16f84bb0eaa09ac01184ad05b6106c16c842303d61f6c01a81130b56148c3f6403f897212dc16d841b05b21ae42d58029019d00de25b84b902461c242f284bb0eaa008c16d841b082e0b6416a807b007e04b419085ed0e5a1ae421185ab0f0201ac067803700ca1b140f481a7000d00fe25b84b90ca6062c25d8755004612b4018809104d60e7401f8423084a1cb4362805700d616ac036822b0696041201fc4b9096e12ec3aa8091073a09ac0188653031612b4246852f0a32136408f806b0012001c25c84b7007e019c03286a10a6e1ffa048c03100f612e425b86530316179425d8755004612b416d841705aa17b4094810700aa016403585ab0d8a01b4115834b084a09a4063809109a20e2428c87450a5e08a2083c5e5096e12e409184bb0eaa008c396842308da0da406f87da812312e425b841708260df4083874080f712dc25c85e509761d5401184ad05be01ec396834708460e640488031061a141c28c852f090d024601184b9096e12ec3aa842305b6106c20b82d905aa04b43c085ed006a16ac0688943019d01ee25b84b902461c242f284bb0eaa008c16d841705aa0c4c09685ed00d600540fe80910e5e1b142ce85ab00f6001a0fec4bb097225aa0f5c34708460e642824123897612e44b841078fb6210c1b5884c810b0f4409186b680fb019c03e406b840201ac0428107097612e423682ed000d05f6007831305e1041e20d8413066103fe1b4846c81830f44148817c815b146427240ab897a12ec2194087810e193431c81370c0d021e120868902661c62035c2d9059e021c03540a58826103c1e0406b80d6179420982cf05b603040b38003097a12ec25c84b70836103c165846d089e0cc43e583c1050611c41818305014a02ac05680ff03fa0a64083879f0f321e3c3d181eb07661c62083c023097612e425b84ad082e0b6c16a8107025a01bc2d485ab0b32154c21183990a590a6625c84b70da619a436784c10d95041e20b82db05aa0174083812883fb12dc30b81fd03d618e2035c0c100d507f601184bb097212dc25682d905aa19442b186170c72181c147818f069608ac14f82990c1a0e4429a853b097e130c27c851d09e20b1422f81fd04d6108421181990b7607a402c863a872312e425b8653095a104c20784a7078e0f043264299884a09a4132c94b08bd090609a81310d39080616782d9010d03fe25b80ff0c3d040613e81f081ff12e425b86ff0dee25b436e40c1818224cc32040e181c2158c03a857e81c301c403986168183106c034897b0f96106c2078053867e0c0a011c4b7097a0b6c0118413059e014c32785e502d1014e25b84bb097a1d4416c82cb059e0b5402980f301c21f442f5826b073a12e43a9829107a20302070c4b7097a12e43a983d1052200c407f873f01c217ac25d8751073a09ac060c4ad0182129a070c0e100a603cc25c84b7097a1d4c14883d1031612b420b82db05aa04a4069817c81c3014c07984bd096e105c20782db05aa0b2c09781810d3e04cc070874a81ff014c07984b7097a104c20782db05960404097818101fe1a7a080c4b7097612f43a884b90ea6014c079829107a2105c16d82d502020e540c5826b01ae04840d4815882fb0564091c12309c904f606a82408247131429e84a681c30384080c4e70bd5038625b84bd0596103c02980f305b6060434f841301ee1d0c1af83be8183256429a40bf86be0df2042c4bd0972113a029c4b9096e12f43a9829107a212b402984bf0e69014e25c84b7097a1d4c148818b004612ec3a884ad0836105c16d82d909aa149c132870700a617ac1ce826b023e047401880d701a21cfc2d38033006a1b0439480bf0332068c368806f010a03841904085844a0b7c1748085068a080205fc4ad05b20b5407081e880a7105c16d82d509ce149c01184b7097612f43a884ad08360b6c16c81070e860e4405f85a701a2134c02986c104d2122a05fc4b7097612f43a881070e860e4413287070a2213a425c875307a2062c01184ad05320f7c15e82690d8225bc09e810102461a7c1f4840b02fa030405f876687bf12dc25e81070e86149c25b84bb097a1d441c884d6827b0b6c16a8417025a00c44b484b7097612f43a883910a22132c25c875307a2062c2568059009e1ca41a4840b07be03141f4874b012a1a7c4b0813d000d0a6601184bd096e089c11286c105321b42132c4d5096e12f425d8751099217ac13283910e86041c20b82db05aa139e2f28128820f041c4b74265896e12f425d875104ca149c26bc4ad0911134e029805501c51326132818b073a035408e40238902008a260c1331009120625d84b7123d11c625d84b912710bf60338006843f14ac26b417586fa11c203ec011000d011627d82c4807f0b6c03287028047008c01f8007097a12e425b82db05b20b2c0328067008a08644b086fd0d3e025c2d3807d00f6113a01fc4bd007e12ec16c82d5002600240ef84d30866259a022c4b9096e)) (q (ReplayFast.packedGroup 6 0xb5441288351266247440a81e1039a05a2261c4950de912b616c82d5059e0b2c3db84ad103d13060d2800d01560c820c0c40f059602cc05b80690212060225fc0a9047512b6109820f0f65050610781b6814f12e437784b70de20b3c165849509261b5c37482830282001a020c4bd0972106c20982d9059e0102030c4bd096e018405386e108a21b9202fc1c3097e017c25644bf9012206440d880d041e0552256c4ad0f0207343ba44ad8396074c414405f8012017a255c3d3078112a6124823a894f00bc0e344a587460e7c17f44a38ffa1fec16e44a186a20c0a246c02f0052222a22dc31f08b510ce10581f2812710cc171408f8126000c047448b86220bc2244c36905cd10ce1848432890f0dc41b14161828a064c0b0841e88e300bc22b4461861e0c0a22fc3110605117610981ee88b7003c1794347868e0b1222bc311060911561d58324887308340f7429d822603f2028c3dd053a0142219c423060510a60e9819c884f0dfc199830685fb07c40d0827905f901e605e8078884b019c49d442386660c8a205c01b03610fa6189802500b90bf611f823a85f300b417e418b81ce0be2042c18b01090f7e25889748183062c06043d58b7e171202bc39700ad012e258804a877f12cc245415b8316056a0acc18b02b1055e0c5815682bb062c0ae4399895e12a20c7c4b30911063625884a2818f063c06340c3831e030a090c18d024104760c6811c823f063408f43958962129a1c8c4b109410d7e25884a486ab12d422d43478a3213aa1a0c52b0a190c3628d840a85f3145420542ed8a22102a162c4ff0589062627e82c482f306240bc417b831205ea062c18f0189013e0c7804e85b712d44bb4299805a258a068c19701a1033e0cb80ce82cf064c0b34185832206120c0c191030109a625e8460825b065409641838322060a120c4b7095508a6162840b0a121402111c2c50a061402064c06501920232100c1c9037107f60e6819c83d7073c0dc41dd897a12ec35286ed084a1baa0bbc1dd10a1055625d815482cb12ec0b2415582aa05dc35584230d4505960b286bd08461ad2011c4bd0972008c3a484950e250776231884c8247124c0914061897a12dc03041d5876e0c9a0b2c4bd09761c943a384290d75055625e84bb02c9048e25e84bb0972048a071c4bb096e008c0718155084e1caa0dfc463123905de21284270dc505a625c84b70d5e1ab424986a682cb1be435484290dc1055625d84b701c61b0a094c333064d048e3a786bf08521c9a00fc49d092e007a083c21303e5041625b801f0dee125c36e40cd84f207ca054c27903e1029e22b8455004501fe2c0859b013a15b203dc07b0ade02742c1407b8132026c336406388c620d2030c6df0e46114c390405980c6000403040578316035c133812080ab0d541ea841e80a3064c0b4404b85221292021c4bd09760c44218404184120cc422740378a32134200fc4b9096e12ec3aa8023095a179401b8421009625a42f6818d04d60e7424685290a56133428f801f00da014402085ab04560d2c22e80c7006a00cc39686c505f21cf40df8054808312f425d82db08360b640678043008210e2028c01f00da12e425b84bb0eaa179402589690bda09ac01b8421095a0e7424685290a56147c266818d0046025402785ab014e02a437f873d04460d0422a845c809f08ac1a580c2803f012c01484b70972012c00f85ab0bca25a42f6804f005a014202ac4550dfd014602880bd0f56044c3d640518f0e044c3c5404f896e12e4025801f0b56013c011834b059e179420982db02d2194c25d875512d217b41358037084212b41ce848d0a5e146426c85290a56144c0c6840f05961dac3b3876f023e0554079840b030a05dc350404f804a012a00fc2db08360b64068801f0199012e01b8421097212dc25d8755097a12b403d804b009e17b4135839d091a14a4295851f00a2137c21940518842008c25c84b7095a25dc2d5404f897212dc16785e508260b6c02581690ca6062c01b807f00f600c421084bb083601542d5846d009e01c43e58738809f008c1a5822b095a031c26885190a4a25da025c03700fe01ec02581dd0062108425c84b709761d5401184ad05b20b2c036804f0bda015402c85ab0d8a063c115834b04d2031c26880070a32019427685250432075422e87b70dfd013e036807f006200dc21084b9096e12ec3aa8023095a0634135839d091a14a429584cd009e25e42d5404f897601fc01b807b097a015c219403f897600fa025c07f006e108425c84b709761d5401184bd095a014439684390732013c02585ed0b5609ac0824051897212dc01b842109761d5401184ad00a201342f685ab04d60e74082c48d0a5214ac28f897681230e241be407f80fe0b5401b82d900d602ac009848103bd01fe03d84b9096e12ec3aa82db05aa179420b812d0bda09ac01b8421095a0e7424685290a56144c0c6802308260b3c035831100fe0bdc39e834108da0df41af874d000e0f84033840b02ca0f24329407f896e12ec23e407b897600dc01fc4bd086100de2f284b9096e12ec3aa802305b6105c20982d5059e00dc0b2816900ce00fc03d812d0bda024439684230f0200d42d5807f000d024616d85e5007e0b3c209803702d205940338967000d01ee01f82cf0bca104c16d803702d2059403380498012) (q (ReplayFast.packedGroup 6 0x65c16b80d5003a1ac433981df037a02bc36a8059812e1eba00ec1950322042c169819305ae029411b81df02861acc32d81310fe1002e0c0819103261e6c07c800b0bee0bb40cb8191001615ac07c80fd03021e6c16982cd05ae0b2412f8784801703e40c0879b05a6065c0c982cd05ae0b24005801d01ea157416580fd0eca00340d3401d801603e40cb819300b215742c5801d01aa08042c4405981f20b3c07e80590f2a0244139824f0369069e0eb879280b303e400581810f36065c0ca81a70eca0164176826d037a09ca0d3c1b3001608c407c400b81f206043cd878500161d9416580f5034e03f416482d705a60b3412fc01705ba1e4a0d3c78500161d94165801d032e16242c581a7040308dc2c341a78302069c3cd41d785ca03640cf40fd832e06540e4803300b21d9207cc001032606542da8091003a176412f878901fa0dfc18240f5800606440c982790262050c3c6401d81220004127801d0392071200ec001032a0644127810b0f1203d4048801d03ae005c3b289650f09007600081950322093c085878903021e6c16982cd05ae0b243c9801d0eca002c3c282ed0b86080407c85e1017e177c06d819e85db035c172401d83021e6c16482d705a60b343c98031003a0b760cf81a7832a064c11f86e701d903d60c881950cb603d42e6409180020b4c0cb8191059a0b5c16481950f2a069c02c876501221e1400b8793039615d432d85cd059e06d412780f502161e22167c0010006065c0c882ce8123065c0ca81a700b21d943ca80910b9a073c3d282d9891e10da05fc419082a02fa100c1950322170c0018193028a178c099878c8123069c0cb819500b21d943ca818101a6007410080010322035c0898789021a024401981b8812310640cb84150122164a100c24f074d069e3ca841105a60b5c1648201049e08e40d381e1091e0b56120847e859f082c04b80af0f050b2e0cb8193032a15742da80330c1209b41058273049e06f40da879484e706540c985b5032217dc000810b0c4e03d43c4426d832606442fb81970aba000400180af052a18620c0c00f002a1d9416482d705a60b3400d8793030207240e5826d0f29060600780150eca00643c282730226060214ac0970f0506060008195032200543c4810b049e06e40c04273801e005401e876484db000412bc259038908c600081130301063e139826d038902de0098948816b02d400280b683070c6c012830282ff09ac0c7411180420442084c109047a05fc1588183070a08c2084c2b50212060c118c3f506cd07fe1d1839f0609037608980dc80ab0fbc02a41dd86560b9a0edc3d701fd06fe0178306836f0ff41204055874201520d2c26f0349042615a810907f606120d4c337064d0696118829501c506063ca8789014b06440ca80a482ef005c0c9819512a503ae00c80ea82eb064c0ca80ea82d30e2c1b1416587a225cc4a684ef06be056c13e81fe82c30ea413b812c81d30044074415583520472091c1db04a6071200fc01f02c1015600f805481ff007c20f40e3803e0b72067c20f0db9029e053869a819304cc31b40b38c7e1a3c098870c815717c433381350cc5029e38b81310c95029612b810a81070024064408186120b9203ec01102be03c2035c1cb0371018e249868880c300bc182405f8a820e62026c1cd036d01261d58326803f120400f4043849e08fc11c401f803e0b64165821a80830094024403f842e06da00fc933097a12ec16c82d5003e02ac218831b03be0964253401f9266007c40e883f007e12f425d84b705b20b544288041105a078410781cd02aa1aa4357845103ba0bdc23e4041926600bc0e181c9003e207425e84b900820ca422781f50339010600f8043109212ec25c80ff05cd00fe00f8852804707d40f8401f803e24bc30a401f897a12e420d8413081e00fc00f8029005e0cfc25680230972104c20786ef125e124c1de86e8803f007c020804d090212b2026c03f081e12f425c8413009a008e22886fb0926008c379404d8836103c00f8041067e0c0c02180a7009a25bc12c8082804724bc1de401f807e12f425c82cf05960a0c0528023003e124c38d84530db5008e25c802308a605a436c4041808612ec25b8069000e0184059892f12de11f412c82f70082104c20783bd0086018401f82d905aa004c00481df015605dc02f815502ca114c091404192660102030c41b05b20184020800d01a1018625e84b9010100fe49782cb059e018c14184bb096e106c20b840f05b20b544b78237007e00a40168025005e0cfc0c28951019e12b423e86f10cde17542c282fb0132018401a876a807f104c02184bb0972105c0358069000e00fc182804d00fa05d2026c4bd0972106c20b841306620104260844e807f01a400382d905aa096402682f7007e004c00481df0156038a01fc043097a12e420d841306620104227803f034a038e0718176809b01a4003841b05b20c0c0c08083009a0342035c41b081e0cfc1818259010601aa082c97305d9020e16c82d500ce001c4b380130012077c0554063897612dc031847e81030204041844e80c7018c209840f125e09641de81bf0209018e497806282d3114c2614043897612dc23f80430826103c4978259077a05dc262816910a5131602181770826103c1de824f02d220fc416820f037505a6021846305b2) (ReplayFast.packedGroup 6 0x1a042ee858d04e602140bf817309660e7412b8087055600dc389823104eb10841344153831208a42678153018508c625983df077e1c5c298844904460894364417f815a08c40428273032e16340ca85dd03221a040c3819304ae021c257817f0e2608ac01b822308060e5c29f8711072a119438b408584e6065c2c681950bba064434080ad030e064c161826104d6098c0ad81730e0211e404383ed08ce11a4053871107a20e5c06b8395010a14f40378071065a1b24059834b08961c4a139c28d05221c5c22186c8820b0e541a2810484cb08ac1a5826484db111c096418b8696062c16d421d8322064c056821d00be04cc0d2819508ca119c076867f01ae09b202fc0ad043a06940c88193032a095c043805f08ca119c076862f0c420364136c7df076e1f5a02fc191032617d415583e5019204b41e3805f072108760568191032604d409b8257010e12741f182a1043a1814144818d831a017e02f8532843b06440ca81930b5a119423380ed0bfa17cc0ebc0d90fbd06060c881930c8e04c434b417f883a0b5c247826882e702b40b98714814f02b40c88193014d05ce0c881930301056e056819103261c2c33b81330c4903860cb81930afa01c430940ad8322064c0a380ad0fe903560cb81910d22167c04b86e8819f0e1c1b340ad88220b2412080ac81830b5c164821c815b033c0b981910326051c056817f087a10fc0eb86c8815b033c0b981910326051c401827b0322064c0a380ad092a107416b82c9100209b4134848f08fe09643f9821b041e10ec37a40ad8322064c0a3875f059a0b5c0ca85e90c9a03843a683d101820e5406a853d0e0a02b4125815b00da01bc10486ce81c306440c98147032e11042218733011e03843c6426d893605fe0c88193028e1c6438987f902fe2002067c1910326051c401826d04e612643f982d70592200410d80ce84e706440c98147093e200a136c2590479075e0fa81970326023c3c6807300de18b20b9c2cd0322064c0a38803032e05cc13682d305ae0b2413981d682e706440c981471006065c0ca85610aa216342d284950b4608ec235824d02e61682139c23b08d60d92136c26d092e124c2c8426d8b1e12742d5425f891e10c20ebc4630945067619b832282ff1144193406380c6125c24a869c80c7018c340417381ae1f220b7c029015d0476196852f02fd013e26d84c703ad00de0b7834b045608a4162815102a600dc398804f02da04720b7c22b02e605c40b782c5006e1cc40ce423183221a040c982ab0546021c23c870a84031cc401b839b0401089e0c8826308d219d20aac1910a7e119411840c784ce089c01982c502aa00dc063425788220b24120423186be1a6a100c0350692075e09080c7829e031a0aac033044e055409041d1873a05fa0e1c4690c8906d60cb81910ad208ac34141a78322064c34281330c6903260c88193019106960c88193032a16cc09985c0833b013c0a7811c83031924098869882bb04c41e8869a82b306440c981950b8e04c42dc41578322064c24e8495014d04b60c88193092603260648686823309fc11d40e584ea03941d2812c821b0ddc1bc80fe81fb0c141a7830681f30d4413440f5855a06c40d281ae817f0c4421a4091870e0bfa02cc48f08dd00760ac81790a861372005c1970322064c0ca8003000206040058011003a15742a6856b00b2035c2c98091017e05142cb813305da1fda048c197032215ac0ca854d03261574086859501ee0bb43f34059832e00740ca854d0326157400580090022004c0c0800100060b4c16682d705921db43ae87d50ba6016407e80bf01f2164c1e583970232065c0ca854d032615740c3809101ea099c0e8828b023a055610f804482330aec15e815502b903f60cb81910ad6064c2ae81450b2e04cc3e440f980020b4c0058011059a0b2416b80130ba600243b6801d03021f5407c81cb0f9e07240e1820b03a2065c0c8856b032a153408c80590eba064c2ae8187017e164c1e580f50516066c0ae80ad058a0a7c0f687d280b3065c0c8856b032a1534086859501ee1f1a00ec00b0022002400e876d00b200cc16682d300260b5c16485d3030202443ea40f9859a0b4c16b82c90ba602460cb819305c60ca4048819c80b306540c985b50322170c02c812f0262176c16682c9050501660ca81930b6a002c008801d030203e41e5805881f30b943ea4059803a06540c985b502ae138c26784e1068213742a1805906ae002c00887c90322170c001836d0802101c07c817b057e030a07cc191032605143eb83ab032a170c04c832680b3000c0c981910016004400e87c9007b05142088415077900760058181003a06540c885c3032616d400480130002000c02c803d0286176c09880f8807b00040098009007903e63f880f901e900f602c8195032616d401e80f981b60b9201ec1950bae08dc01e81c901ea1dc40e28807039e0b6440b40f5832e064c17181a1065202460fa808e807b00f40cf877080b31de4407803d0392072c12b8822803b002c0048181000206440ca801d0ef2044c01987e70216093c05281b91045007600180010016004c004801d032e064c171832905ca023c06c893e803b0b4c0cb819103260b5c0ca8771022600cc3f1810b003a17dc30481df037a02bc02c8618803b06540c8877102261f8c085803305a6)))) (q (q (ReplayFast.packedGroup 6 0x5ac0a5415b866e039a06bc48f01ad02de12580b682b307e40f84157876623f20aac1cb10b1054e247813708de0f641be415188c623f209ec463116904de2478472826b092c0d8413188c6239a096c48f08f9035e241847d01ae0c1a090c30b0191047e1858964823b0e3419e8306820b0e0418c830481f30c5c1c0830481db072c0cf408d86520232073c3b3064d035e12a81b68193074c4b2408d83ea02ec04640c786d60b92062c3b306b9030e1f884aa8167064c0cb8088815b09640e040ab857211fa053c2070406038a026c20f0099021e016831707060c12042c02506360c1200fc067003d012e1a6804a80c700641bd82f280bf079416881e280af0acc01b404f86160b92025c34f05e1011612d8238806f0fcc120403585a60b5c0df81e6806706440c980ad018e01140568037006604d40c88195032604dc2d6826b073a065c2aa84b3030e12741f182a1006a18141e3828906be14f429f832d04460d141a582250bf2180422580aa806b00cc150803707c6127402280ad026a06440ca8193026e16b413581970aaa12cc0c38035078a17e4223844d0c0202ac115828509ed00d60568037006604d409b803505420f8c24e8045032206540c985ad073a12cc0c3850e806b064c0cb81910aaa0d141a585f9088e1802019c045096600dc05681970322061c0c981a5073a09ac0258133079215a412b808707c600cc01a834900be013c19682c1044a14f41ca80ab08920322019c0370322064c056804b0266095c04383e3032e15a41e48045034a0e74259818700660d1408e4033806e02b402581330322064c12b808707c60f2402281a504d60e74259841d05ae19f4019804f088e032413a83de809f06440cb8569030e1a0c0da834b009d00ce0c8867d0cf6065c2b4839d0966106420e803100661964171805703a20c8429382e9079a19fc06b836e809702b401b81a5032e064c2ad804b006a18ac04283c507860ebc31682e300c618ba042c037015a06440c985f5032e156c0d28257010e0aac1f2804504d60e742598187010a07442978531065a088c1a2834b0c5a18cc2258447051d02160c981970ab608ac1128633087e183a025c191032602b412b8087006e17d41f281970ab601140d2826b073a12cc0c380a7016618cc02582c1044a183c22584490c5a0414064404b8326061c0d281970ab606442fa83e5016618cc155804b068a0214136862c816708ac1a5804a814f02b401b83ad075e212a025c04b061a131c0624085832e064c2ad8187080a0d14316844b088e0a3c06482230a7e0d7a02bc191032e15a40c38421085a015a02fc0350692013e027830c80af062c341404580ae00dc05680450266064409a8685083a0b5c02f81b5085609a202fc045015a00dc09a813303221a1410e80c905220f241ca85330a82064c12b8087025a0f8c02f82bd0731017e02280ad006e04d409981910d0a0874064829107920e5429f819304ae021c2578057030e088c02f82a502b5017e2578191030e0b5c1648223055219ac0de821a80af00dc05680450266064409a8685032a17040cb8569079219641338033043a032414883950a72087c27a80570cfe11a409e8670808b00dc056805f0322064c0d381370c0500de01b8045015a064c31881970ac208ac0c08225087e184a025c16d02e21c7c08f4045832600dc31880ad0322011412b849b010d01160258193006e18c402282850886184a022c195032600dc2dc804b010a05cc13584b30c6206442ff829f030e01142798195032600dc2dc808503a205ca042c195032600dc2dc846708ca188c32280ed03ad018e17488468097064c01b81910bfe02b412b808700c6012c1ff8631014e0a2414f818c80c7029c031804b88220b240c88193015a029c01b804b0c61018e0c980370c620a242588063032217fc14f81950b7202b40c3835f0a7a14fc111826104d6098c31481730c4611e404383ed065a0e5c0e14063832600dc31881910bfe0a7c0ca85b9032e1584056818705ae1024202834506960d0c05981810c86112c22380a7051e018c1af853f0446099c135860b02e610ac07c4063815a10440c881930592012e24a80c2806f02b401b8063010a012c0c881930542031e12b8086810b065c0c880ad006e04c42b78193096a12c40c0869b088e1124347808f00e21d62031c197032202b401b81310ade064c112822b015610fc0c0404b832202b401b8131050e05640c381930096100c1c98397073a1a54349817308ee089c043822302aa11940ab404b832202b401b813102b2064c031826104d6098c33c81730cea11e40438467014e05740ab804b0a6615041cc83e708f61a52031c197032202b401b81310ade0a1c0ac8419030e064c20e818912be0b14073873104021a2c04280c700c6054c114815d079e05441e580b302421a4c223803105d20604190842104c9054e05680370262064432e868b083a0b5c0a98355030210b41344153832202b401b81310822064c16483390d220bdc34a83e7018709040434063830e00dc143895f010a088c29f8189099e065c0c880ad026215bc20881930592054c06183ff00de01c405580b3089a029c1af824100c502160cb8191015a00dc098856f050e064c1a2834b01660604223844b014e02ac0378164806f02b40cb8191030e064c20e82d7032a) (q (ReplayFast.packedGroup 6 0x107420a801f0661019606a8333003a107420a8331108200d403287b9066e211206ac84112aa007203cc1f900f101d606a811b00e201d42a5411b832e064c0ca80d50b6201cc2a240d79246083c13c892a8047008c08d40d5832606542db8197032a1744037854e8047065c0c88193004617e4037856c8047065c0c8819300ea01cc2aa401d804600740cb8193036a1e5a05ac7c308c61ef2036c3b70271008e00e806d016a20c4011832b01aa0eac00e883102e2008a06ac48906c902d6418883d10660ec406b4023905e0076011801d0116210406a87b900420eac0cb81910169046e0cb8191032619942f880710acd040604e81f2804700740cb81910046022c06a81010f7601a40148433015d04060458035065607c4080842301e50406195812f020200841d58170820307cc3ad8009032e06440c3819503f207dc0fd87af02ee1ea408d806f0a9e04042b6411b801206440c38193032a17e42db8101854e0fac0bd8115068d03ce0cb81930b361b34037863c81ab00d4011801d0822107404a81f300ff082c03f4023803a03540118783032e0644045879d00420eac05ac1f3041604a405a4023832e064c01140d5803a065c0c9805b0047008c047405b820e1e9a019c1970322065404e809b0a8d0076208841504f200cc11d801d0312016c06a824b0f21035613c803304760eac02d80d502e209e411d824b10210356125880e80b709e401983ab003a104420a818901aa016c06b8411082a06241d580e10f3a1e0c19383370f4d03860fc82fc81af20bc3cb81711061035613c8033082210541e0401d8822105413c80330322064c0a183c08013007400480d50652065c0c987e5006a023c3c480d703f21f8c125840a81af007406a8329001200d43f481970326023c3c487ef0822105406b800305ea0dc43f583bd0762038206bc01d01ae1fba004c01d0fd20354194819703261f9c1958789011e081400440d78fca00740c8819303e2040413c81430fc1035600e80d50fd102c60fc81ee80cb065c0c880650162000405940d5806a00743f281910326022c22a81a50f12051400180d508aa00cc00e827903e21f9206ac1f9026a1f8a02ec01b006a06b202dc191032601a40a1402b86ea0d8a013c81302ee1f6200ec01d000a035a00ec02b003a00d40db803304f2035c000802701661e0c3ca89450f2d007600e802701ad00860c88193035d007606a81b7006609e40de802101aa00d40db80f305a6065c0c8818703260b3416b82c9032a00ac10c81df00b61d8440f87771016072c05e85770aae15242b285730ae20f24146813307ca088410a801d02f2046c1a3405b81aa00ac0db803304f205644a288068043069c06a82d3032e0b5c0ca8021001e017402d831f005607820d3c0d5036e00cc13c81a7037b1ebc0ac87b4834f0b5c164802b0432105420e806d066200d4208807f867e01fa06ac24b0089025e04b81a7104d025e0e581cf102d01fe0cb81910326035403f80970d8e01bc30d4097812e026c34641b7882210541de819101c901760cb819500b906d601a808e81d7064c0ca837301d5068e18882f281af06440ca80d681ab065c0c880d5034606d403a8567013a15e20dac1970322064c2ac809d0aa9068e0c8819300e6026403885f081ab01ec03880d480f7065c0c9857b00ea157a01ac035005e01ec12c81c5034608e20d7c0690289042e3bd81130fad035e12d810a81ab06440c9861d012e17ea02ec02100b900d601a808b88220b3420a82c9011500d601a80d5006a20ac01a81f5087220ea06ac19703220b5c164821b0f8201a40b7403588220b3420a82c901aa00d4034808b85060f04019403583ea00d404540d583ea00d406a82d70592086c0cb8191015e022a06ac02901171ed449e87b0806b104420e8095067e01ec0c88193082a0b24120808b070e0bfc183848508fa0d9c0028001004a0f040a18237035e10bc01a408b8592104420e8095067e022c16b821b03ea10541de8033001609e40f68831106602a61d8883c81170b4c16682d70592022a03dc19703260b3416b8209088a002400a807a8117084c10b881e8013111416b82cd0412065c0c9800900f706dc045400b832e064403d80d480130b5c166820903ea000c00480a910610026001800900160eac0008411083a10540da80d7067e0c1c1c383bc81af065c0c880b105ee035a0dac1290605002e16b82cd034a0822004c2d7059a082400481b500da07d420c841d0642002c0de81c106161dc40d0823f047207f412c8772838307d440b81a103ea08fc25f41bd906e0c2c3bb41b585ae0b3410481f5036a06de03381b0836b20bc054c191032606c405481428363104420a83c10349069e0e981cf100d0696019841908220644166841d0592007c141418d838a08b40e3418b852e0a0a068c23301a1062603383c082e7092c0b941038206001a0b4c23f01bd055e0ab890311720edc47b415782ae0ed41d888b682af055c45e411184a208e2087c24b035503960b4838b04b6011408880e5021d06060a182b50479059e1ee816682ff0004125823902e703d411d40df8226037a02ac05505e505c6195832480ab0bd402a836482db0fc407f416585e60bc41cf81da82bb0c542508430829708341098900823b00a408e40a5801e0fa2015c02b0149028e05183ab04f2) (ReplayFast.packedGroup 6 0xf401c88b6807b231401e88b100d70e1c035403d918a016c45481b3070e02141b1885706ea00f2035c36306ce014c043403d913a22dc462806b049e0d8c11c836902d1001e01e8006809301241b3407b80f608ea05dc463122d01461b480d3047e036c06c847308ea058402885ae8073033c1c3803906c50296231890e80c7018c05280bb03a623ca05dc1cb014900e60178038808f0934023408f848e046201dc3290342037c06e81f505c2053401d80bb011d0336021819e80c308340dd824f019a08f2025c1cb126d010e02181b8806f123c0968483056e00da016c02f005900e61e981ff00c1008e01180390605008e0258460802f005c011404786f6011a030c02f00c1034614081808153004405440c3804a0412060c48f08da0a6c09b407589060fe423f403b822600ea037c07504d1018e052886f039a217a016c70f04b201ba00ec02d04b6018c00e40b584ba094c00f40b3848a0442054c15f0a15029e24c8458807b000c01e40a590b623840e788d2813f123c12f8437046a077a04ec15f01d1026e00d8008813309340224097849a08e2011c2490952008c11c408b817a027a044c38706ce0d8c043c30701fa0fc41e981ff0041018e183848507fa0acc120403987ee00e202bc00f010a116c0be8183073e0f5c1fb80570041011e23984750032018c077823b047203c413b829702ce04ec3e68103008d01ce0a28073029101fe0e9819e80bb017408480e480f70ab411c400980120e9a03ac491004101ce1588184808f011c09540719116052c474406f838e06340c7823d05260abc00f406986a60342032c315004101860df80fd07e2008202ec0e50716007409f836680b700b414c89250712021c1f8805501fa0ee40104057869a0c74178405586c6030c1b3403d86e200f41b14009801205ca029c00902fd00f60048054807300240b240358012029a019c0090219008e00480f48043002407f401f8012038a00ec25b0479002e00483d306fa0e1c07e816d060d002600e8193032e00240458067002a00d40444009803a064c0ca801f00062084045801f00d200d4010801d0012065c0ca8023001620c43dd80a50ef6042c05e854b03f2204401c81c900b9002e019808b003e01a43da800b06520c8c19b883a8067022c00f8069003a002c01a80210652065c0c88193032a0c9419183ab028e09e40f881f303f607e40fb80330f5e102c02e823f039200f40528768807b00840048113023601bc01c403387c2007400481970322061c0c98195066a084404e809b0066155408a8113022e0f2411480a50ead008e005808b003e01a419487d70f52014c191401f811606440c9801e80431e74045802100d2008c3c1402180160ca40458191032611540a2400b807a022c0c8819300160eac0a3827900ae0084011806103e6016a030c0350822107403f405b815220c2011c1910326022c00583ab028e09e4011402180ae002c1d581910326022c0a382790042008e02d87968043015c00583ab0322064c045801d007a00840a280031259008600583ab006a008c0c881930116051c13c8411083a20cc080833f0041015e0058195003a065c052803d0f061da403080570f7901863dd83b10f85015e00e8009032e065407580350f52044c03a403d8322064c0458069003f007c0a24021832603cc03d807300e2184200fc3ab0017002c1bf8021003e104420e808b00d20cfc0df40218116007c01a801d06fe001422b806900ce000c0ca8197014a0b4c0c982d7059208640f381ad012e0c1c1998021011600d40338009032e06440c980f70aca17bc04c8654803f0dfc004801f01ee00f40ca801d032e029404584110322064c20e82d7059200d410d8065067e251c0a2814300ae018400a80b280c30b4c16b81e70592086c04581970326142c0d6841d05ae09a416981e7032e06440c982cd012e082403040b3832a00740cb80a501160b4c0c88193059a107416b80010036115c0a2814303d2025c104826900ae01862b286570cc217bc32f80c10ca900f60df8061005e104420e80b3067d007e208841d016a0cfc00f40218b5e15242e485cb0b7a01bc14a401f806a065400e8197014a0dfc045819103260b5c16481bf0432051401e83630042251c00f800105d60c0200fc2d3032e06440c982d7032a079c0d680970b5e15242e483d5003d00f60c88193007a022a060c06f08a61e9a05ac197032200a41bf82d7015e0b2410d80b300c1026603780988167022c00e84110322064c20a884f028a0ef4175836281330c9c3ce402782020c9a010c01d0822105400a81890165007e03787828017002c06a801c8017022c2088415077a00840058411082a0ef405a8197032a15440c885c70822107404c833f0bcd002e0ca801d032e104420c80a5082a0ef40458191032610740a28021003e00d4001800b01a605d41b480b506ba1e84419877d004e02f40fc857c8017104420a83bd032a00740cb80a501160084004810b0252030400580b4812f025c3bf8771039a1dca08dc0dd001103561c3848680cb065c0c8816e80a71f5c19b87dc803b046c20a841d003a0cc403381910326050c13c819700ca111428580010652104406a883105c607cc184820b00a5035608d80d5075624d400e4053815e014a08dc415083a00740d8833081ab007420c84110322))) (q (ReplayFast.packedGroup 6 0x3e0038063000e23a416f80e110f60074033804110c6007c0078901002200ec17e823f033600fc08f8059003223fa00ec007120223a40cc80e110f600f40ab81a9003a02ac003801111d2038443d805505f90046003809300220162012c0390009008e0e6891a803b00b402b401b806e02e2008c19d1201003e43d801f114100160038005001e026c46b400f8332001400e80b3008e00bc01188af024e228c483805f10ca044c0e9800f00ae01b4015811d0066173c028807e800b240c47a800511460dac008400591ea001400b88d6800b006c0ab8025000a21f2012c17100b5006e0cc801f00c221f2008c00510fa077402d4005800e240c002801b06d20dac451824d12ae01ec0084005800a0004014805700b6242403288ec8037006c01288d68037001c481804d00b6006c45e402580b606640038903003622f400f806b1145006e0738427018900660038084801f23b404a801b001e006443e81f900f210a4194848b120d006e00389030062066403488f48033006445e800f00ae0be400f8425115e228c012886500b6044c003890300360da406f823f047208ec127827911da0a7407d835b004d006e0d182f3120e0c24064401980ae001c481805b02b62422007c0570006000400a800f0036006443e886511ae228c0398907085207e44764073817a117c476833303f20564045807704f205ac0a6814f028622f2036c015126101ae033804110ca01a60638309061601d4483406584260cdc22e819d011a028202ac1f500ca0b7c01483290106218c05b8055114201a447f801d01f2054c456823f007501a645080b700aa007409088ac80cb016c02b8901066e07544814063803a22b200fc24d00ce01f404e83a5047209c400f809912a1018647680e111ad016e003815111ed015e003888b08c6223a026c06712f9010e01c802e806b010c026806108c600d2026c04300c2001c056404380b6013449480070086035c02b404d80b60134070846301ae2212026c05b01c2001c026405b8072012a008c01100fa03c40b1828280af21cc2318874803f007c12181250139013606b8882806b035c44d401f811e057c068801f006a015a01cc04d0072001c02d403980c6013400b80650012004c034803910ed01a603180650012004c026836b08c607744404065816e0134003824b10fe01941b48009001a0e9c435824f03d604dc48c406583ba018e003804d01360176052890a80b702ec488404d874e092c127823b037209e40e481f103ea06aa01cc8a700722292023c37b008e093403e804c80b3001c2464055805a2352025c04b000e015202bc0cb0151015602488e480a70a4c14b8058809f044c07d404b82620126003804911b200b40274049805a0124231804a809f035c46a404b81ae235a024c46311b900fe0d483370426028c0834039876205c2003c0070052022201bc069015d00ae01480b4800f01ac06a80070056237c1c3808906c600941b4885d009e00dc471402b800e00ac449838701120d8c012836910aa00dc02788968057001c0158089004a21c401c88fb00962452015c039000e00ac01f8037070e0d8c1b48089004a035c434804f122500fe003803900560e1c044802510c200dc1b18369009e23e2015c8ef011200fc012886c800f01ac00383870056121c02a889501ae2242015c0cf0756001c02481a9005501261c38037090e001c0d98089004a01540318937013d00ae03088da800f00e40034021866e029c0d4400780ba012400380d5010d001e024802b00aa0e1c04480cf000e0d8c00283ab07760c9c1998091094a0c24010830f1156227c42f896500a6018a02ac387019e0d8c1d58369064e0ccc0408090809301ac2108048805f00bc02b4049809200dc01c88ea809300e4024888d070e0d9c1d581a91209012602d8039009200f41c3836300aa0da44a382ff010222ac47a806d111101260328333070e0122032c38706c60d9c17f83a307760ee4032402180420ee41b083db00e501b613e806c816b0cec23040b186560b9c1ac817080170dac172830905b1001e012800b001e001a005c025019e0e1c061800b06c500ae1c3802a80df01bc48c40ad81ae2262021c1cb008603b204fc867121a00fc448406f839a033201fc1cb007d00f6016803d117a118c01e88b901aa00f445e806f08c622e4210808680df00f404f803d117200f401b88ba807b00f4056806e809b0dec126895700f6062c23a403d807a02b405880d5119a0354465804d117d02c606a88b2815b00f402bc057062201d2037c13d08c6233c460804d11a100f6037813d007a02b41d888c101ae2342056c4631182234410781a90162221c43c892902aa0502037c0ad00de021c45f88cb009a2332037c037117e233410781bb049e01ba056c8b3006e021e1c3836706c601542558087012212942068025064100de1c3803706cd00761c7801c81570044498409f88c622f2037c23d12822332017c48f005e11c4037815d02460e340ec809f00660302037c02f08be11c41fb8311015a02fc21b822f06a201bc019832f05dd027e05a801f0156129a011c00f06260094011830480eb123c04f8437058e09bc03a82d4810b03e40a9403d807a118c464403d918a00f406a88c2807b00f44628085118e0d8c1b38369010e00940278856810b0e1c462403d918a) (q (ReplayFast.packedGroup 3 0x2284004800300020034009824b074e218c022823b049e24044568279009e07c40b5810703e607d402b820b0036043a005c035000b0054231800b007200b4002400b8016004200ac0070016236401c802d11d1004646d80490017002c003805d005a003c021802d001e004423180148017002c00ac007005a003c037802d001e0334003802d001e07240e582d9063621aa005c0bb002a00b40078463114e0334016800f03920734005891a802b00b40078463012e255c15680b11102007c14180530023008c066400f801e118c002400f80b6001c00788f11202004400a80051262015c03880208023001c43d80e111d1) (ReplayFast.packedGroup 0 0x2c016800f005a012c0128007000a012c01c8463002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14748 : (runProg 6 (evenMask 217) (s14748,get4 s14748 0) p14748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h99 h118 h119 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u115 := (R u123 (R u113 (R u99 Z2615 99) 113) 123)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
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
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s14748 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6334 u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1121 u54 54),(R u48 Z2457 48),Z5069⟩,⟨⟨Z285,(R (R Z6981 u85 85) u125 125),Z285,Z285⟩,(R u89 Z1504 89),(R u123 (R Z3048 u121 121) 123),Z5263⟩,⟨⟨Z544,(R Z7614 u119 119),Z544,Z544⟩,(R u99 (R Z1813 u97 97) 99),Z3619,Z5603⟩,⟨Z773,(R u123 (R u99 Z2223 99) 123),Z4817,Z6008⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6404 u85 85),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1203 32),Z2628,Z5116⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z7220,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,(R u32 Z1576 32),(R (R Z3179 u54 54) u58 58),Z5312⟩,⟨Z591,Z1870,Z3829,Z5764⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R u112 Z2273 112),Z4884,Z6074⟩⟩,⟨⟨⟨Z173,(R Z6538 u101 101),Z173,Z173⟩,(R (R Z1330 u25 25) u58 58),(R u118 (R u117 Z2768 117) 118),Z5164⟩,⟨⟨Z360,(R (R Z7433 u85 85) u125 125),Z360,Z360⟩,(R u32 Z1633 32),Z3333,Z5414⟩,⟨Z664,(R u48 Z2038 48),Z3880,Z5852⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2345 u101 101) u125 125),Z4926,(R Z6154 u119 119)⟩⟩,⟨⟨⟨Z192,(R Z6810 u101 101),Z192,Z192⟩,(R u32 Z1419 32),(R Z2891 u119 119),Z5207⟩,⟨⟨Z497,Z7525,Z497,Z497⟩,Z1723,Z3454,Z5547⟩,⟨Z706,(R (R Z2130 u97 97) u121 121),Z4763,(R Z5907 u85 85)⟩,⟨Z1037,(R u48 Z2403 48),Z5015,Z6234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6352,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1142 u85 85),(R u48 Z2468 48),Z5078⟩,⟨⟨Z294,Z7097,Z294,Z294⟩,(R u32 Z1523 32),(R (R Z3075 u58 58) u59 59),Z5267⟩,⟨⟨Z557,(R (R Z7629 u119 119) u125 125),Z557,Z557⟩,Z1818,Z3677,Z5652⟩,⟨(R u48 (R u32 Z787 32) 48),(R u99 Z2230 99),Z4839,Z6038⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z6428,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R u32 Z1219 32),Z2648,Z5133⟩,⟨⟨Z333,(R Z7299 u101 101),Z333,Z333⟩,(R u32 Z1581 32),(R Z3234 u59 59),Z5336⟩,⟨Z614,Z1924,Z3860,Z5785⟩,⟨Z926,(R u112 Z2287 112),Z4902,Z6102⟩⟩,⟨⟨⟨Z177,(R Z6568 u125 125),Z177,Z177⟩,(R u89 Z1341 89),(R u118 Z2775 118),Z5184⟩,⟨⟨Z380,(R (R Z7467 u101 101) u125 125),Z380,Z380⟩,(R u96 Z1646 96),Z3341,Z5459⟩,⟨(R Z669 u73 73),(R u48 Z2048 48),Z4735,Z5864⟩,⟨Z989,(R u48 Z2352 48),Z4937,Z6174⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6821 u85 85) u101 101),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1431 32),(R u122 Z2988 122),Z5221⟩,⟨⟨(R Z506 u73 73),(R Z7571 u85 85),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1749,Z3462,Z5561⟩,⟨Z723,Z2136,Z4773,Z5958⟩,⟨Z1041,(R u48 Z2408 48),Z5050,(R Z6262 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6370 u101 101),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1162,(R u112 Z2476 112),Z5094⟩,⟨⟨Z298,(R Z7108 u85 85),Z298,Z298⟩,(R u32 Z1535 32),(R u122 Z3092 122),Z5287⟩,⟨⟨(R Z564 u73 73),(R (R Z7660 u85 85) u101 101),(R Z564 u73 73),(R Z564 u73 73)⟩,(R u99 Z1847 99),Z3759,Z5733⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2248 48),Z4858,Z6046⟩⟩,⟨⟨⟨Z141,(R (R Z6462 u85 85) u101 101),Z141,Z141⟩,(R u96 Z1238 96),(R (R Z2675 u114 114) u115 115),Z5143⟩,⟨⟨Z348,(R Z7403 u101 101),Z348,Z348⟩,(R u96 Z1601 96),(R u48 (R u32 Z3280 32) 48),Z5342⟩,⟨Z621,(R Z1972 u101 101),Z3864,Z5801⟩,⟨(R (R Z934 u81 81) u114 114),Z2312,Z4906,Z6118⟩⟩,⟨⟨⟨Z182,(R Z6672 u125 125),Z182,Z182⟩,(R u123 (R u89 Z1390 89) 123),Z2795,Z5191⟩,⟨⟨Z405,(R (R Z7485 u119 119) u125 125),Z405,Z405⟩,(R u96 Z1652 96),Z3397,Z5505⟩,⟨Z678,(R u112 Z2064 112),Z4746,Z5870⟩,⟨Z1001,(R u48 Z2364 48),Z4957,Z6184⟩⟩,⟨⟨⟨Z262,(R (R Z6859 u101 101) u119 119),Z262,Z262⟩,(R u96 Z1445 96),(R u122 (R Z2995 u121 121) 122),Z5236⟩,⟨⟨(R Z510 u73 73),Z7590,(R Z510 u73 73),(R Z510 u73 73)⟩,(R (R Z1761 u97 97) u114 114),Z3531,Z5565⟩,⟨Z739,(R u122 Z2170 122),Z4784,Z5974⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R u112 Z2429 112),Z5058,Z6294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z6380,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1195 u85 85),(R u112 Z2483 112),Z5105⟩,⟨⟨Z309,(R Z7154 u119 119),Z309,Z309⟩,(R u96 Z1556 96),(R u57 Z3117 57),Z5304⟩,⟨⟨Z573,(R Z7667 u85 85),Z573,Z573⟩,(R u99 Z1853 99),Z3763,Z5746⟩,⟨Z883,(R u48 Z2259 48),Z4867,(R Z6056 u85 85)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R Z6472 u85 85),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z2680 u114 114),Z5147⟩,⟨⟨Z352,Z7416,Z352,Z352⟩,(R u96 Z1607 96),(R u112 (R u96 Z3306 96) 112),Z5389⟩,⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z1997,Z3876,Z5816⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z2328,Z4916,Z6130⟩⟩,⟨⟨⟨Z187,(R Z6792 u125 125),Z187,Z187⟩,(R u123 (R u89 Z1401 89) 123),(R (R (R Z2813 u51 51) u53 53) u183 183),Z5197⟩,⟨⟨Z475,(R Z7505 u85 85),Z475,Z475⟩,(R u96 Z1656 96),Z3437,Z5537⟩,⟨Z694,(R u57 Z2089 57),Z4754,Z5879⟩,⟨Z1022,(R u112 Z2386 112),Z4992,Z6206⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6945 u125 125),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,Z1466,(R u123 Z3032 123),Z5253⟩,⟨⟨Z531,(R Z7606 u101 101),Z531,Z531⟩,(R u99 Z1798 99),Z3615,Z5581⟩,⟨Z747,(R u122 Z2179 122),Z4799,Z5990⟩,⟨Z1101,(R u112 Z2433 112),Z5064,(R Z6318 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6346 u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u118 Z1137 118),(R u48 Z2461 48),Z5070⟩,⟨⟨Z286,(R Z7018 u119 119),Z286,Z286⟩,(R (R Z1516 u85 85) u125 125),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5264⟩,⟨⟨Z546,(R Z7617 u125 125),Z546,Z546⟩,(R (R u99 (R Z1814 u97 97) 99) u115 115),Z3620,Z5624⟩,⟨Z774,(R u99 Z2224 99),Z4821,Z6030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6410,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1210 32),Z2645,Z5122⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z7226 u125 125),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,(R u32 Z1578 32),(R (R Z3180 u54 54) u58 58),Z5330⟩,⟨Z593,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3830,Z5767⟩,⟨Z920,(R u112 Z2279 112),Z4896,Z6076⟩⟩,⟨⟨⟨Z174,Z6548,Z174,Z174⟩,(R u89 Z1336 89),(R u118 (R u117 Z2769 117) 118),Z5167⟩,⟨⟨Z377,(R Z7445 u101 101),Z377,Z377⟩,(R u32 Z1638 32),Z3335,Z5416⟩,⟨(R Z665 u73 73),(R u48 Z2039 48),Z3881,Z5859⟩,⟨(R (R Z985 u81 81) u115 115),(R u48 Z2349 48),Z4927,(R Z6166 u125 125)⟩⟩,⟨⟨⟨Z193,Z6811,Z193,Z193⟩,(R u32 Z1425 32),(R u57 (R u49 Z2910 49) 57),Z5211⟩,⟨⟨Z498,(R Z7540 u101 101),Z498,Z498⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z3455,Z5548⟩,⟨Z714,(R (R (R Z2133 u73 73) u97 97) u121 121),Z4767,Z5930⟩,⟨Z1038,(R u48 Z2404 48),Z5016,Z6238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6354 u85 85),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1148,(R u48 Z2471 48),Z5083⟩,⟨⟨Z295,Z7100,Z295,Z295⟩,(R u32 Z1531 32),(R Z3077 u59 59),Z5272⟩,⟨⟨(R Z559 u73 73),(R Z7645 u85 85),(R Z559 u73 73),(R Z559 u73 73)⟩,Z1834,Z3708,Z5658⟩,⟨(R u48 (R u32 Z793 32) 48),(R u123 Z2231 123),Z4849,Z6040⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6434 u119 119),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1221 32),Z2672,Z5138⟩,⟨⟨Z341,Z7322,Z341,Z341⟩,(R u32 Z1582 32),(R (R Z3261 u119 119) u125 125),Z5337⟩,⟨Z616,Z1931,Z3861,Z5787⟩,⟨(R (R Z931 u81 81) u114 114),Z2295,Z4903,Z6104⟩⟩,⟨⟨⟨Z179,(R (R Z6626 u101 101) u125 125),Z179,Z179⟩,(R u122 (R u89 Z1342 89) 122),(R u118 Z2776 118),Z5185⟩,⟨⟨Z391,Z7468,Z391,Z391⟩,(R u96 Z1647 96),Z3393,Z5463⟩,⟨(R Z670 u73 73),(R u48 Z2050 48),Z4736,Z5865⟩,⟨Z992,(R u48 Z2361 48),Z4938,Z6178⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R Z6822 u85 85),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u32 Z1432 32),(R u122 Z2991 122),Z5224⟩,⟨⟨(R Z507 u73 73),(R Z7572 u85 85),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1753,Z3465,Z5562⟩,⟨Z724,Z2145,Z4774,Z5960⟩,⟨Z1044,(R u48 Z2410 48),Z5053,Z6266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6374,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1164,(R u112 Z2479 112),Z5097⟩,⟨⟨Z299,(R Z7129 u101 101),Z299,Z299⟩,(R u96 Z1546 96),Z3108,Z5293⟩,⟨⟨Z567,(R (R Z7661 u85 85) u101 101),Z567,Z567⟩,(R u99 Z1848 99),Z3760,Z5743⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2249 48),Z4861,Z6048⟩⟩,⟨⟨⟨Z158,(R Z6466 u85 85),Z158,Z158⟩,(R u96 Z1244 96),(R (R Z2676 u114 114) u115 115),Z5144⟩,⟨⟨Z349,Z7404,Z349,Z349⟩,(R u96 Z1602 96),(R u48 (R u32 Z3283 32) 48),Z5363⟩,⟨Z622,Z1977,Z3873,Z5810⟩,⟨Z936,Z2313,Z4910,Z6120⟩⟩,⟨⟨⟨Z184,(R (R Z6700 u119 119) u125 125),Z184,Z184⟩,(R u123 Z1395 123),Z2796,Z5192⟩,⟨⟨Z459,Z7491,Z459,Z459⟩,(R u96 Z1653 96),Z3399,Z5508⟩,⟨Z680,(R u112 Z2065 112),Z4750,Z5871⟩,⟨Z1005,(R u112 Z2375 112),Z4971,(R Z6186 u85 85)⟩⟩,⟨⟨⟨Z263,(R Z6865 u119 119),Z263,Z263⟩,(R u96 Z1450 96),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5237⟩,⟨⟨Z512,Z7591,Z512,Z512⟩,(R (R Z1762 u97 97) u114 114),Z3533,Z5577⟩,⟨Z740,Z2171,Z4785,Z5978⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R u112 Z2430 112),Z5060,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6388 u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1196 u85 85) u119 119),(R u112 Z2484 112),Z5106⟩,⟨⟨Z310,(R (R Z7169 u119 119) u125 125),Z310,Z310⟩,(R u96 Z1558 96),(R u57 Z3118 57),Z5305⟩,⟨⟨Z579,(R (R Z7677 u85 85) u125 125),Z579,Z579⟩,(R u99 Z1854 99),Z3764,Z5748⟩,⟨Z894,(R u48 Z2260 48),Z4868,Z6062⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R (R Z6478 u85 85) u119 119),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u118 (R u117 Z2762 117) 118),Z5156⟩,⟨⟨Z353,Z7417,Z353,Z353⟩,(R u32 Z1627 32),(R u112 (R u96 Z3309 96) 112),Z5408⟩,⟨Z652,(R u99 Z2010 99),Z3877,Z5834⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z2334,Z4920,(R Z6138 u101 101)⟩⟩,⟨⟨⟨Z188,Z6796,Z188,Z188⟩,(R u123 (R u89 Z1402 89) 123),(R Z2864 u54 54),Z5198⟩,⟨⟨Z478,(R (R Z7508 u85 85) u119 119),Z478,Z478⟩,(R u96 Z1657 96),Z3439,Z5540⟩,⟨Z695,(R u57 Z2095 57),Z4757,Z5883⟩,⟨Z1024,(R u112 Z2387 112),Z5002,Z6212⟩⟩,⟨⟨⟨Z276,Z6964,Z276,Z276⟩,Z1475,(R u123 Z3035 123),Z5258⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R (R Z7608 u101 101) u119 119),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,(R u99 Z1800 99),Z3616,Z5582⟩,⟨Z748,(R u122 Z2182 122),Z4805,(R Z5998 u101 101)⟩,⟨Z1103,(R u112 Z2434 112),Z5065,Z6322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6348 u125 125),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u118 Z1140 118),(R u48 Z2462 48),Z5071⟩,⟨⟨Z287,(R (R Z7033 u119 119) u125 125),Z287,Z287⟩,(R u32 Z1521 32),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5265⟩,⟨⟨Z547,(R Z7619 u119 119),Z547,Z547⟩,(R (R u99 (R Z1815 u97 97) 99) u115 115),Z3656,Z5646⟩,⟨Z775,Z2228,Z4825,Z6034⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z6424,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u32 Z1215 32),Z2646,Z5127⟩,⟨⟨Z330,(R (R Z7230 u85 85) u101 101),Z330,Z330⟩,(R u32 Z1579 32),(R Z3182 u54 54),Z5332⟩,⟨Z605,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3831,Z5779⟩,⟨Z921,(R u112 Z2281 112),Z4897,Z6078⟩⟩,⟨⟨⟨Z175,(R Z6554 u119 119),Z175,Z175⟩,(R u122 (R u89 Z1337 89) 122),(R u118 (R u117 Z2770 117) 118),Z5173⟩,⟨⟨Z378,(R Z7461 u101 101),Z378,Z378⟩,(R u32 Z1642 32),Z3337,Z5417⟩,⟨(R Z666 u73 73),(R u48 Z2045 48),Z4733,Z5862⟩,⟨(R (R Z986 u81 81) u115 115),(R u48 Z2350 48),Z4929,(R Z6168 u125 125)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6817 u125 125),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1426 32),(R u122 Z2984 122),Z5213⟩,⟨⟨Z501,(R Z7548 u119 119),Z501,Z501⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z3456,Z5550⟩,⟨Z720,(R (R (R Z2134 u73 73) u97 97) u121 121),Z4768,Z5954⟩,⟨Z1039,(R u48 Z2405 48),Z5028,(R Z6246 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6356 u85 85),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1160,(R u112 Z2474 112),Z5087⟩,⟨⟨Z296,Z7101,Z296,Z296⟩,(R u32 Z1533 32),(R Z3078 u58 58),Z5277⟩,⟨⟨(R Z560 u73 73),(R (R Z7648 u85 85) u119 119),(R Z560 u73 73),(R Z560 u73 73)⟩,Z1844,Z3710,Z5720⟩,⟨(R u48 (R u32 Z796 32) 48),(R u123 (R u99 Z2232 99) 123),Z4854,Z6042⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z6448 u125 125),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,(R u96 Z1232 96),Z2673,Z5139⟩,⟨⟨Z342,Z7325,Z342,Z342⟩,(R u96 Z1599 96),Z3264,Z5338⟩,⟨Z617,(R Z1950 u54 54),Z3862,Z5788⟩,⟨(R (R Z932 u81 81) u114 114),Z2304,Z4904,Z6108⟩⟩,⟨⟨⟨Z180,Z6632,Z180,Z180⟩,(R u122 (R u89 Z1343 89) 122),(R u118 Z2780 118),Z5186⟩,⟨⟨Z403,(R Z7470 u119 119),Z403,Z403⟩,(R u96 Z1650 96),Z3394,Z5473⟩,⟨Z671,(R u112 Z2058 112),Z4741,Z5868⟩,⟨Z993,(R u48 Z2362 48),Z4942,Z6180⟩⟩,⟨⟨⟨Z247,(R Z6840 u101 101),Z247,Z247⟩,(R u96 Z1440 96),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5230⟩,⟨⟨(R Z508 u73 73),(R (R Z7577 u85 85) u125 125),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1756,Z3514,Z5563⟩,⟨Z735,(R Z2159 u58 58),Z4775,Z5962⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R u48 Z2411 48),Z5056,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6376,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1165,(R u112 Z2480 112),Z5100⟩,⟨⟨Z300,(R Z7133 u119 119),Z300,Z300⟩,(R u96 Z1547 96),Z3109,Z5298⟩,⟨⟨Z568,(R (R (R Z7663 u85 85) u101 101) u119 119),Z568,Z568⟩,(R u99 Z1850 99),Z3761,Z5744⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2254 48),Z4862,Z6050⟩⟩,⟨⟨⟨Z159,(R Z6468 u85 85),Z159,Z159⟩,(R u96 Z1245 96),(R (R Z2677 u114 114) u115 115),Z5145⟩,⟨⟨Z350,(R Z7410 u125 125),Z350,Z350⟩,(R u96 Z1604 96),(R u48 (R u32 Z3284 32) 48),Z5377⟩,⟨Z628,Z1981,Z3874,Z5813⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z2314,Z4911,(R Z6122 u85 85)⟩⟩,⟨⟨⟨Z185,(R Z6740 u101 101),Z185,Z185⟩,(R u123 (R u89 Z1399 89) 123),Z2797,Z5193⟩,⟨⟨Z471,Z7494,Z471,Z471⟩,(R u96 Z1654 96),Z3433,Z5511⟩,⟨Z689,(R u112 Z2067 112),Z4751,Z5872⟩,⟨Z1014,(R u112 Z2376 112),Z4978,Z6194⟩⟩,⟨⟨⟨Z267,(R (R Z6880 u119 119) u125 125),Z267,Z267⟩,(R u96 Z1451 96),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5242⟩,⟨⟨Z518,(R Z7596 u125 125),Z518,Z518⟩,(R (R Z1763 u97 97) u114 114),Z3566,Z5579⟩,⟨Z741,(R u122 Z2172 122),Z4789,Z5980⟩,⟨Z1095,(R u112 Z2431 112),Z5062,(R Z6302 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z6400 u125 125),Z87,Z87⟩,(R (R Z1198 u85 85) u119 119),(R u112 Z2485 112),Z5107⟩,⟨⟨Z320,(R Z7194 u101 101),Z320,Z320⟩,(R u96 Z1561 96),Z3121,Z5306⟩,⟨Z588,Z1856,Z3827,Z5749⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R u48 Z2261 48),Z4875,(R Z6070 u101 101)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R (R Z6490 u85 85) u125 125),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u118 (R u117 Z2763 117) 118),Z5157⟩,⟨⟨Z354,(R Z7422 u125 125),Z354,Z354⟩,(R u32 Z1628 32),(R u112 (R u96 Z3310 96) 112),Z5409⟩,⟨Z659,(R u99 Z2021 99),Z3878,Z5837⟩,⟨Z967,(R (R Z2342 u101 101) u125 125),Z4921,Z6142⟩⟩,⟨⟨⟨Z189,(R Z6798 u101 101),Z189,Z189⟩,(R u123 Z1404 123),Z2865,Z5203⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R (R Z7511 u85 85) u125 125),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,(R u96 Z1658 96),Z3451,Z5541⟩,⟨Z697,(R (R (R Z2105 u9 9) u33 33) u169 169),Z4758,Z5887⟩,⟨Z1025,(R u112 Z2390 112),Z5007,(R Z6218 u119 119)⟩⟩,⟨⟨⟨Z277,(R Z6970 u125 125),Z277,Z277⟩,Z1486,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5259⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R Z7611 u101 101) u125 125),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,(R u99 Z1809 99),Z3617,Z5583⟩,⟨Z749,Z2184,Z4808,Z6002⟩,⟨(R Z1117 u54 54),(R u112 Z2435 112),Z5066,Z6324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z6350,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,(R u118 Z1141 118),(R u48 Z2465 48),Z5072⟩,⟨⟨Z290,(R Z7081 u125 125),Z290,Z290⟩,(R u32 Z1522 32),(R (R Z3073 u58 58) u59 59),Z5266⟩,⟨⟨Z548,(R Z7622 u125 125),Z548,Z548⟩,(R (R u99 (R Z1817 u97 97) 99) u115 115),Z3658,Z5649⟩,⟨Z777,(R u123 (R u99 Z2229 99) 123),Z4828,Z6036⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6426,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1218 32),Z2647,Z5128⟩,⟨⟨Z332,(R (R Z7237 u85 85) u125 125),Z332,Z332⟩,(R u32 Z1580 32),(R (R Z3184 u54 54) u58 58),Z5335⟩,⟨Z612,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3859,Z5784⟩,⟨Z923,(R u112 Z2286 112),Z4900,(R Z6086 u119 119)⟩⟩,⟨⟨⟨Z176,(R Z6566 u125 125),Z176,Z176⟩,(R u89 Z1339 89),(R u118 Z2774 118),Z5183⟩,⟨⟨Z379,(R Z7462 u101 101),Z379,Z379⟩,(R u96 Z1644 96),Z3339,Z5422⟩,⟨(R Z667 u73 73),(R u48 Z2047 48),Z4734,Z5863⟩,⟨(R (R Z988 u81 81) u115 115),(R u48 Z2351 48),Z4932,Z6170⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6819 u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1430 32),(R u122 Z2985 122),Z5217⟩,⟨⟨Z504,(R (R Z7563 u119 119) u125 125),Z504,Z504⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z3460,Z5558⟩,⟨Z721,(R (R (R Z2135 u73 73) u97 97) u121 121),Z4769,Z5956⟩,⟨Z1040,(R u48 Z2407 48),Z5031,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6362,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1161,(R u112 Z2475 112),Z5091⟩,⟨⟨Z297,(R Z7106 u125 125),Z297,Z297⟩,(R u32 Z1534 32),(R u123 (R u122 Z3080 122) 123),Z5280⟩,⟨⟨(R Z561 u73 73),(R (R Z7651 u85 85) u125 125),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u99 Z1845 99),Z3758,Z5724⟩,⟨(R u48 (R u32 Z797 32) 48),(R u123 (R u99 Z2235 99) 123),Z4857,Z6044⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z6454 u85 85),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u96 Z1236 96),Z2674,Z5141⟩,⟨⟨Z347,(R Z7331 u125 125),Z347,Z347⟩,(R u96 Z1600 96),(R u48 (R u32 Z3274 32) 48),Z5339⟩,⟨Z618,(R u118 Z1967 118),Z3863,Z5795⟩,⟨(R (R Z933 u81 81) u114 114),Z2305,Z4905,Z6114⟩⟩,⟨⟨⟨Z181,(R Z6640 u119 119),Z181,Z181⟩,Z1360,(R u118 (R Z2786 u114 114) 118),Z5189⟩,⟨⟨Z404,(R Z7478 u125 125),Z404,Z404⟩,(R u96 Z1651 96),Z3395,Z5502⟩,⟨Z676,(R u112 Z2061 112),Z4742,Z5869⟩,⟨Z999,(R u48 Z2363 48),Z4945,Z6182⟩⟩,⟨⟨⟨Z261,Z6842,Z261,Z261⟩,(R u96 Z1444 96),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5234⟩,⟨⟨(R Z509 u73 73),(R Z7589 u101 101),(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R Z1759 u97 97) u114 114),Z3528,Z5564⟩,⟨Z737,(R Z2162 u58 58),Z4779,Z5964⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R u112 Z2428 112),Z5057,(R Z6290 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6378,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1167,(R u112 Z2482 112),Z5101⟩,⟨⟨Z308,(R Z7146 u101 101),Z308,Z308⟩,(R u96 Z1549 96),Z3115,Z5303⟩,⟨⟨Z569,(R (R (R Z7666 u85 85) u101 101) u125 125),Z569,Z569⟩,(R u99 Z1852 99),Z3762,Z5745⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2255 48),Z4863,(R Z6054 u85 85)⟩⟩,⟨⟨⟨Z161,(R Z6470 u85 85),Z161,Z161⟩,(R u89 Z1281 89),(R (R Z2678 u114 114) u115 115),Z5146⟩,⟨⟨Z351,(R Z7415 u101 101),Z351,Z351⟩,(R u96 Z1605 96),(R u112 (R u96 Z3300 96) 112),Z5381⟩,⟨Z634,Z1993,Z3875,Z5815⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z2315,Z4912,(R Z6124 u85 85)⟩⟩,⟨⟨⟨Z186,(R Z6785 u101 101),Z186,Z186⟩,(R u89 Z1400 89),Z2807,Z5194⟩,⟨⟨Z472,(R Z7500 u125 125),Z472,Z472⟩,(R u96 Z1655 96),Z3434,Z5534⟩,⟨Z693,Z2083,Z4752,Z5875⟩,⟨Z1018,(R u112 Z2385 112),Z4981,(R Z6202 u101 101)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z6905 u85 85),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,(R u96 Z1458 96),(R u123 Z3031 123),Z5247⟩,⟨⟨Z519,(R Z7605 u101 101),Z519,Z519⟩,(R u99 Z1796 99),Z3614,Z5580⟩,⟨Z742,(R u122 Z2176 122),Z4794,(R Z5982 u85 85)⟩,⟨Z1098,(R u112 Z2432 112),Z5063,Z6310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6402 u85 85),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1199 u119 119),(R u112 Z2487 112),Z5114⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z7217,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,(R u32 Z1575 32),(R u57 Z3124 57),Z5309⟩,⟨Z590,Z1860,Z3828,Z5760⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R u112 Z2269 112),Z4878,(R Z6072 u101 101)⟩⟩,⟨⟨⟨Z172,(R (R Z6492 u85 85) u125 125),Z172,Z172⟩,Z1307,(R u118 (R u117 Z2764 117) 118),Z5160⟩,⟨⟨Z357,(R Z7427 u85 85),Z357,Z357⟩,(R u32 Z1629 32),Z3331,Z5413⟩,⟨Z660,(R (R Z2027 u101 101) u119 119),Z3879,Z5849⟩,⟨Z968,(R Z2344 u125 125),Z4923,Z6148⟩⟩,⟨⟨⟨Z190,Z6808,Z190,Z190⟩,(R u123 Z1406 123),(R Z2866 u54 54),Z5204⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z7523 u101 101),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,Z1712,Z3452,Z5543⟩,⟨Z702,Z2110,Z4760,Z5895⟩,⟨Z1036,(R u48 Z2402 48),Z5014,(R Z6230 u125 125)⟩⟩,⟨⟨⟨Z284,(R Z6975 u85 85),Z284,Z284⟩,(R u89 Z1498 89),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5261⟩,⟨⟨Z543,Z7612,Z543,Z543⟩,(R (R u99 (R Z1812 u97 97) 99) u115 115),Z3618,Z5586⟩,⟨Z771,Z2189,Z4812,Z6006⟩,⟨(R Z1119 u54 54),(R u48 Z2456 48),Z5068,Z6328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14748 ok14748)
