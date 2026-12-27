import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s35932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408145) (lf 90117) (lf 90117)) (node (lf 89464347826477860678565896) (lf 9372080975723843518480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113812943986823) (lf 88521021857818) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 7305649320498383061004) (lf 2105567) (lf 2105567))) (node (node (lf 122891) (lf 3195205) (lf 122891) (lf 122891)) (node (lf 3288719401) (lf 7896026204447548293148) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989720716) (lf 1157540562485264398) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16980517093) (lf 9002758783581515202574) (lf 16980517093) (lf 16980517093))) (node (node (lf 12147990681) (lf 3162487) (lf 12147990681) (lf 12147990681)) (node (lf 3825639465) (lf 8043708244528061857822) (lf 3825639465) (lf 3825639465)) (node (lf 14832804037) (lf 1157533969039278148) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618382004) (lf 1126035154961088534) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696870935) (lf 927837185984806947) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 9372080996614564446262) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439131) (lf 8559982879317617229832) (lf 121510733439131) (lf 121510733439131)) (node (lf 138005018534075) (lf 7305793449980110340134) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 7895963151853741735960) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 1157516372826439688) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 9002893890470824935436) (lf 1990887) (lf 1990887))) (node (node (lf 774704907479523460) (lf 3195211) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653521) (lf 8043699236229295472668) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 141302814277654) (lf 7583965263) (lf 7583965263)) (node (lf 16175128751) (lf 9076743918260092289038) (lf 16175128751) (lf 16175128751))) (node (node (lf 47830836387863) (lf 3309947) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 1157552661676752978) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672231) (lf 7305793443383040573466) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 270365) (lf 1144026463994478627) (lf 270365) (lf 270365)) (node (lf 499745) (lf 9150666026733141884986) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 9224119709167897591816) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9076843010646034153510) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 8043744270026546003992) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 747686058225090572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 9224479999337111142412) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3424597) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363716799950966136868) (lf 6862945487022662680606) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 1098966830100152346) (lf 16174948497) (lf 16174948497)) (node (lf 1974505) (lf 1125984577425457174) (lf 1974505) (lf 1974505))) (node (node (lf 32437673631771) (lf 119859854393379) (lf 32437673631771) (lf 32437673631771)) (node (lf 2056379) (lf 9372080988917983051816) (lf 2056379) (lf 2056379)) (node (lf 8120901719) (lf 6051162634893771505672) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393817) (lf 9224416956638909235226) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 95119098552453) (lf 7895891089861657165840) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 8043708269816829296716) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 9224479997138087886856) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 9224416979728653418564) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110511187370117) (lf 3391797) (lf 110511187370117) (lf 110511187370117)) (node (lf 1360121175547961358) (lf 9297870667660967264284) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1486237360290627594) (lf 1157562552583929868) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1621361843598065704) (lf 8559982882616152113166) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44531361882121) (lf 3211625) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 7379535385880762466334) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045651) (lf 1098968479837356068) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867061) (lf 1044942872669356054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102265185861787) (lf 981870486713819164) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091067) (lf 9371765743541136310324) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 9002650693891923230728) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979499) (lf 9224254832549881741348) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 127005875364007) (lf 7379508356586416799760) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459212463857246212) (lf 9372062998708729348180) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587343) (lf 945832893064855564) (lf 17114587343) (lf 17114587343)) (node (lf 3449251) (lf 9224416987425234813010) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 7526974227183351070744) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 137449759055994) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 9076536751577721241612) (lf 1810593) (lf 1810593))) (node (node (lf 24740152582149) (lf 3342661) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288702993) (lf 7527109337371195686940) (lf 3288702993) (lf 3288702993)) (node (lf 6375989319) (lf 1157559254183215118) (lf 6375989319) (lf 6375989319)) (node (lf 16174915757) (lf 7748515294555805351950) (lf 16174915757) (lf 16174915757))) (node (node (lf 14295670937) (lf 3309943) (lf 14295670937) (lf 14295670937)) (node (lf 8120639529) (lf 9150566932148176764958) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587207) (lf 1107993268392067105) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 7748371185964799000602) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431771) (lf 981884780365135907) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9298059835337991585850) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051474) (lf 6125057697579801018376) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1135045111048782010) (lf 9076680881059448520742) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 9371765728147973521432) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614661) (lf 1044923633363648520) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 8560181039900245147660) (lf 1908965) (lf 1908965))) (node (node (lf 918828892453707908) (lf 3342667) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550856885) (lf 9371873816738053865500) (lf 12550856885) (lf 12550856885)) (node (lf 5436448785) (lf 141303753916438) (lf 5436448785) (lf 5436448785)) (node (lf 17114652879) (lf 9224416950041839468558) (lf 17114652879) (lf 17114652879))) (node (node (lf 1252047979033067543) (lf 3441021) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11585104751533025091610) (lf 9371846801737359360040) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415303) (lf 1126015366369067090) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 9076680874462378754074) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319069) (lf 1135024762163740707) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9372062984415078187066) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 9076680864566774104072) (lf 8389369885) (lf 8389369885)) (node (lf 17114816759) (lf 9224480013630762303526) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 40134926016521) (lf 3424553) (lf 40134926016521) (lf 40134926016521)) (node (lf 1548461) (lf 6198817663272125448220) (lf 1548461) (lf 1548461)) (node (lf 8560262142083443769480) (lf 891789700690919436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892519) (lf 882783596853772302) (lf 1892519) (lf 1892519))) (node (node (lf 113811198697607) (lf 3440993) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622757) (lf 6862963501421172195358) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 747687700647411745) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577896691) (lf 945846087204503574) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673615371) (lf 783705503086960656) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124077) (lf 9150503889449974857772) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 7748263089678137262088) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 7231871364596804927524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1026915284316102788) (lf 8043483056850111528976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 9150548943038434689100) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 6124958620587021942796) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 8560235114981610897478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261177481) (lf 3473719) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450159) (lf 8043537106642709839900) (lf 1450159) (lf 1450159)) (node (lf 1679437) (lf 738668406630522894) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 6125057700878335901710) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11437512784544570728486) (lf 7896044219945569435678) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12544200349672429731908) (lf 1157532867514368038) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1675405039931916340) (lf 945864778902454294) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 119859250970779) (lf 878304192522305566) (lf 119859250970779) (lf 119859250970779)) (node (lf 12684992669) (lf 9150666023434607001652) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278171) (lf 747672307484508168) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243630651) (lf 9076689887159191650340) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1035927981128999046) (lf 7379535378184181071888) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172896167502018) (lf 9372062999808240975958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778329) (lf 1125976880844029964) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 9076897090125446414440) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1089541) (lf 3326231) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 6198817661073102192664) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 7748380185467472363532) (lf 2105553) (lf 2105553))) (node (node (lf 42334217805837) (lf 3260743) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 8855274910680699322396) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 141297579147286) (lf 14027448519) (lf 14027448519)) (node (lf 16980222125) (lf 9224254820455253835790) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295670917) (lf 3449251) (lf 14295670917) (lf 14295670917)) (node (lf 12416639129) (lf 9372062969021915398174) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254295) (lf 1157562556342026308) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 9224110711864247484442) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550765582) (lf 981886979388424227) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 8043708259921224646714) (lf 12819226783) (lf 12819226783)) (node (lf 1126020867820241050) (lf 8560027915313891016712) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14020102025499227619420) (lf 9002902911963730853926) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 13221798021) (lf 13221798021)) (node (lf 1523884) (lf 7896107267041817853976) (lf 1523884) (lf 1523884)) (node (lf 128107132035271) (lf 1107974028146950152) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007269) (lf 8560235083095773691916) (lf 2007269) (lf 2007269))) (node (node (lf 43431850270731) (lf 3490127) (lf 43431850270731) (lf 43431850270731)) (node (lf 12483739828) (lf 8855419025868775440412) (lf 12483739828) (lf 12483739828)) (node (lf 14027448525) (lf 1157516374034399258) (lf 14027448525) (lf 14027448525)) (node (lf 139654084739246) (lf 738675003700232214) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 10330573015638421454856) (lf 3359103) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685107355) (lf 9371909852132142661672) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068487) (lf 1126027458379579425) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363734) (lf 9002902905366661087258) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 319523) (lf 1135026961187029027) (lf 319523) (lf 319523)) (node (lf 1564833) (lf 9150566955237920948296) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 9224263824355973709832) (lf 14832853149) (lf 14832853149)) (node (lf 17114783935) (lf 9076689904751377694788) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 84122371432583) (lf 3391789) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686285) (lf 7379409283991684235292) (lf 11879686285) (lf 11879686285)) (node (lf 5302231051) (lf 1157540562351046668) (lf 5302231051) (lf 5302231051)) (node (lf 1908841) (lf 1098956382188781582) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 3539297) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482917) (lf 7379481342685233922078) (lf 1482917) (lf 1482917)) (node (lf 133605092925651) (lf 882795691481792545) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846348531) (lf 891803990382395414) (lf 16846348531) (lf 16846348531))) (node (node (lf 10404224882845128286218) (lf 963849490866135056) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094074909) (lf 9372080991117006307372) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 9224002615577585745928) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238745) (lf 9002758795676143108132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 30239724216359) (lf 7526983229984559317008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9298140911126400680014) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 8559928838321111941132) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 9003056051943247773766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454313395251101828) (lf 3375425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433767) (lf 9297933718055750565916) (lf 1433767) (lf 1433767)) (node (lf 12249052440094493409292) (lf 747675606019481614) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835670185) (lf 8560027918612425900046) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559503) (lf 3457393) (lf 114910844559503) (lf 114910844559503)) (node (lf 16577454263) (lf 9297996769550045495326) (lf 16577454263) (lf 16577454263)) (node (lf 14564368595) (lf 1044926383820439590) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 1126008766681628694) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020239958042) (lf 981891931754414110) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 8043618185729653817398) (lf 4228341807) (lf 4228341807)) (node (lf 8255168603) (lf 1044909887320145928) (lf 8255168603) (lf 8255168603)) (node (lf 13946306040904549089338) (lf 9076743930354720194596) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 22542605918217) (lf 7822338300747308433424) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 9298276025712291807322) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 729169) (lf 7305604284502109274124) (lf 729169) (lf 729169)) (lf 3178765)))) (node (node (node (node (lf 2483134469) (lf 3473689) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 8043492068447412797464) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 141296371154952) (lf 57730333745223) (lf 57730333745223)) (node (lf 23757406242) (lf 9224119711366920847372) (lf 23757406242) (lf 23757406242))) (node (node (lf 95118293082253) (lf 3424585) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 8043681221830785957916) (lf 16174686383) (lf 16174686383)) (node (lf 14966972559) (lf 108862456250390) (lf 14966972559) (lf 14966972559)) (node (lf 138554572898476) (lf 9076689875064563744782) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 116560313385092) (lf 3187075) (lf 116560313385092) (lf 116560313385092)) (node (lf 16711622837) (lf 9371765736944066543656) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 1157559257941311558) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537855774774) (lf 8560036932408750424090) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191210140627843104910) (lf 1144024269602144328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 8855419042361449857082) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 7305658325498614562824) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025498824769596) (lf 9002956955159259398182) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876781576204) (lf 7822338305145354944536) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 128107132035269) (lf 88520081457164) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 9076842996352382992396) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3277139) (lf 43433863667727) (lf 43433863667727)) (node (lf 16241868982) (lf 9372026939125384740892) (lf 16241868982) (lf 16241868982)) (node (lf 16174948557) (lf 945844442769276954) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 945840589646282774) (lf 1974385) (lf 1974385))) (node (node (lf 12416393353) (lf 3539327) (lf 12416393353) (lf 12416393353)) (node (lf 16845889723) (lf 9298239969427482083368) (lf 16845889723) (lf 16845889723)) (node (lf 1108004270019068102) (lf 1157562559697469558) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9372063017957162926262) (lf 9076743924857162055706) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10773096719422698307588) (lf 1144052852273938467) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 9003056017858387312648) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 9076743947946906239044) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187370119) (lf 3408175) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 7181393999) (lf 1157559254048997388) (lf 7181393999) (lf 7181393999)) (node (lf 66527500509225) (lf 6125012664882062114830) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854093) (lf 3260771) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443187381) (lf 6863008537417445982238) (lf 16443187381) (lf 16443187381)) (node (lf 1089988771796639938) (lf 891802896977936420) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2056435) (lf 1107976775717404694) (lf 2056435) (lf 2056435))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 9371846805035894243374) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 7231763262812585050120) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 7748515306650433257508) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1324087980348203042) (lf 7895963147455695224848) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1459212463857270853) (lf 9372081009808703979598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 738667307118805004) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 9224471024023693590598) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 12819226791) (lf 6862999529118679597084) (lf 12819226791) (lf 12819226791)) (node (lf 14832738501) (lf 882794047180668942) (lf 14832738501) (lf 14832738501)) (node (lf 9150634525732254580904) (lf 7231871352502177021966) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674638256168252850316) (lf 3178869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9371846796239801221150) (lf 3825655861) (lf 3825655861)) (node (lf 14295916741) (lf 1157562554328760358) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 1099005860212703254) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345229) (lf 981891932425502760) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 9371909859828724056118) (lf 4228309023) (lf 4228309023)) (node (lf 6107586587) (lf 6125012661583527231496) (lf 6107586587) (lf 6107586587)) (node (lf 139105067229371) (lf 9224416962136467374116) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 57727112224777) (lf 9371900831738748370960) (lf 57727112224777) (lf 57727112224777)) (node (lf 179226167279687) (lf 9372081028500401651824) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 9076491715581447454732) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3440913) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 5829873772398985314328) (lf 97318121824421) (lf 97318121824421)) (node (lf 127008023060679) (lf 141302814277665) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 7748371178268217606156) (lf 1826977) (lf 1826977))) (node (node (lf 221195) (lf 3227973) (lf 221195) (lf 221195)) (node (lf 3288719377) (lf 8043600157037493141532) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 1044923633766301710) (lf 1695823) (lf 1695823)) (node (lf 16175112365) (lf 9076545759876487626766) (lf 16175112365) (lf 16175112365))) (node (node (lf 14295474329) (lf 3211639) (lf 14295474329) (lf 14295474329)) (node (lf 3825639449) (lf 8043735266125826129950) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 945863684692525124) (lf 16443416773) (lf 16443416773)) (node (lf 9150688575524852891828) (lf 6125057707475405668378) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52228882915351) (lf 981880382318559267) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 8043681238323460374586) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9002704737087451774984) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663513306) (lf 7748515307749944885286) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 11074084997) (lf 3277083) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 7527046284777389129752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 1157532865501102088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 9076680866765797359628) (lf 1892547) (lf 1892547))) (node (node (lf 918820095555379332) (lf 3244363) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686377) (lf 9150503880653881835548) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 134151224066070) (lf 5436465169) (lf 5436465169)) (node (lf 17114734799) (lf 9224317870850037137422) (lf 17114734799) (lf 17114734799))) (node (node (lf 47832447000599) (lf 3375485) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 9297996775047603634216) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426780905495) (lf 1157559258746617938) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 7748515301152875118618) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270361) (lf 981897974504865827) (lf 270361) (lf 270361)) (node (lf 466993) (lf 9298239979323086733370) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 9224416963235979001894) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13745036271621) (lf 3260711) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611185293) (lf 9372026936926361485336) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 882794047046451212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 693632409685639182) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 3318163) (lf 96216999387271) (lf 96216999387271)) (node (lf 1387172460931514421) (lf 7379454321087469649950) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 1107974029354909722) (lf 1728595) (lf 1728595)) (node (lf 1974481) (lf 747687700647411734) (lf 1974481) (lf 1974481))) (node (node (lf 50029859676187) (lf 702640709056036880) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 8043618180232095678508) (lf 16845856923) (lf 16845856923)) (node (lf 5973401625) (lf 6124949611188743929864) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393785) (lf 9076897047244492931098) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229502117) (lf 5829873768000938803216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 8043735291414593568844) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 639588114377064460) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 9076897070334237114436) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261111941) (lf 3424565) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360121175480778766) (lf 9371657643955939688476) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1486246156383649802) (lf 88520215674894) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 128108608430249) (lf 9002704740385986658318) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398537) (lf 3260777) (lf 44533509398537) (lf 44533509398537)) (node (lf 65425170161703) (lf 7527109338470707314718) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 1157559255659610148) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 1098986069003108374) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119857371906203) (lf 981891931620196380) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058221) (lf 8043618184630142189620) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 9076437670186895654920) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 7748524313849688014884) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 819750800968704134) (lf 7379517363785671557136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747322053) (lf 9372081013107238862932) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 1044912086343401484) (lf 14966972575) (lf 14966972575)) (node (lf 3482023) (lf 9076897078030818508882) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 7600761203478323494936) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 630578716837249032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777873) (lf 9224110704167666089996) (lf 1777873) (lf 1777873))) (node (node (lf 24740957921293) (lf 3162439) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 7600896313666168111132) (lf 7583703085) (lf 7583703085)) (node (lf 5302181903) (lf 1157560353694859278) (lf 5302181903) (lf 5302181903)) (node (lf 16980418765) (lf 8560172033800502018062) (lf 16980418765) (lf 16980418765))) (node (node (lf 12147990661) (lf 3342711) (lf 12147990661) (lf 12147990661)) (node (lf 8120639513) (lf 9298140884738121613342) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 1107993269130674244) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 8560027925209495666714) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 1144014369366392867) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 9371846811632964010042) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867162) (lf 7231862342004387381256) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1144052310303523002) (lf 9224254833649393369126) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 13221601413) (lf 13221601413)) (node (lf 12483674284) (lf 7379535382582227583000) (lf 12483674284) (lf 12483674284)) (node (lf 119310502125765) (lf 1157552656710696968) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 9002902897670079692812) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3391821) (lf 1171471) (lf 1171471)) (node (lf 16308953269) (lf 8043735265026314502172) (lf 16308953269) (lf 16308953269)) (node (lf 7583965257) (lf 137449758998550) (lf 7583965257) (lf 7583965257)) (node (lf 17114652847) (lf 9076897040647423164430) (lf 17114652847) (lf 17114652847))) (node (node (lf 1252047979033116695) (lf 3473789) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548475) (lf 9150512894450206359592) (lf 1548475) (lf 1548475)) (node (lf 122609976631495) (lf 1157562557281550418) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421687) (lf 9224254827052323602458) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1319065) (lf 1144031961552699427) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9371864833728054919240) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 9224254817156718952456) (lf 14832853205) (lf 14832853205)) (node (lf 17114816735) (lf 7748524331441874059332) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417357) (lf 6346391615862070296604) (lf 1417357) (lf 1417357)) (node (lf 8560262142083443753096) (lf 945832893064945676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 891790796242731022) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908614) (lf 3473761) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1515701) (lf 7527046288075924013086) (lf 1515701) (lf 1515701)) (node (lf 185823505580115) (lf 747687708901818404) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846332147) (lf 1107975676205760534) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859659787) (lf 900799095143424016) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124061) (lf 8043708252224643252268) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 8559919828922833928200) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 7305658340891777351716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682362613892) (lf 6346391609265000529936) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1614019) (lf 9372026965513663807564) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 7231763265011608305676) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 9002956972751445442630) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 6862963500321660567580) (lf 11879702695) (lf 11879702695)) (node (lf 5436448837) (lf 738678859104550926) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803273) (lf 7231862345302922264590) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849055752) (lf 3375473) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 8043618172535514284062) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230546) (lf 1157533967026012198) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675407238955171892) (lf 1044943972181000214) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1286173) (lf 927828389891694622) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9372026952319524274228) (lf 16980091053) (lf 16980091053)) (node (lf 8255152219) (lf 882780298318888968) (lf 8255152219) (lf 8255152219)) (node (lf 69827243499579) (lf 9224263839749136498724) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1035927981531652230) (lf 7600896307069098344464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 9372081014206750490710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778321) (lf 6051225687487578062860) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 9224471042715391262824) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 872488965) (lf 3375385) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 6862900447727854010392) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 725157614459142152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 8560036924712169029644) (lf 1712289) (lf 1712289))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 90170758299670) (lf 14027448463) (lf 14027448463)) (node (lf 138554573095116) (lf 7748524301755060109326) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 98966516727940) (lf 3473785) (lf 98966516727940) (lf 98966516727940)) (node (lf 16711622839) (lf 9372080983420424912926) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470535) (lf 945864784204152902) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537923154006) (lf 7231871359099246788634) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 122606218076303) (lf 981891933633462330) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 8855364999165921312826) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868826) (lf 9076536749378697986056) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020102025499227619388) (lf 9076689888258703278118) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 1523886) (lf 8043681219631762702360) (lf 1523886) (lf 1523886)) (node (lf 114912455614601) (lf 1157560353292206088) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876165) (lf 9002956940865608237068) (lf 1876165) (lf 1876165))) (node (node (lf 25840603766799) (lf 3162451) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053390700724) (lf 9150566931048665137180) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448521) (lf 882794047985975322) (lf 14027448521) (lf 14027448521)) (node (lf 131956832059566) (lf 747682203089190934) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 10330573028833030774806) (lf 3383707) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845873339) (lf 9150566937645734903848) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571270) (lf 1157562558757945448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968363702) (lf 9076689881661633511450) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351717) (lf 1144034160575987747) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 9298140907827865796680) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 8560235080896750436360) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 9224263857341322543172) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92918464454791) (lf 3506477) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460010125) (lf 7526983236581629083676) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181393997) (lf 1044923633632083980) (lf 7181393997) (lf 7181393997)) (node (lf 66528037642313) (lf 1107963581577740302) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354310790) (lf 3162467) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16443154597) (lf 8043564129339985739806) (lf 16443154597) (lf 16443154597)) (node (lf 133605361361107) (lf 882795697723179044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 945847186716147734) (lf 16577880275) (lf 16577880275))) (node (node (lf 10404368998033204142090) (lf 981863889644052496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 5682236760618164142088) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 9076545771971115532324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10846928735012546469922) (lf 7895918111459421437968) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 46734412161093) (lf 9371927887421373104206) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 9002650696090946486284) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 9076843028238220197958) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7379454317793297612932) (lf 3408193) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 6862972507520915324956) (lf 12819226767) (lf 12819226767)) (node (lf 14027432133) (lf 747686058359308302) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579048063176) (lf 9002749776382260445198) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577388711) (lf 9371783745845017919518) (lf 16577388711) (lf 16577388711)) (node (lf 121510330785989) (lf 1157552658723962918) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 1044950569250865174) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958028) (lf 1116979577059827742) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 9371846809433940754486) (lf 4228341791) (lf 4228341791)) (node (lf 6376087579) (lf 1107960283042856968) (lf 6376087579) (lf 6376087579)) (node (lf 140204713140467) (lf 9224317882944665042980) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112241189) (lf 9150503874056812068880) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9372063002007264231514) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 7748326142271943819276) (lf 1056857) (lf 1056857)) (lf 3244301)))) (node (node (node (node (lf 4630618117) (lf 3490073) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 6715371531134182948888) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 738678858701897736) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 7305793435686459179020) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3457353) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 9371846795140289593372) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 115459526115350) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138553767592108) (lf 9224263827654508593166) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 116560313417860) (lf 3219847) (lf 116560313417860) (lf 116560313417860)) (node (lf 12416524441) (lf 7379535391378320605224) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 1107994370789785670) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 9002758790178584969242) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 999903581619609742) (lf 954875284275494988) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516145) (lf 9150566947541339553850) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 7748380183268449107976) (lf 8389369947) (lf 8389369947)) (node (lf 16980599029) (lf 9076743931454231822374) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 8043699234030272217112) (lf 11879686309) (lf 11879686309)) (node (lf 114912455598217) (lf 725164211797442572) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 9224416948942327840780) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593097067841052682) (lf 3293523) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1482805) (lf 9372062967922403770396) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157540563290570778) (lf 14027432081) (lf 14027432081)) (node (lf 1657395039200477232) (lf 1044919782924828694) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 972878685320454280) (lf 107212047671312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325083) (lf 9372026945722454507560) (lf 12819325083) (lf 12819325083)) (node (lf 1108007568621101254) (lf 5239505895649074839560) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9372058511608756486326) (lf 9224317877447106904090) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10773132748219717271556) (lf 1144052856904466556) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 2105533) (lf 9298276015816687157320) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 9076842994153359736840) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 9224317900536851087428) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261111943) (lf 3440943) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142112670088899641358) (lf 8043492070646436053020) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6107553803) (lf 1107974028415385612) (lf 6107553803) (lf 6107553803)) (node (lf 1621361844068098120) (lf 7231817309306648477710) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 44531361898509) (lf 3309923) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058213) (lf 7379517371482252951582) (lf 12685058213) (lf 12685058213)) (node (lf 1089990970819895490) (lf 945846092506480676) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1990867) (lf 1125991174495322134) (lf 1990867) (lf 1990867))) (node (node (lf 120407194837147) (lf 774704900767768604) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 8043708253324154880046) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 7305550239107557474312) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 8560172045895129923620) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059377319) (lf 7379472327789397770256) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953868503918762827780) (lf 9371909876321398472788) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038159) (lf 747674506507763724) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 9224480031222948347974) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812045835) (lf 3522881) (lf 1812045835) (lf 1812045835)) (node (lf 11745419407) (lf 8043591149838238384156) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 1157532865903755278) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 7305658328797149446158) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7674638256168252850312) (lf 3277173) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 7822338308443889827870) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 891820483057057825) (lf 16443416787) (lf 16443416787)) (node (lf 139104664330421) (lf 1108013059601661974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615939724) (lf 918828887084204067) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341879) (lf 9371927874227233570870) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 7231817306008113594376) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067032763) (lf 9076897052742051069988) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 89462576903014139050622984) (lf 9371909838938003128336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179226167328839) (lf 9372081032898448162936) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 9224065668171392303116) (lf 1827037) (lf 1827037)) (lf 3244303))))) (node (node (node (node (node (lf 286731) (lf 3457297) (lf 286731) (lf 286731)) (node (lf 101716168335525) (lf 6862891440528599253016) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 141303619682337) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 8560027917512914272268) (lf 1810649) (lf 1810649))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9371765730346996776988) (lf 7583703087) (lf 7583703087)) (node (lf 5436465223) (lf 1157552657113350158) (lf 5436465223) (lf 5436465223)) (node (lf 16980517069) (lf 9224119712466432475150) (lf 16980517069) (lf 16980517069))) (node (node (lf 12147957893) (lf 3252619) (lf 12147957893) (lf 12147957893)) (node (lf 8120639541) (lf 8043744273325080887326) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 1157552660737228868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 7231862351899992031258) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 34636696870927) (lf 981883680853491747) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 8855337977568157040698) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 9076491713382424199176) (lf 122610245066907) (lf 122610245066907)) (node (lf 1144052860663513274) (lf 8560172046994641551398) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 13221568645) (lf 3293467) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 7379481339386699038744) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 1157533965012746248) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 9224254819355742208012) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401540) (lf 3260747) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 7896134290838605381660) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 141303619682326) (lf 5436448841) (lf 5436448841)) (node (lf 17114734767) (lf 9003056021156922195982) (lf 17114734767) (lf 17114734767))) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 9371783751342576058408) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748167) (lf 1108000967859552338) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 8560172040397571784730) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270353) (lf 981902372551442467) (lf 270353) (lf 270353)) (node (lf 1056825) (lf 9372026955618059157562) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 7748515291257270468616) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002893577273406) (lf 9076897053841562697766) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417381) (lf 9372062965723380514840) (lf 1417381) (lf 1417381)) (node (lf 8560226109437932765320) (lf 891789696731193356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023655) (lf 738668406630432782) (lf 2023655) (lf 2023655))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 1387172460663054372) (lf 7895963155152276619294) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 50033618231379) (lf 1125988427864424474) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974449) (lf 882795691481792534) (lf 1974449) (lf 1974449))) (node (node (lf 50029725442059) (lf 711647908310794256) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845856923) (lf 7896107278036934131756) (lf 16845856923) (lf 16845856923)) (node (lf 5973385289) (lf 7231754255613330292744) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 9224470999834437779482) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 810742502202318980) (lf 6862891436130552741904) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105521) (lf 9150539935839179931724) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 5682236762817187397644) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 9224471022924181962820) (lf 2105585) (lf 2105585)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702695) (lf 6862945485923151052828) (lf 11879702695) (lf 11879702695)) (node (lf 1486246157188956170) (lf 141296773808142) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 132506789388489) (lf 9076491716680959082510) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82209907356971112272592904) (lf 3309929) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 7600896314765679738910) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 1157560355171254308) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 1107993268392067094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952629915) (lf 783713199668355102) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 9371846808334429126708) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 9224011622776840503304) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 8560181053094384680996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1035927981531660455) (lf 7896026197850478526480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 112713432342661) (lf 9150566962934502342742) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 1098955282677153804) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 9224471030620763357266) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 7895909108658213191704) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 725156514947497992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105561) (lf 7231871351402665394188) (lf 2105561) (lf 2105561))) (node (node (lf 42333143965709) (lf 3211591) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 6375989263) (lf 1125988427059118094) (lf 6375989263) (lf 6375989263)) (node (lf 16980418733) (lf 9002893891570336563214) (lf 16980418733) (lf 16980418733))) (node (node (lf 14295474309) (lf 3408249) (lf 14295474309) (lf 14295474309)) (node (lf 12416639157) (lf 9371927861033094037534) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 1157560357318737988) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511223) (lf 9002749782979330211866) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550798358) (lf 1144021519950659638) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 7822338323837052616762) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 7748524314949199642662) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3473693) (lf 1351813) (lf 1351813)) (node (lf 12483674284) (lf 7600896311467144855576) (lf 12483674284) (lf 12483674284)) (node (lf 128106595147973) (lf 1098966828892192776) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 9076689873965052117004) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 3457357) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308986037) (lf 9371900838335818137628) (lf 16308986037) (lf 16308986037)) (node (lf 5436416017) (lf 738678859909857306) (lf 5436416017) (lf 5436416017)) (node (lf 17114456239) (lf 9224470993237368012814) (lf 17114456239) (lf 17114456239))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 8043744278822639026216) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068499) (lf 1157559260223012968) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310192311) (lf 7748524308352129875994) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319057) (lf 1080983764853276707) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9371900862525073948744) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 7748524298456525225992) (lf 14832853197) (lf 14832853197)) (node (lf 17114816703) (lf 8560181070686570725444) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 9740205152083120300036) (lf 3506473) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 6420178592157042720796) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553869) (lf 945844441829752844) (lf 6107553869) (lf 6107553869)) (node (lf 16577781927) (lf 945833992576483342) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764486) (lf 3490145) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685058213) (lf 8043555122140730982430) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 747687706754334756) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662547) (lf 1125990074983677974) (lf 16443662547) (lf 16443662547))) (node (node (lf 50031738740763) (lf 918813493921341456) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 9372026947921477763116) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 9002641686692668473352) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 7748380198661611896868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1026919682631049348) (lf 6862900443329807499280) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630403) (lf 9372062994310682837068) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 7305550241306580729868) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 9076743949046417866822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 6198790635083801870468) (lf 3506491) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 7600833263271384809500) (lf 12819226791) (lf 12819226791)) (node (lf 6241755205) (lf 738668412871671822) (lf 6241755205) (lf 6241755205)) (node (lf 136905372803241) (lf 7305649321597894688782) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 79724190736521) (lf 3408241) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577405111) (lf 8855274911780210950174) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230532) (lf 945847192018108454) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641320629) (lf 1098987168514752534) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537051025421) (lf 963857187447529502) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 9372062981116543303732) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978075) (lf 891787497707847688) (lf 67626206978075) (lf 67626206978075)) (node (lf 13946306041455445885018) (lf 8560235096289913225252) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1384489) (lf 8043618164838932889616) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9298239996915272777818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 6125012663782550487052) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 9224480049914646020200) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 7379409281792660979736) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 1157503178686709768) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 9002758782482003574796) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81000834017453136196747268) (lf 3342663) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702697) (lf 9297996768450533867548) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 91270269943830) (lf 14966972615) (lf 14966972615)) (node (lf 138554573095084) (lf 8560181040999756775438) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 116558702772356) (lf 3506553) (lf 116558702772356) (lf 116558702772356)) (node (lf 12416622761) (lf 7600878305864728363048) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470487) (lf 1157540566243360838) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684415537923153974) (lf 7305658335394219212826) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 855771900802187406) (lf 981894675969933347) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325151) (lf 9150512904345811009594) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 9224110701968642834440) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 9224263840848648126502) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 9150485864056349065240) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 725157614727577612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876133) (lf 9076743917160580661260) (lf 1876133) (lf 1876133))) (node (node (lf 43432789811215) (lf 3195219) (lf 43432789811215) (lf 43432789811215)) (node (lf 16241836212) (lf 9298140883638609985564) (lf 16241836212) (lf 16241836212)) (node (lf 14027448465) (lf 891801247240732698) (lf 14027448465) (lf 14027448465)) (node (lf 139654084542638) (lf 882790193923571734) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 84628054252200188107210760) (lf 3473791) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 9298140890235679752232) (lf 1564859) (lf 1564859)) (node (lf 999917878962176198) (lf 1157560360539963508) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9372063017957968232630) (lf 9224263834251578359834) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29140078370853) (lf 1144046259834699888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 9371927884122838220872) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 9076743914961557405704) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 8560235113882099269700) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110510650499207) (lf 3522861) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611185293) (lf 7600770212876601507868) (lf 11611185293) (lf 11611185293)) (node (lf 6107537419) (lf 1157552656979132428) (lf 6107537419) (lf 6107537419)) (node (lf 66528037642281) (lf 1125977980355657742) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (node (lf 2007221) (lf 6862999530218191224862) (lf 2007221) (lf 2007221)) (node (lf 133605361377491) (lf 882795695575695396) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023667) (lf 1044926379994693654) (lf 2023667) (lf 2023667))) (node (node (lf 10404369013426366930954) (lf 981891930814890000) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 7600896323561772761134) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 6051171642093026263048) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 9224119724561060380708) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1324083581899038754) (lf 8043492064049366286352) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 42336097181701) (lf 9372026966613175435342) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070927) (lf 9076437672385918910476) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 9224416980828165046342) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379454317793767399558) (lf 3440961) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1564847) (lf 7379481341585722294300) (lf 1564847) (lf 1564847)) (node (lf 114912724033677) (lf 747675612126429198) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 9076536752677232869390) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974287311014) (lf 8043681222930297585694) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804051) (lf 1157559255793827878) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028021) (lf 1108000964973576214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537361549) (lf 1144001175226703902) (lf 10537361549) (lf 10537361549)) (node (lf 8523341883) (lf 9371900852629469298742) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 1125974681820774408) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140443) (lf 9003056033251550101540) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 57727649128487) (lf 8043708236831480463376) (lf 57727649128487) (lf 57727649128487)) (node (lf 1468220762757857351) (lf 9298276037806919712880) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056849) (lf 8559982881516640485388) (lf 1056849) (lf 1056849)) (lf 3293453)))) (node (node (node (node (lf 4630814725) (lf 3522841) (lf 4630814725) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 7379454317788934766616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 1157515273314795528) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 7748515293456293724172) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3490121) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 7600977378459460927516) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 141301337702422) (lf 1712209) (lf 1712209)) (node (lf 17114734823) (lf 8560235084195285319694) (lf 17114734823) (lf 17114734823))) (node (node (lf 954862087519273092) (lf 3244411) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622825) (lf 8043618178033072422952) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907527) (lf 1126008769299300422) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775538391) (lf 9076545766473557393434) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1318945) (lf 981896874993221667) (lf 1318945) (lf 1318945)) (node (lf 499769) (lf 9298140900131284402234) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 8560036922513145774088) (lf 6241869853) (lf 6241869853)) (node (lf 16980549853) (lf 9224317884044176670758) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 13356032135) (lf 13356032135)) (node (lf 11879686285) (lf 9371873814539030609944) (lf 11879686285) (lf 11879686285)) (node (lf 128107668906181) (lf 738678858970333196) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908967) (lf 9076897039547911536652) (lf 1908967) (lf 1908967))) (node (node (lf 9961593105863934074890) (lf 3342675) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 64325524299813) (lf 9372080982320913285148) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 1044923634571608090) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161131920359472) (lf 1098962979258581014) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1269787) (lf 107212852977692) (lf 1269787) (lf 1269787)) (node (lf 16845889723) (lf 9298275998224501112872) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568553951430) (lf 630578716099051528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 9003056027753991962650) (lf 2039929) (lf 2039929))) (node (node (lf 10773132750418740527108) (lf 7379382255796850196496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1515697) (lf 9372062992111659581512) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 9224416946743304585224) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 9003056050843736145988) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92918464454789) (lf 3457327) (lf 92918464454789) (lf 92918464454789)) (node (lf 1360121175547961382) (lf 8855148809891132719132) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 7181295627) (lf 1157560353560641548) (lf 7181295627) (lf 7181295627)) (node (lf 1621361844068098088) (lf 7305604285601620901902) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443154597) (lf 7896026205547059920926) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954113218) (lf 1044925284308811812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 891820483057057814) (lf 2007157) (lf 2007157))) (node (node (lf 120409073885339) (lf 878304192388087836) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 9371873826633658515502) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 7748272096877392019464) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 9002893903664964468772) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 96218610196615) (lf 8043555114444149587984) (lf 96218610196615) (lf 96218610196615)) (node (lf 1459208065542299652) (lf 9371927890719907987540) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587351) (lf 882782497342144524) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 9003056058540317540434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3547567) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 6863008536317934354460) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 891801246435426318) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052578913616040) (lf 7748380186566983991310) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252833928) (lf 3309941) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 8043699237328807100446) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 891820489163980868) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040563618513108) (lf 1126027458379579414) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 981879282806915107) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9372026953419035902006) (lf 4228243487) (lf 4228243487)) (node (lf 8255135771) (lf 7305604282303086018568) (lf 8255135771) (lf 8255135771)) (node (lf 140204578857147) (lf 9224471005331995918372) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 89464347826477860678582308) (lf 9372026932528314974224) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118211393167559) (lf 88520082333708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 6125057699778824273932) (lf 1827033) (lf 1827033)) (lf 3293455))))) (node (node (node (node (node (lf 141839281766404) (lf 3490065) (lf 141839281766404) (lf 141839281766404)) (node (lf 92919941079177) (lf 7379400274593406222360) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393151111) (lf 134151224172660) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105565) (lf 9002749775282748817420) (lf 2105565) (lf 2105565))) (node (node (lf 15944059559941) (lf 3293509) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288703017) (lf 7379535384781250838556) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 1098966829294845966) (lf 5436465167) (lf 5436465167)) (node (lf 16980517037) (lf 7305793436785970806798) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295441541) (lf 3277175) (lf 14295441541) (lf 14295441541)) (node (lf 3825541145) (lf 8855419026968287068190) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1157559257807093828) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 7305649328194964455450) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 981891933230809140) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9150485882748046737466) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 9224065665972369047560) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663316666) (lf 9002893904764476096550) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1155205) (lf 3326235) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034107016) (lf 7379517368183718068248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 1157540562082611208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 133056343867586) (lf 7748524300655548481548) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 918828892453732493) (lf 3293515) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855234388183685070992) (lf 8043708243428550230044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 135250735710230) (lf 7583965261) (lf 7583965261)) (node (lf 16174932143) (lf 9076842997451894620174) (lf 16174932143) (lf 16174932143))) (node (node (lf 1252047977422454807) (lf 3416479) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1414164371881811994) (lf 9150485872852442087464) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 135804250415315) (lf 1157560358258262098) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440055) (lf 9002893898167406329882) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1319071) (lf 981902379597906006) (lf 1319071) (lf 1319071)) (node (lf 1056817) (lf 9298276008120105762874) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (node (lf 14093889002893308837950) (lf 9224471006431507546150) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992653) (lf 9372080980121890029592) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 891801246301208588) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892551) (lf 747675606019391502) (lf 1892551) (lf 1892551))) (node (node (lf 113810124955783) (lf 3408225) (lf 113810124955783) (lf 113810124955783)) (node (lf 11363716799950966136868) (lf 8043537107742221467678) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 1157562553523453978) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16174948529) (lf 891802890870751254) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738724379) (lf 774698303698001936) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 9150485875051465343020) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 7305541231908302716936) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 9224480007033692536858) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1026919682631073957) (lf 7379400270195359711248) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 9371900864724097204300) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 6051171644292049518604) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 9224480030123436720196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702671) (lf 7379454319987958022172) (lf 11879702671) (lf 11879702671)) (node (lf 1486246157188972554) (lf 725164211931660302) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 136904835899593) (lf 9224065669270903930894) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82209907429036952849072140) (lf 3342697) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437260579666835849238) (lf 7822257243650597011486) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327672045637) (lf 1157562554194542628) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675407239156768852) (lf 1126007667169984534) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 119859250954395) (lf 819741997224189982) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091061) (lf 9371864822732938641460) (lf 16980091061) (lf 16980091061)) (node (lf 6241869907) (lf 693629111150755848) (lf 6241869907) (lf 6241869907)) (node (lf 68727731871803) (lf 9002902910864219226148) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1035923583082487942) (lf 9371765723749927010320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 9372026971011221946454) (lf 125908377182341) (lf 125908377182341)) (node (lf 778333) (lf 1107962482066112524) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 9224480037820018114642) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13020217476) (lf 3293463) (lf 13020217476) (lf 13020217476)) (node (lf 128105521160359) (lf 8043483061248158040088) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466157489704943750) (lf 630578723279699976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777825) (lf 7305658327697637818380) (lf 1777825) (lf 1777825))) (node (node (lf 42334217707533) (lf 3227975) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 8043618171436002656284) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720590862) (lf 88521021014038) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 15369609389) (lf 9076680867865308987406) (lf 15369609389) (lf 15369609389))) (node (node (lf 14295670941) (lf 3424633) (lf 14295670941) (lf 14295670941)) (node (lf 12416639145) (lf 9372026940224896368670) (lf 12416639145) (lf 12416639145)) (node (lf 48934106488855) (lf 1126007669787672644) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440148023) (lf 9076536759274302636058) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550798350) (lf 963872580610506787) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 8043699252721969889338) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967399051418) (lf 7748371176069194350600) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 68727732084829) (lf 8560181054193896308774) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1613957) (lf 3490077) (lf 1613957) (lf 1613957)) (node (lf 1425580) (lf 8043618169236979400728) (lf 1425580) (lf 1425580)) (node (lf 110514274869385) (lf 1157559253780561928) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 9224263826554996965388) (lf 15638241445) (lf 15638241445))) (node (node (lf 25839664226315) (lf 3359055) (lf 25839664226315) (lf 25839664226315)) (node (lf 16308986039) (lf 8043744272225569259548) (lf 16308986039) (lf 16308986039)) (node (lf 7583965201) (lf 747686059164614682) (lf 7583965201) (lf 7583965201)) (node (lf 139654084739278) (lf 9224480000436622770190) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 10330428900450345598984) (lf 3539325) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845873339) (lf 9150548923247225389096) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 1157560359734657128) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 8560181047596826542106) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 1117012562409111587) (lf 303139) (lf 303139)) (node (lf 1564849) (lf 9371909869724328706120) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9076689871766028861448) (lf 16980353243) (lf 16980353243)) (node (lf 17114783967) (lf 9002902928456405270596) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 9740205152083657170948) (lf 3375405) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686309) (lf 6862900449926877265948) (lf 11879686309) (lf 11879686309)) (node (lf 7181295693) (lf 945832896219463692) (lf 7181295693) (lf 7181295693)) (node (lf 15503777959) (lf 1044913185855029262) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837190414786694) (lf 3514795) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548469) (lf 6862972508620426952734) (lf 1548469) (lf 1548469)) (node (lf 120410953392339) (lf 1157516374705487908) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007283) (lf 882796790993436694) (lf 2007283) (lf 2007283))) (node (node (lf 50031738707979) (lf 927820693310300176) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094074925) (lf 9372062976718496792620) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 9076428662987640897544) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 8560036937906308562980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9372081008709192351820) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 7748272099076415275020) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 9224317901636362715206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 8043555121041219354652) (lf 11745419407) (lf 11745419407)) (node (lf 5167947789) (lf 1157515273717448718) (lf 5167947789) (lf 5167947789)) (node (lf 132506789159081) (lf 7748371179367729233934) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316511015049) (lf 3441009) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292327) (lf 9150422816960100646942) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530437) (lf 1157540564095877158) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 1107994367903711254) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237069837) (lf 981871586225446942) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341815) (lf 9372080995515052818484) (lf 4228341815) (lf 4228341815)) (node (lf 6376087635) (lf 945830694041600008) (lf 6376087635) (lf 6376087635)) (node (lf 13946297033705294348346) (lf 9002956954059747770404) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 26940786663461) (lf 9371846788543219826704) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 9372026973210245202010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 7231817308207136849932) (lf 761937) (lf 761937)) (node (lf 3326217) (lf 9224480056511715786868) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 7895918115857467949080) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 88519813021704) (lf 57729796874311) (lf 57729796874311)) (node (lf 876579) (lf 9076545758776975998988) (lf 876579) (lf 876579))) (node (node (lf 95117487743109) (lf 3408201) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702673) (lf 9371783744745506291740) (lf 11879702673) (lf 11879702673)) (node (lf 13893165199) (lf 107762944606230) (lf 13893165199) (lf 13893165199)) (node (lf 131956697825452) (lf 9002902898769591320590) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 116560313417880) (lf 3539321) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622745) (lf 7896026211044618059816) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 1157552660871446598) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684412239320891446) (lf 7748380193164053757978) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 999903581619609754) (lf 1117002666804314147) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 516157) (lf 8043735281518988918842) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 7231871349203642138632) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227422780) (lf 8560235097389424853030) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 1351112876781576228) (lf 9371846792941266337816) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 128106595147913) (lf 1157503178955145228) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 9003056020057410568204) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3227987) (lf 43433863553039) (lf 43433863553039)) (node (lf 16241868980) (lf 9371927859933582409756) (lf 16241868980) (lf 16241868980)) (node (lf 14027432137) (lf 1157533966220705818) (lf 14027432137) (lf 14027432137)) (node (lf 139653413453998) (lf 891797393312530454) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10330573028833030774792) (lf 3506559) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 9371927866530652176424) (lf 12819325083) (lf 12819325083)) (node (lf 1108007568621101266) (lf 1157562559563251828) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9150697582724241866934) (lf 8560235090792355086362) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10773132750418941878306) (lf 1144050657881211000) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548465) (lf 9298239987019668127816) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 9224317867551502254088) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 9002956971651933814852) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001325703) (lf 3359023) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992653) (lf 7822131141761518780444) (lf 12684992653) (lf 12684992653)) (node (lf 7181279243) (lf 1098966829160628236) (lf 7181279243) (lf 7181279243)) (node (lf 62129453998121) (lf 6051225688587089690638) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 8043591150937750011934) (lf 12416622757) (lf 12416622757)) (node (lf 981902380739748034) (lf 1157532867380150308) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16846315731) (lf 1098969576328445974) (lf 16846315731) (lf 16846315731))) (node (node (lf 10404369013426501148682) (lf 981868287690563608) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 8043618181331607306286) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 6124958618387998687240) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360888) (lf 7305793448880598712356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1324087979945549858) (lf 7379454313390888255504) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 46734412128261) (lf 9372062995410194464846) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587355) (lf 9224011624975863758860) (lf 17114587355) (lf 17114587355)) (node (lf 3293443) (lf 9076897071433748742214) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379454317793767399556) (lf 3473729) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433743) (lf 8043564128240474112028) (lf 1433743) (lf 1433743)) (node (lf 14027432077) (lf 1157516373229092878) (lf 14027432077) (lf 14027432077)) (node (lf 8855486620552901755048) (lf 9224110705267177717774) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 9150485867354883948574) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 1157560355305472038) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 1126015363751493654) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861595) (lf 981877083783626787) (lf 12684861595) (lf 12684861595)) (node (lf 4228309039) (lf 8043744286519220420662) (lf 4228309039) (lf 4228309039)) (node (lf 8255135827) (lf 6051225685288554807304) (lf 8255135827) (lf 8255135827)) (node (lf 140204713140411) (lf 9076843009546522525732) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 57727112241161) (lf 9371873810140984098832) (lf 57727112241161) (lf 57727112241161)) (node (lf 179225630408775) (lf 9372063014101892137072) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 9002704739286475030540) (lf 663585) (lf 663585)) (lf 3326221)))) (node (node (node (node (lf 9463472261) (lf 3195163) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 7527028270378879615000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745221) (lf 747686057956655112) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 8560172032700990390284) (lf 1876163) (lf 1876163))) (node (node (lf 112711552966797) (lf 3162443) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 7822338307344378200092) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 127554154201110) (lf 5436465229) (lf 5436465229)) (node (lf 16175128783) (lf 9002956941965119864846) (lf 16175128783) (lf 16175128783))) (node (node (lf 30238650343447) (lf 3277179) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 8855274917277769089064) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 1157562556476244038) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775538359) (lf 9224119719063502241818) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270367) (lf 981896882039767116) (lf 270367) (lf 270367)) (node (lf 499761) (lf 9371927876426256826426) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 9002758780282980319240) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 9003056034351061729318) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 891803995215036551) (lf 3162407) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1450157) (lf 9371900836136794882072) (lf 1450157) (lf 1450157)) (node (lf 128106595131529) (lf 1157515273583230988) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 9224470992137856385036) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593105864873598986) (lf 3391829) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1387141674337476644) (lf 6715371534432717832222) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027399313) (lf 1157552657918656538) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 1107970178647539734) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 17044376608779) (lf 112163272884259) (lf 17044376608779) (lf 17044376608779)) (node (lf 1532059) (lf 9372062974519473537064) (lf 1532059) (lf 1532059)) (node (lf 5973401685) (lf 5682227753418909384712) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 9076843004048964386842) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517413531813) (lf 7526956208386795044880) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9372081006510169096264) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 9224470989938833129480) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 9076843027138708570180) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110510650499205) (lf 3506479) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360113478899384334) (lf 9150296715071022415900) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 7181393931) (lf 1125988426924900364) (lf 7181393931) (lf 7181393931)) (node (lf 1621357445551554600) (lf 7748326143371455447054) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 26939175837705) (lf 3178857) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 8043600158137004769310) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1157552658589745188) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 945863679390810134) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073901723) (lf 918820090991108124) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9372080992216517935150) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 8559928836122088685576) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 9076680879959936892964) (lf 2056315) (lf 2056315))) (node (node (lf 127004935774343) (lf 8043564121643404345360) (lf 127004935774343) (lf 127004935774343)) (node (lf 1459212463588810756) (lf 9372026969911710318676) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038111) (lf 891789696731103244) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 9076843034835289964626) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 3178821) (lf 1812062219) (lf 1812062219)) (node (lf 3288719405) (lf 7379517370382741323804) (lf 3288719405) (lf 3288719405)) (node (lf 14832738445) (lf 945844441963970574) (lf 14832738445) (lf 14832738445)) (node (lf 1007723) (lf 8560036925811680657422) (lf 1007723) (lf 1007723))) (node (node (lf 10537345157) (lf 3342709) (lf 10537345157) (lf 10537345157)) (node (lf 8120639543) (lf 9150503881753393463326) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 891820487016497220) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618513076) (lf 1126034055449444374) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 17044242358287) (lf 981891932693938220) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 9372062982216054931510) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139091) (lf 7748326140072920563720) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578660539) (lf 9224480012531250675748) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347790445215167578120) (lf 9372062961325334003728) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127007486189767) (lf 10805583894) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 7231862344203410636812) (lf 1827025) (lf 1827025)) (lf 3375377))))))
set_option maxRecDepth 524288 in
private def p35932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3c3e18b7f06121f04349869500c61ed430883c7078a243c48987e10fc623bc42586bf040212bc02089e72243027407e511d8dbe151c2d0874909d64334486498b8fba1f143e0869308d21a5411a80630f7e262c3e18b7f17022dd488e84fb09f234b468286e1003a417682e83e0a23b1f0c3e2863d0ce9445e1ec801d20bb222482381bc8fbb1f74366902096a720ec41ec8c3110d1f763df87c316fe445c5b9854b0f8a2df425581ed0f821a4c2348695046a018c4c58b81131a41745b081bf0db6189c15c911d0dbe2dd427c810914522d4c66f8d05036e007441e87dd07c12d4e3e087bf0f862dfc18581a30f8a1a540318b7d0f6a0f0432190fd008204dc40b87e111de1afc1428b52a23b18f4696505d8f7e1f0c5bf87c50f82018c5c086e120ba34b288bc7bf131a445c331911b8db6189a88bc7bf131a1f143e086950d26446c03187c316fe2e0469686e1222e2d8288dc7c30f82184430686cd0dfa189c1f1866322361102031c7bf0f8a2df43e18b7f0caa2c6432883c5078244740319109a06a089a031c7bf0f862dfc3e28b7d0caa2c643298b7300b6018c88451178f8a1f041e283c10d2a06fc88b8226a23f2444494511d8f7e1f145be87c316fe194c5b98655163219444c686110c1a18cc225911780b6445a40ec7e71039446e3e187c1078a0f0431386ff0c9e06fc10f51198fbe2184161511780c6003a88ac2dd0dfd444e225822716e6012c58c51118c3221fc887c91911a52d4e1148b52a21b05c4885c82f0fca24b43cc51098f7e263400751078db20d0c15c51058102118a45cc007117223a43e951038c8a1aba830c647081d1fa648c87e883b340c40ec4847908e41841fc51018f7e178430a50ff8cda1d7287ec29b037e0872538d0fd069a0d2453850fd94d60d5c54a50fb8f7615042e085f885ff15043dd82ff06ee1c3c1d4874721a221d2207c3cd081d43a625b90e8968f2d1c0b950f98f7e1ac287bc3b30c02066287ac62d07e143ce1b48230a1e317e446387df115611c2867c5f9219e13b2877c3cf0a6943b60d4835f07060f2286cc38b03b64362875c62f039543a61f18442a1cf077410e50e58c02180c1e450e387c616cc240487390e60ea2870c63307dd437e1e583eea197432c1d450dd837e089a86dc5ab02291ce61e68401001d1cd639a86210e71436617a90d78daa0ada86ac7e711a143463f0890e968f17e44148927118d2d162cb90d090a3249c428450b968a2d1c3dd850aa1a3170486850c786de431a869c1a90b76027c0bd50d18a7e13142fc84e9219f231c866c927117d23363f288cd0bf1432e4388931926624c240fc81f1017246c40550c98af23dca863c34705f243061d490c1057d43164938860a187089401e8448858f0b1c1d490c190c2249c43950bf8abe1d6a85ec383070a427e01e909ea177055c45b8821920a208266bccd719a60f2285cc62d07dd42de1368232a16b19c43ae50b3987e30f41e450b1870608ca857c1ab212a18341e448639222218a856c6d10c4d42ae3658626a15318a431350a786c60a6c1e44195834e0652852c559096e428e1f1844a9423069c0d58a10a1431eb435850818796420284fc64f03d5427616882b6a137157484a509985a2044a84bc6d90c4d15860d58561027542560d5813aa127122c7d55051834e0e1c0ca4841a0a22102848c8a3116d423e1228230a10f0d64843508d8c8a189a845c9050ff5145612c87a68a17145428585f8a1131ea4322873a8f4f0d041194409879a10222e6c7b70b9a1e9a843c7b90b520ea40b98873210b249c41450838d7a0ea447888f310ed420627c84da8fab00040ab88230faa2294233507f916e2476482891ca0fb092c050507b879610b420450798486028283bc6390c4d41d636a8626915f24cc4575073a0620752838c8d50c312036474880ca0df15ec82c4b1f8c220f1c1e2809d01f12c6e3e287c316422c6c3298b1ea08b1f043df9044a0bf417c1fb48939186224a3e7c7cf000d41b6812883ea0d7406441047dd8fba2222834c0070faf1f643eb5067a01a0fda832c7dd108d418e42383fb20c31f7444a47cd8f9a22341fd47f992361fe282fc8931186211282ec63d0ce5416e012800ea0b3145c82bc3fb20ab1334829c88d20a3246c45a48a3920a228a827c3e1209b21fc3e487c78f8e001a825c2430399412600e81bca08f1f7441e50458db2410e1a08784a083402c45950358f8a1f0481a5003800e400c0de48bb918622ea46cc8d90c3140fe372903d8c32132c46cc8d9207723a445c503984521a5281bc02d039940d61228694a06710b433950318c32210448d88d4a05f07cc0eb502d8056003a815c61b0f8a1f0c308860d0c82110c33e5029805a003a813c8d90c31409648c88348fe324643f84ffb9ff6228a811c7c50f821a4a810c7c30f82407e27d86fca03b119480dc0071146406648287cea02f015407d47d18fa2119a453c8c3114d405666b81f31a09404e3e88464a02300ec00747d18fa2228a807c3fb201b3ff4450500b923221fa804c7c30f7e14bc398500785aa1bfa802c007200720d448c87c6a00300cc0074fff91aa3ff648d888c8fa31f4446bc8d70c313fee48288d69ff3246c4204ff78f8a1efc13886b096d31f143e186590cae2da27fac1b103b13fce32687329fe30f141e081db043d) (ReplayFast.packedGroup 6 0xcc358863d0891056e30683c102b6003c08a80592129031e3e187bf0c2218042e185c717ae2c4424d80c7001d13a62d087c30f7e1ed4303860117d22fcc2c5858f09861d7c2748797223e23025f4c7c30f7e18041e383b30b8e065c5884b45818a003a242c5a10f861efc3da860d0c0e180446387df117e2494274879709861d7c2c48bf3098a14d45f441598f861efc2d087b50c1a18041dd8359069a0d5c55d8ba9169e434c0ae8159001e2fcc58885c7018a17e45a288c717d21f7c45f84e9098614d2062c7bf0f861f145fb86110c0212842578bd713fe031424d43a1805e0f2c26f863307de104489b847d07a211a42d087b50dbe151c27688bf11821f7c3f088c712521e643c883a117561ed468c8c5900fa19fc242906708c5121624284890bf144de26f913722770f2c89c5137a2762d840e190230c3e18d431491370dbe341c3e087c50d32092c2378c58a26f184430684410f861efc1e283c1226e2ef46808d050cae106c59f8c23043e44f60108035001d44ee5b081c309be1f143e187bf0c2218344da8bf70dbe44e468383d3177211043149022a27318cc44b50f5805e43d289bc7c30f7e184430683d107a611045de5135826e2c640b949039236240a3e9c7d3000d44ce010800e93170f2c4c550c38e0e108486151158c1a184422187c50f861f04315867b0ce63fec310911497571f0c3e08baaa2630414007512f8cb22cea896c639039544ae32a8b2882071f0c3e0810302021c02894c6110c1a112c3e287c30f7e290c5229113146d449e0248c2aa2471f043df87c317f61f145fc86110c1a112c5df8653008e30aa88bc7c30f821efc5fd870f17d51bfe3e187c10dfe043c37e51138ca61c1c68290c3882a345a82ec7c50f86183430884430cf61efc5de8a45167e012c3834fff8f8a1f0c33d87bf17ee290c59d8bb90cb2012c6154b798c561f143e187c1131a19cc0878b789ff71f143e186110c1a0f141e0821d0886190c339498b8a06262a430c6e106a60b0c3a48861124e2432612c43f07d92f2e1f08b5303752f1e3e287c30c86084433a4bab8d9e401a404c26f03cd1f9e3f3880896ff01146154b7d8616108a1fac3f516f73ffc30c4b798c421bfa5bac6110c1a0f141e0805b21852d9e31c82dd206d268613b86b091a7234c30c467d8c323fec23141c396c22d9c15d867d0f821f1434c82350f7e26843e18bcd179e2f2c308860d0c0e070c36f8bc716ea408c30d861d0c5218cc2828b790e7e194c5d584412012343488b8ce496f3315466f8d05003241725bac7c10f8a091434c41c396ce19f43e087c50d321efc4d087c3179a2f2c5ba81c30d252d9e33e87c10f8a1a643df89a10f862f345e78bcb16ce2d84370824516eb31643e087c50d3208d46719023003218a43198d2d1a0e194c32a83dd16e72d4c0dc4b618f8a1f043188692963320a44938814950b1f8c478467d8f821f1412586988cf719f430d867a8e0f3094611841318551c06383861d0e0128a61e283c1043e0894011900093cf1f143e181c3037e19f24c6c7c50f861f0431586fd0c4219ca4c5c637112f00bc1f8457581d6108e40187e1102e04da100d00b1115018e3df87c316fe1f045c0898d0c22183403182010c6618a43188d2d0dbe1b845ba8b610222108c615857516e611043a0c037001d15d63e087bf17020804319860d0c62181c3e18b7f0c52018c69686df16ea1b845b0810f150a16a41ac87b50c3a186c3998d2f0e821d0c60181091452108c09b88150fbe24943cb882902e220643f1889b102e1f8446485050f8a2df425584250bf214742ba8b79099e2dea211c7bf0f822e043e18b7f040218a403186311a5a1b7c5ba86e116c218cc3068109145218d430883c50782010488942018f7e1f0c5bf87c50f82183430386010d26080421185410a8e152c2a78b7916ea2dcc51483e30a0a042437f86c90a6d108e10087c50f821a4c03187bf0f862dfc5c087b50c1a181c300898b0dba1b7c3708b7516c21414084810f07a20f8c5148a8516e6068c2d4835908461f7c414892502e21e5c09e858b0afa2dea211c7bf0f8a2df425587c316fe0c2c0d187b50c1a180440a8897121a04cc21187470a461c2429b8b789317018c3df87c316fe1f145be87c117021ed430883c7078a262c54281a10b520d643ee879907460c241858925125a2c6451487df0fca23b441786bf02e612ac257808516e6279c03580fc93171f143e086930d2a018c3df87c316fe2df43da898b0e92243448789150fbe1f843f2892511de206c8918a29034604dc020902b13ce449614884af0d7d448e3e087bf17021ed4081810116ea2d842d0912186a61e624c5c30b060a28a40808b608fbb0d642d487490f3217de48684d1924e2492100c7bf0f862dfc3ee8b190612130c3e287c10d261a540318b810f6a44745ba898b224613443a486e116c208042fb902b13ce01140848a28a05718441e383c5224117de3e287c3185613e4815867484031efc3e28b7d051e1f0c5bf830900c61ed402082011092212c3f087e311de206435f85f7095612bc09b8b7313ce019c51444d18f6a1f043df8b810f862dfc03184c30fba2c64184911d13162dd43e28b7d051e1a4c4c686110c1a17c42a0854b0d7e2de45b988ef09a20f8c3f086271092100c10080410885448e3df87c516fa)) (q (ReplayFast.packedGroup 6 0xf0437f849b0e0e089445f83c1078a1c1c1128611078e03f430684490f8a1efc6158d2d0dc215045dc89ef16522d940ad8109146d1c1e3e287bf0c9209ec35845418f8a1efc2a08645134115066908d170f7e183430085331a5e145c2a046ff8c220f141e383cb0c6600bc30681df08920fb423e80fd07de13e43e287bf0c020f0435786450c9214cc11288bf1a2e30ac6908d2f0a2e2ebc2a0c9fb00922cc217fc6e105fe2d920efc6330f8a1f0c1e283c103be19cc33d8643206a08720efc633018a1f0c3df860d03be15045f046bf8072003a0efc651018a1f143df87b50c2218341e383c50782077c37f81c308fa43a407e8bdf17b627e425782910d7e23bc3f0890f0f921f6418587068fb31ed430686010e8e1c2429d47c98f7e18341e0854f0e0f425451f46ff8c6611a481143db86b205ca0efc0c507b61944319860d03be1506874902283bf141c1e587c50f821efc3da86110c0e18041e383c517be44e423e80fd13f2069425782910d7e23b447887df0fc620a446581df17ba13642c4858b0f0a04f40ae8aad0b520d640b843db8ca218cc3e287c10f7e1ed430686930d2a43a48158bdf13f2069425782910d7e23c43f188cb0a822f6c36c83da8a83183430086db0daa14ca220c6e122410f6e3df86070c02077c5ee86db0b11077e2cd90fa818f03143e287c30f821efc3da86110c1a181c30083c7078a2d8431880c7079600bc281847d07de2f7c5f086fd01fa112436486cb0d9a27e432885330b12069425782910d7e2f6c5ee88f10b361f8c46590fa818f1f0c3df86110c1a110c88a80e5018e2ef2072d0c30e0e340420d8d04818f445431880c5078a0f0488487bf0c1a18442218bad09f644545b084690dba1ed445f8b291a2e34146158d210612005c1ed887f0f9222cc26485410a2e1f746978a9b0d921bfa062c7c30f821efc308860d0c02137c06380c50dbe03940ef8443088218c438086fd222a1a3c36486cd0a1614cc45f8d171a0a30ac6978d21082a145c5d744418c1a184422187c50f7e0f141e08c2f1a0e346420a8bb908821f645948227100b18a47fd47d98f8a1f0c0f686550cf634b2220c7bf133240a20efc0e5018a1b7c06391370f7e1844306802103be11042748d2d1a0e34642098999001d0bfe0df869483bf18a45d58629178e11a46838d1903be18fc4db41df978e33d40d88c050ca21f143e186730cea10440f6821919c600741ee887f110e1f243ec883f111620ec0eb81d507f206ec0dc827f06a60bfa072c0c50dbe031c26f87c50f86039401a81df0c5226344db863f100a19ca4dbccf5194a0f041d982f51a6a0b94031498d8f8a1f0c3e086fd131a1884402c05b0ce9077e308860d0882077c45f84e91a59077e01a8009078a0f0402b821f03bb0b4408c40e5818a1b7c06387c50c2218341e283c1088603940ac868f1a5a22fc11281df03ba43e2347c7c50f8218c434a40e58c220f141e380e501f6031c30680c5226e137c1e0868f212a201245fc7c50f7e22fc329912e917f1f143df912b177120163068611088600243e287c30232201433d89e71ff52016306861108861efc894850b1ffe444c4f7815b1651142e1e283c121b9056e32a8b7e81cb002406286df018e44dc26f87c50f861efc308860d078e0f141e083bb076602ac0198039088642bc08a811901ca03f40ad90fd1ffe19ec88989ef1652195461580452251056e306861108861f143e087bf078a0f040ac8695044a18c431a8fff185e33d4671911303e22ca2072c3c507660eec1e090af0c1a184422187bf010a027c04d8159225208947ff911313de12bc07241598f8a1f0483340e5834a151c36f87c50f7e0c2c0ac80e501ce011c1488bb882b306942d087c30f6a18343008801100620143ef87e10fc622fc4928817119613ac3cc81370266130c1ab80470a6a142a062c0c7226e168426f87c50f861efc5fb815902b629142a48abb0012045408c80c517d2021404f809b02ea2d3c4ff828b136e1f0c3df87b50c2218041e390f709362c445eb85cf016a28a62fc80e71062232a4dbc7c30f7e26dc3e287c1078200cc01c905d145243f4833c6290d292aee89b8abb17d31844303848096db17e45a2c8171222232255dc7c30f7e26dc1d0c027001d056e3e187bf136e056c3728b6d020a0e8400748318fc620121d0c3c507820eec1d990af0f7e1f0c2428b110c22180401983a109362f5a242c60d0c020f1c1e083b3212a00cc0cd43a18f7e1f0c3e28bf700a200cc02c805713fe2ef459f867b016a195c642415b8f861efc06383a1136e137c2428105001e056c274c631175512163e187c10f7e184430687011a0e346408d8021088630bc20a8bbc87431f0c3df89b701fe040c0808b6d0dca003c0adcd191a0e1844306815b00b2110a0adc7c50f861efc5de8415082630bc69680570cf505663e187bf0342068c55d8a450206040460286e516d9031e89b84df0f861efc30883c7078a0f2c017863308fa0fbc1d080c70346069452289ff00ce03f2063c7c30f7e0e8401783cb09be18cc1f7860d0782031c2a48a45212a016400740c9926620c2063c3a1226e00bc1e883cb0b421ed40ac8485018e2d142fc40c7a26e0f2c1e8802f0742056426f863307de13a43e187bf0f8a18443068601018e2fcc0ad8b110b9e2f5c24d800f0192) (q (ReplayFast.packedGroup 6 0x3044023804517722cec5b08c590dc22dac34c811d8a160386334902280c71efc3e187c517ee0f141d983bb078204248578a430616153c30883c7013203f44fe87c117f20d642d480e10dbe2f7c03190e31772011c0b840e181c2184404c8607090200bc3df87c30f8a2fdc1e283b307760f0408490af14860c2c2a783c701fa27f40b587c117f21ed461787dd18b2011c022865101162ee459d8b4d21c6142c08e40e18c22026430384810c661efc3e187c517ee0f141d983bb07821c1c08490af14860c2c2a783c701fa27f43e08bf906b216a40d087b50c1a180436e88870f3224943ef88c7121a1d14384853717ce146c2908c51184e03842fc41098f821efc3e28bf906b216a43e18bf7008213ac5ef80630212290c2a788c082e306840b8410980c61f043df87c50bed018e04c87c50f7e18443038601078e0ecc09e8197161e05040a18ba517de163c2c5878100c6290c08487d909f23164683848108de070a275c7c10f7e1f145fc83590b521f0c5fb87b50c0e18041e383b30dbe151c4d0813d032e2c3c0a18bef0b1e162c3af84c30f2a24a43f084ea93431efc3e187c517ee1f045fc86df06b216a40d087b5221923060d0830b02e304dc58c8170905300bc00745f797f20d642d481a10f6a042488644eb918213aa031c7bf0f8a0ecc3008707078e065c58787c117f21f0c5fb87b50c1a181c2a7830b0242047c5f38063099e14dc2c687090ebe17dc37082a916d517de1ac85a90f2a17dc3a247078f821efc3e28bf906b216a40d087b513421f7c41489250f2e05c409e875f0f8a1efc30386010b1e1c1a4f7c63520690fbe31d83ee93cf06840b949a18f7e1f140d087c317ee20544d08a430a9e0c2c09949a18f7e1f144d08b6b02120b5465249b797ce1c3c03149a18f821efc3e28bf90f862fdc37084e9194926663e187bf0c9a0bcc36a8732909723cc425498d804e090c0e4490f834644d2443c7c30f8213dc36686fc90eb0ea409a887510ff244440b486590ea0ea204cc02701321efc3e282fe90c318b433947e58f8a1efc32386b08f93007c00744078f8a1f0c3df83c5078218f4339862f21ce1ac20c5c7c502b31efc35740c580121f143df87c30c020f1c1e283c1076600ec01e819b044a087458786410c5e101c3398be70e7204845ea80b518c9027e00487c50f7e18041e383b30e7200ec5ea8c15033602d458740998f7e1f0c3e28bf702b2290c185854f010a1f045fc89b507820eec04f839f06b20d4c1ab8ab916d62d340ba810f21a602640e189fd095215d40208047008a2ee459d8b7521fa06fc87a8669007a3fea04fc7bf0f861f145fb815914860c2c2a780850f822fe43da83c7018a17bc2d485a10b4a2ae45ef81c302ea043c04f809b16d62d344fe86e10512121487b8b0f03161d243288575008e01145dc8b75167515d60d185748d7f205c48888028317068c48789150fc21f9440188751036039c1d4818b026512163e087bf0f8a2fe43e18bf7021e2dac3708a430c1a00ec019803921d21f245dc8b79008e30ba062c7bf0f861f145fb815914860c2c2a787b5018a00ec01980390f92194443087470e921c2436e84850d7d21863df87c30f8a2fdc0ac8a430616153c0d180850f822fe43da860d0c020f1c1d9890d122a1f7c3f2882910360f6c0998ab902ea065c587812117ce14d4261911d10c21f8e5ef810f16d51f26308860d078a0f0411284491ffd12163e287bf0c1a18041e083b30a760bd45f3812300c503163df87c502b2290c3068601078e0ecc0cd8b0f0f9204845f384070a761c243df87c30f8a2fdc0ac8a430616153c0d180850f822fe43da80c1018a01042428bde8fb318c481047c98f7e1f0c3e28bf702b2290c185854f034602143e08bf90f6a181c30081330d7e205436e87df105224941ed879515721d7c0ba858f19221c1e2be8bee890b04dc08888150dc21212203c7c50f7e18441e383c5080e00dc2028bd501f62ee44fe8047016a305235fc7bf0f861f145fb815914860c2c2a781a3010a1f045fc8ca502661b7c370881517be12165b587df021e20a41ed8ab885ff26d400741098f821efc3e28bf90f862fdc36f86e117be04245b541df926621920acc3c507820eec1d990af003e02143e287bf0f822fe44da87c317ee003c02b8059090a01440198b3b0cf622fc58789fd0612300c6508c85051a062c0bf9087197e05d455c411186161d14063c137122a030e467881a81831f143e186110c1a077c22180c10c5219ec0ac82451ff50306306861103be110c06380c50f8a1f0c3df83c7078a03944cc8bb9177a2eb417f8c031a5a1b845b2810f0212044454d912906161afc594828f02b627bc07e80fb010a421c00780c101862be41be8b588d7f077c072860d0c22110c3df87c3177a031c17f8d2d0dc22d943e287c1078a0f04113850b0a8318d434a42ff83be031c30687bf0c22110c07287c3177a26643e287c1078a0f0445f8227044a00b431a82ff0d261a54815850b04aa27bc5b286e118b2035c35f8c8885ff18d43e187bf177a22fc3e287c105fe30ba0efc7c50f861efc308860d0c020f1c1e283c1079600bc31981df08920fb423e80fd0a822fdc5de89ff0dfe2cfc11286490e0e126c35746ff8cae449a2a0c633005e0f2c308860d03be11241f784f907da11f40638601078a) (ReplayFast.packedGroup 6 0x3ec020843700a1041e325840080af042c02b84df13de019c6378c7b003a1f043df89b90042009c083810d182a30dc5238abd008e01140458b7307bd042e2748067191227bc06381c30f821efc3e18bfb13760f1c30083c507820ecc5f186e316de1b6c26c819b18ca2c4c02b8021020a30545238047008a047c5df8b4117020ff410e81db0941031e0338c7b09d232243e087bf0c1a181c2038c8080cf070c1e3860d0782031c033843702761efc3e08611078a0f1c0e180c700ce10dc07d8a01085a27bc306860107820ecc523815b0be201145a0821d1332066c29b8b13021602cc5c081db16bd056e3e087bf148e1efc3e08611078a0f1c0e180c700ce10dc07d8a010c020f041d9819b162602cc05a8b5f17b20ff45f585f70242042c60c8b81008a0bd40ed8b408137009c08c4067818e27bc0e187c10f7e1f0c5fd8063078e18041e283c10766019c32a8b41044e01a40358a01148e066c58980b3016a2d7c5ec8ff107fa1212033c0c70f821efc1e3860d0782026c52380670275026e3e087bf0f862fec2a7809a80cf031c0e187c10f7e0f1c30083b30042019c500819b162602d439c8bd88137056c020809b03b9056e4f787c10f7e1f0c5fd8063078e18441e283c101f6089c0ad41dd8f821efc3e18bfb0616300c03187b5185604dc0c581dd1035031e37f80630f821efc3e18bfb177e194c02887dd185501463e187c503861904339862d00a21f043df89bb081a018c5df84ab17f6152c1f98653084a226c479881909d20f1c306860107820ecc0cd8b13033e1c1c29780c7185e04ec6198a470e8604da3eec0510fb326ec899470780a21f043df89bb226617c237fc7c10f7e2efc1e386110c1a0f141e0804101f62804023813b148d198e6448c850e7e322a2fbc6d30a1517c661184e9185e1f043df860d0c0e309c203c50509c62f8a200c6d32011070e02b87bf0f8218441e283c7018e03ec500802f005a183430884430f8a1f0c0e188050cf5026e02087c10f7e1f0c5fd8063078e18441e285f10bde12bc2538a01179e03e40348067013a026c0428b41148e2d4455e830906aa243a0c5c0630f821efc1478291168201a450040c78042015e3e087bf00a226ec00740518f821efc3e18bfb00c61ed41e3860d0c020ecc0c58bbf0956194c2a58401008200dc0cd8b130bee345c65080c7148e014402b8a0116820a4418486bd11e223cc48984070e8d031e0cf87c10f7e1f0c5fd854b00c6194c3da860d0c020c2c0908beb0a761c2406387468bef1f043df860107660f1c200819b1626067c01b804100c61f0c5fd818b177e194c25587c50f6a1bfc33d8a0100ae0a4452386bd0f821efc3e18bfb0616152c031865309561ed4306860111e223d447988cf1226206444e8747026a1094203c7090a4617da200c0630f821efc3e18bfb03162efc32983c70c2218341e283c101f6280409d8a47008e30ac3e287c3080e19ea0c5c6110c02062c200849a89431efc3e286b483171f043df8bd909421c1c50083c70c1a18041e083b30276066c5238b13016a30540228b4116ea198c0c544a180c612843df87c10e0e280414881a50f862fec3da83c70c020ecc020805b03362d045898655016a1af4074878191ea1cd646788068e0f0f1c30883c5202d1bfe3e287c3078e18441e280fb00aa014c33d46df852212bc07345f78a762faa285c7c30f7e18fc398415b9402056c5a044eb8a322faa242cb8107b71cd408542ff8cc6189a0eec8cf11ea1af20e1c0630f821efc308860d078a0f04113844916821bfc5df41718b52442c1ed411d879a009421783ec82171f043df911702162faa088c8cf105d042e0918ca882131f143e0861b0d29040e31b862681ff18c4313409f813e2adc54b814d14c5027e04f8af302862e7a070c7c10f7e1e1a062c42f00e1030603187c30f7e2ea432a8b24813f051c0a08b0c8133191c35740638f8a1efc4da809f00421d043df87c5013e00844da800f0f7e1f0c3e28bf700c62ae408480990206290c0d1809f00821ed42a781110e12183430083c1076600d417a853b136d026604f810901320f1c3df87c50c2218041e283b3018200cc01b80f91912066c4fe8b0f016a126c5ea40c18f7e1f1404f802105fd027e0848099013e038462c409f8f7e1f140318ab901fe040c4da80c1001e1efc3e28a430c220f141e3809901fa27f40628b3b1ffe011404f40c18f8a1efc3e080c117f103fe3e187c10216043438040e181c21efc3e28611078a0f1c04c80fd13fa04243038c2f01ae322407f802f090103fe3df87c50c220f141e3809901fa27f40848c2f00c62ae407f8a43008a2cec07089b50782003c01c848503ba087207fc60d07824252070c7bf0f8a18441e283c7013203f44fe81090c1a0f045b08c2f01c22cec02290951485038604c87bf0f8a2d840848c590f822fe40708bb901fe0302084c7bf0f8a018c55c87c117f21f0c5fb86df0dc21f8a07fc7bf0f8a18441e283c7013203f44fe8063157226d4617804701ae290c64480ff202103863df87c50c220f141e3809901fa27f40848b610f822fe44da87c317ee183408e8b6b0dc230bc62c80d71912030401d800f005e038422541098f8a1f0434c406381321f043df87c517f21f0c5fb8611078e0f141e083bb0766042407e90af13fa290c03181c3011a)))) (q (q (ReplayFast.packedGroup 6 0x1fca468c91b11c11fae48d87ea9197246447c48c99232237a30cc8db0c3117e646885f8918f232c2fc48c5919217e243cc8c70bf121de46285f8875321e41d447db90ee0ea2003c7db000d1f2e3e5800682b31f14084815896270f2c816418d833e06320c7c19f031d03a60d280e883af06c40eb41d38362074a0eac1b103a906460cf8190894f1f042534b118f8642fa285c1ad0a150fbe01883ee880f0f2c20344018796100236fc1a50dbd2c3e3de9124912f0f2c44b4af98ab243a255ec31521f92aee25b90e2957300a483c4ab7879642e207ec1ad01f903de0d680f681eb06b407a40fb835a03ea1f6c3cb07d903e60d680f882f706a40bd419b834e066a0cbc1a7032d0fae1e583ea87e30f2c1f844d9879e136226bc3cf09ad0fa61e583e8881b0f34206440b879a102a26dc3cf09b513761e784dc8ebb1f0c3ae475b8f861d6a3acc7c30eb11d5e3e187568eab1f0c3aa4199834e06623d9c7bf0f651e7e3e0879e888f06b422344238796108a3f2c7e512492ab63248ff690932444424487b875217e486a887a953705d40b3487190e20ea254bc3a910fa21ea531c647092e00ec2074a47836240ba4efc51713bd01de03f8076948b1b5c8544a438db642a2499c2590465215e4998856947f00cc8994a379ffa20da500c1b100cd23c625785f9119623cc478912493ff18a433949fd864227ee11a8230906b06bc00c8835037127e619f823293bf15dc82b49bba01a119a4dcc26f007207aa4dbc345046526d616f82b4934300440074069868a1f043df806893330f3c313492582121f143df86110c021abc35882770935247e08781668ffb230c3fe49138a460fea483c021043923be3e187c117761d8c5d843c7878e18441e280fb003e03e246ec03520b5236639f871691ab0fec38b8891118323a448348bf835e412244dc8e9123d223605b80b913a5221e125823090c30cfc15c41098c92042241ac619221e20d2417c1af1795042632381089037008422540638f861efc0318bf30caa2cda403c7c50f82018c5f687651731042608487bf0c421f0482141098c8a04223fdc03103911f868318ff48dff417c7fa410982121bfc119833f0f8a1efc35a84830fc2347c6758d15196e06c42bd80830cfe1f423f0c7fb0fc2201c67b8cef20de32c23fdcd391a56331c2bc90588dff1fec084c6ff0452042240bcff911011fee31186210ff61374119833f0c0e18042c7480787f6223448d88d5036219fc30c48058cfe020c2be846683b306c40ec47fb8c02183429d47d78c32001c3eb88da8fc31f8428b852319391f8e38387c50f861be43b28b1b174219645c246f98f8a1f0c3e086f88fc3349c28c8ca88e0f1f0c3df8063117e1c1c32b8bbc8fbf1dc483f84cc8fbb0fec3ecc007111a246c3e547b591b213323a1d03103ad1c1e3e187bf117e2cfa37fc62107820ecc35e46fb91ba186237ccbf5167219645db46ef8066416a025c76b0ece012a35ec2f5057119ee0d890728cc717dc4ea80b913bd17de05a80b715a501de0bf80bf000e40643fd407580ee002403a45f183420c1c09b454b808e0a2404585748a8f1bbc37c86268a170a7407c44eb82720462223c4c1054a03ea222c4450c16111a274c4b70b5a1852255c7bd0d79129e37d85b50f3d12863e083190dea1d62242c3590f2d108e012862d1849101e31983ec880318cc1f843db8d2244e20eec02d21d505ce0d2808d0b4e05ca0a8c1a106aa022c0b9413b800e41ac0a840e58d9a0f3c27d84da80a30c2c2a785f9168a04ca025c051009600cc3e087bf0fb1012e3df87c10c220f141e380e501fa28040d287c317f618341e0813b148e0c2c2a781dd1222205c0258bbf008e04da025c7bf0f820f1c1e0860d0276291c0ee8911102e18441e280e501fa28043e18bfb0a9e0c2c0d2804b1682011409b404b8f7e1f0430883c5078e039407e8a0100960f04306813b148e448c33486110c0e120481141dd8f7e1f0430883c5078e039407e8a010096448c32880630f6a23bc89240e58f821efc4dd8027001e009c02580510f821efc3e287c30c2218341e283c1007600e42218bbf01ca19ec10e862f0317090c035c2d1039901a63688784809700bc3e087bf1376012c0074067908e075a025c3c7078201443068033027600e4025810b0c5a1f143e18601078a0ecc03382f50c7e1b5433a850b043a14d416884f90231019e3df87c1078e0f04028860d006604ec523804b02161f0c5c083db0f861efc30686010a6a14ec36d863f0e65012e02880ab0f821efc3e18bfb00c61844306806703ba2f8c2a3804b0ca619545df8b41089201a403580410316280452381a5095e2df4074404b80ce1f043df89bb005e003c02887c10f7e0f1c308860d078a0f04019803918561124112813b177e2d040258a4683bb019c0ee8d170f821efc306860109f23484650853509d50776033805101561f043df87c317f6018c308860d0ca619545df8b4108920f8c0348041031601ac5e78a01148e129c0e1c1a50616153c21180e880cf014401d806682b709bc11940678f821efc4dd882880a31f043df87c317f6018c1e283c1038627bc0338051021632143298655177e2d04086c42f044d042e3e287c3018f190402bc42d10c1014603381c309d21f043df87c317f60f1c30883c5018e041c33180571402) (ReplayFast.packedGroup 6 0x1f045f887651735135626a8b8b0ca21f0c33f88ef1a1a27bc39f899720e223443308aad202a33a2477c67f17161d7c3e187c10f7e181c3008b890e7e2eec5de876511de2e1c5d9c33f0b1d2e264f787c50f8233940d7801d0c3220f41ee846908de1a641258c5c89ab2494269c6330fca1f143e084d30d2a08a45c444d38c660f343af87e502121f143e086070c02189c34a82291766162426984d521be00242064b8b976a19fc5c581af11ae234c451900b19c6432c6838633204611a423e846500fa3162865c01d21960f72691c699046a06e2671c7e50f8a1f042b28b890aee08a469186990d2a11a430e863309b644946834bb5924a0f345da4b8980961f043df8b88976b18c43af87e502121f043df86070c021a3c31382290d9a16245d9804b17112ece3e087bf17062ed43b28bb2971727bc6714b8997161d8c5c45127835e0074884512589be0f62891cba107f5448639f8712a23f05fc05f511d96a606f288bc7e50f8a1f043df86990d2608a430e878481c31f943e287c10f7e1e0c070861d2071445644d8770a21b0f34886511389c6131a887c0370819443601b9132a217092c1175109a2220f7a87fc6350c4d43f626888789a6b34d433050fb8aee133287cc1b111ad2de603c8b78a1ef00740dc4b4580f22d1287ac8371ff2075a875c24b090143a64688660a1cf11a434c50e3840e4362870c87f026d437600e841319ed436601a81e6a1ab006c20990d387ba30ae10083f69843434c61581f31841434e0f881f919e5432e3e287c108d21a64865824b18b1432e234846f1a0e18cc81150c386261d6a85fc35f02f542e62d5858ea16b1b6484e4c7b98f231ec30a50a78fb20fda32ec73f0cb942862088676a10f034c066829701f932866508c9f079141fe2688872a0f3146c264507789be159426d507385ca075a837c50720d7137c26c50678c7a189a82fc3cf001d41761b1829307913146323840a989b314462683c8997732ec65c83c8a0a709e485050498e7e198281ac4e30dd540c676784e31dad40be15d81caa05b2304421502b8d72197a810c4151b01300e28d8c02a033145c1fc5017a1961e92804c8a308c9401618a82249fff0b4c15a4ffb96b223e27fbc4c91a6b1044283840c9a5f00f401d8e689a5b005c6c44d27807a00ec73e4bf5887e2fd2690c6d709b6136429285829a3f40140dc4d19a08e06e268bc59707c1345618987589a031244218840a99ef0f745a981b8924f122c49383f699eb1e343734cef84b23fd2675c6d709b52dae7fa871904b22daa663c1f703ad32fe316842d07d932de27a84da99631b5c27c84d909b60fac29284290b052ca62088b2899530c743ac4ca584361d622c1c57f0b06185264ec02b07d932461728a46991740945af4c8189ee1362637c6d709b9319682683dc986f122c44983fa9867005c3e74c2f89be225a613c467184b42442654c2391260fe260cc64304d6082c0f34c158d9618ac3134b518af22d42608c3f109be132a602c03d17c5300e172812a8fef0f7404987f711112fee012842f21bd2fe6185887a97ef10a42054b5f83e22d7a5fac025156d2f8e3208be297e700548344bef85ca3fd25f6c83307512fae20884df156d2fa636c8bdc97cf00bc1f64be3885a10325bdcb7b07f12f8623484df07e12f7e2aa875897bb0f2c316862697b7007400a8d9697b3104426f90de979f07c433d4bcb85be0ae25e3c41307f12efe38b87130f6e0dec49b87a49773106c1fc4bb785be07b40f44bb1884235f25d7c20703892eb639f86e8964b2c9430c4bab8916403c2314ba987da0fc420884df174b0fe45d0d05309912e7e094880d0fa52e1626f84c8963718ec58d4b818ac6046216dc2db03992dfe3b9862688f711ec1f84b7d871a066a5bcc0d701252dd615d870296e710541fc4b6f8a2e146c7634b6b8f421ada594cb2908152d960fc8b5f802a06e25acc5070906103a5a8c467212223e25a7c4110906102a5a6c259168f1ae43594b4581ae004c3e787f301252d0600c81b882070f2c365810292230f343238910967f2a1435d4b3b89c6132249bc8cd126d2ce616f8716966f05d40544b318c7600c41f84b298906118a1a1c6d906860ada592c8bb09912c6e01881cc924f118c48dc41108d20fb248cc4c920820f82488c6cb20ed2416217803700dd23ee3d0871291f315e426648f389160fea474c6bb150a231a0d0c1a1168d152e256854a91c30f2c8704051834601420b8c1a102e1237e18790d8919f068484345f18a9217c2275c02109d50f6e1e583da818b009406244858f721212220c7bb0881230e3e190fe91630c54853487d8f8642d23a4c7bb0e911d1e3dd87468f471edc3d147a58f6e1e923a2c7bb0e891e4e3dc8792837306bc0dc41bd835e06f20ddc1af037506de0d781b681d7069407540e7834a039a09bc1a3026d04c60d181308267068c099412f834604ba09ac1a302691e563dc87948f331ee43cc47918f721e423cbc7b90f2d1aee3de86ba90ab21f442a489d919e22c2437c8cf113920ce4678832800f21bc003482790de209a408c86f10211fde43787f68fdf21bc3f7482591862092407c8c3101d1fd646187f48fdb230c3f648ad91e622b242ec8f310b92266488889890cf244443348ab924e22aa435c92710d5236e47488fa904723a441147f3920a)) (q (ReplayFast.packedGroup 6 0xf401a8c6b19b2110c60d841501ae252a001c1af19a606c46658005000611a41f088830fe6024c4af8039006a31ac06b8c1a92bf06bc0d88ccb035a069c00780211836035c635895b84de032a4a1c0850c2618242408942928f05fc6494943835a06a44a1897b128e02344ad4943835a250c048808b1299250e0d681a912be023c4a14ce3a082132a66fc51920ad322e0f881d5191620fa66bc02f0229333e0d481ab022932c61548160993b1b6c26c4c898d2a1a5c1b38c858b721e7a63bc89311c93186327840a98bb09c41194c598c2e004c3e54c5582560fec61fc8111129308632287a90e61307636c82b682bf0e1c2ec815f032d30567fc8ffd07f21c3c0eb4601803a18025f8c3131a2a1d7438f872721512ef63948d14977715543ad4bb78aa2133c29b4bb58c7a30525d3c36306ba0ada43ec31d10f92e8e42882388cd317741c7872d0f650a9615280fc8cab07dc330865503ad0bfe33482fe9717009c0894b19963204ca0c7c833119a036c0c74b898c5e071a5c3c6d121192da6138910a96c311f464e4b53845e0e141184b3d8c7a1b043594b358b5a16cc26d4b238152028c14e80fa89eb18140bc84f50236045418b9094964318a423f8b1f8d821a5a025c04b20b92c5e0258cb095e7012c69045838096160a274c04b09d122c602588b095d3012c8764615809618521e4c04b07912b3611f822e9593012c11781e703d608fc18783c8957f0c8411947b58f6a2c2a54ac14315292ab603c906891fb20f447e4a1b803a0f7c5a981ba941b0e043d2491989c624623f1c7e307c127fe52c811f141927be49887a4924b2a8457e8141171d23be2c38162917f292c56681471591207e22a87d690370d1411847e591a2240c3308bb70e2d1f8e0d791108e8706c43a147c583ee07523e1c02d0395019e0d8852305ca019a3e0cabf162e048450d47bf907a0f7a3dacb9d02822ad2383c6cf0c4d1be603f911e8d1f009c052465783e619ea329c5790995184604184668c1b00741ee460789c60f7a300c3df16a643da1fac259045d0f1e013817502350f160bf807f02ae207c09543c1867e05a21ddc51b0f690ece81288be82b32ba456c81231425042e3b18af2821313ec26c41078e160fd2082c03d0819038636b862680e3008403840c58e121e8a034c0230211018e1e68626809724940ac8497009618cc3e287c10d2a038423e846913de2ab4031848300d206bc0828c770102031433e410582b2120c03189ef155a0384234804b08fa18cc03487c50f821a5411a81f30df2031633f904511dd01a66678c3f036201f433e867f208a339a025c0e113de0f141e08063124a0f3402586110c0e0eec1d9848100d2335c2108807183901a6031868f01c211a4556892502b2125c3f282590c2218343038601018a020463d8c8918ee01a441f84d281c3012c03189ef020e0f141e08aad043e042c20887070fca1f143e187c10d32445c11488ef0fc61d9432b8653164103160d78159090619f433f80c501c201a48228d1081c31a3c8228d3680d3007480583e1204a012c03189ef020e0f141e08aad043e042c4928159092e0f34208861100d21b9407d83c7037600dc039913116d10316556806302b2120c3f28259107e227c230856501c2134c67c4069803a012c03189ef020e0f141e08aad043e042c4928411204a402c1f086e5037630845b4803700e2041403a4063924a056424b8483020e32144f7808119be06bc062806900c619f2062c92502b2125c0838c85155a33cc4f783c50782087c66f808109061f9412c87c50f8218cc811869508d22c7c3df88a11ff207546108037018901a608380691a091ce600e83e08df306bc33e86fb00023462269c1f303a9042e20887c30f821be432b86531679042610381c8820f012c20881090f8a1f0c4ff404b820e012c0858924809724940ac804b020e18cc1e581090c4e00bc39c86d909a634ca3dfc46308c219fc2b280e11a65043600e8cf6820f1f143e086110c0e041c314810d0d291a3e3e287c10c22181c318868f021b43ac3494107809627bc66f8d05003a01a41ee900b00c606bc46940698f8a1f04234846f0d32092c62a40638cfe4114699404b8fca04243e287c30f821efc30886070ca2018c49289ef020e01a4070881b110e043459184810d26187439887330a0e3fc40258ce71a563444630801d09c611bc1ee904109912c8e0318925079a04244cbc63320e9043640d888700c601a40708925079a27bc32881090c22181c1e283c1132e120431986270d9234dc269810d0095265e32887e502121f143e187c10f7e1a4c5b0861d1a6e1ccc7f8804a9037018c49281070fca04243e287c30f821efc308860d0c0e08a434c868f0d2a18743198733090214141548925079a0f141e083bb0766009c08c800f006e42ba034c925020e181c300858900d2162a031d04500c6206c69b868f11df08d43f2825913de2ab41258ce719f231840f98b4120da075240dc0631a721f9412c873f13de2ab46738cf903e619840ea8655a0ca239a26ac2df05760ad21f2c345110d03060f6902e80971954025406389aa1944308860d124a018c40d863307ca408a031c73902b1012e060804b00c5201e01b87c88cab1f143e187c1100e012c3b18ba3174e195459148078f82201c4778655166a1d9458e48ef8f86) (q (ReplayFast.packedGroup 6 0x110a4f0c02701451a3e0d6868e939f06b40d389cf13b709dc06549d7982e07c464949cf801225340d681a900fa020c83e8c3a938f19143698626937b0efc1e18227006a087a4a5c3f9196902b601380ac8fdf04cc43f886483c30e5c1cc8b1913cd074e30786030c9a193c29d40b18d9e0ad2056c1ad034e02b44e781d301622b6c0f089bd1586076c5688009019630d4057802f188600441df83b907860ec401690b3000606a40d580070f8e222453f40ad83c200bc6218021181a271c0e9894b0fde26f41d883c3077e0ee401690b3004230340088003035206ac0568bf3000e20ec4448a748fdf02c40d689e313d21fbc15489e08fdf008460681d3005e310c0168009002206a40d582bb022e137c4eb87ef07bd275e1d883c3077e0ee485981ad03da07e4629864303ce06d411489da937b06b40d581ed008a01d460641e1835606a450381d3016206ac51381ad137a069c50a8a67144a078451980090c0630e41798c5b143a2edc4eb4a1d835628c42068523188d275e0d580b1144e069c50a81a9022e0aa4515894b8282069c0d4894a8163074c004860f0c0606b40d381ab05be30e44eb8259016207b403a81e9181a19343278c5b0a76311c29189c1008a28c24ebc0090c9207aa058c02d0162008460640ad815a287461a40b1805e310c1d883c3077e0ee485981d30022000c4eb87eb009a02c40dd883b17e628740408c34816300440d581a71872000c0d482bb022e137c1ef8889000e287461a80b100ee252e4a58c3a943b002449f49d7835206ac41b888114e9241e26f811683a700bc6218011077e06b40d383b907860ec40d58c41120e01d4606802d216607c44eb8ac3143a299c8c8918f03a546460d481ab108a20fc41e8a7fa04a29d61ef81bb09be0aec08b4a67801206b40d38a66946706ac0d38a150352058c51981431875299e12c80b3019630d2483c3bf078600b448349c780820efc0d681a9078606ac4e38a07008a299c53a8a7f03b600b410e4a7f835606a450381a714a229fc8c7c11f187129d60d481a714a206b44e38009019629d40598c34a31b1b641978784a3170c5418681e8a2e3108439f83df22e21982825c0292095077616881dca313105403342db84820b6a8c3c57b0999461621b8037081527064e9811f1381460e31490668fef122c3ee46bf88de1fda039c07300da154c25f86148a7b0c2c2a781350d7e03a229cc53d0bfa14e28c0c46b08da23128bfc30f052a076c112474586161d128bec5e5033545ee83889030e3145e636d917920a20ae28bcc6db071a33dc0cc85d909b945de2bd84ca8ab315642a8840c974f1cec39985290eb9094e29b86db174d09361268253079145d62649041a0820f7a8b9c367094d45c641e88e4a2df0a4c1e443db87b61c028b6c5550ea945ae28c84c8a2d305d40b05167861a012a4c0c24304612596225840c929f0e542f281989293137c08c4945929225ac4b28944929326044a480b9129d26060598965130145960bd8116a2c709b41e4516186260f228afc62f0c7e42b28aec41307b9456e271893aa2b3175c3bf87b2a1630e2c85851578bc245561c787b2a2a717841c487b2a2a3174c30a85530aa20fba274c5d309d1453e23783dca29b091431a869a92cb02dc05a8964984f15dc613514b8aee132a8a4c33d045945160048231045e07240e6914306b645128a3c6470d6545161c282950791450e0e683150391450616b8023042e072a89fc42107b931be63784db2273154429d4c61807a318289bc0d7009944a60118207225144d62af875ca26300e4324827b03d51fbe3f7804ca25f00b40e2512b8b661852894c1c906c6072a892c03d081d447e1208230975f008c5d751178e661cec2aa875c9a2334441ee47ef8fde2222876c27103d5432e20a83dca15f155c84a50998e7e31dc3304d378aee34da686c26f00721924686815aa0bb08cc1ae822ea08b099414f822ea05f40541ae902384e208ba80ac249046105de0bb81608423084486c4ff18c921ada69cd10b01f1238e46088e289d3154c2744d3788ce42442664d338d9a03fa695c27103cd348618990c30eba1c7c07f4d1984920cce19982309a23220c45191048d1f092c3474cf98c9e00f467c4d0d83ce341e11783831a0b0c3c4af4cf983ce0c3c119838312f725ec1194cf7871a33ce2ef819a99d317640cd4ce584e219246728c5d19cf0e1c0cd4ce58bc6179435b497b92be08ba427c857109d257e14d835d0791256e18783c892a308ec11749478072256a4a1c1ad035600d4011894280070efc0d681a707720f0c1d881af0362000c49e8ccb199e00240058027127e42cc635895f128a25344a38cac929b069c0d4894b867e05824a1c20700d924fe0d681a712b5000e49e800309f200bc1e583bf07720f0c1d881af19b624fc859800f035e336c0d88ccb0c1e180c0d68039007a00d46358c9319b214d460d851901ae254249fc1af0362332c01783cb035a06a4002861701460e842348039007a31ac6498cd90a322eaa001c3bf035a06a41dc83c3076206bc001893d2166110e013907c8007250c2218245000524f601681a90356426249dcce307c1110e04281ad0352184c304893b127a1204046893e8007110c4a181af19a608d426f800312be06b4237894c888706bc66981b11996183c0d686130072) (ReplayFast.packedGroup 6 0x29ec181911910e527760d381a915620504583499f929625524cdc045060e03ac0b68a9692ab183c1df86c10eb5252e364908c9267180c1d887b30e4246522b5c1650ad62e6a3dac165034e06a43da47e586ea1e8a32bc245045915ae0d381a91611063e0b281a703522dc456c814314f905960d381a902ca063c4438c3a831f15ac0428657031e184c304848107961b644aa418f834e06a40b286570ad6464466083bf07720f0c1d8899b133e188430e86d70da232ec661818f17ce30bc49987e50a36323a3f2c411099222d47fe87e5197a10b44a547e58e7e1f92499c009007a32d428b8ba8831f0efc307856b2322069c0d481651336267c368875907620ee41e186d7197633043af8c01035a067430481ab196614142378933171a2f0c4f88a9f15f628e45e2834b0b8e159c2a7818e93373304307860907960f3c659850508de24cc4cd499f8ad61e240d381a902ca195c8c88cc10c1e0efc0d6899f19861d6432491830c4e32f4319868d0e7e32cc2378b4913e6022c551499f8ad61ea43c549558f121e2c324868b8d162dfa499c3bf07720f0c1d884df09c633ac65d46bd835a06a44ee808d14dd195e2b586570f52464a32bc56b077e0ec436c86bc8ae318f45ee456b834e06a40b281ad0c261824662888718763174657856b07962c344b18955090202344cf456b834e06a40b2856b2332319a2b5c603076227d43d981a7035205944438c3b198a184c0558657126615ac3238cb50936122c5a5456b8ad615c431080ab1802183c30183bf035a067430981ab2306191c3ad8cb50936122c4fb876b16aa2e5451689eb0d42153c4748b9293ef06b40ce81ab16ba27dc51e8bd70d42153c4748bd48caf069c0d48165198a19fc1d883bf07720f0c32b8577197624cc36d8a308caf069c0d48165198a19fc4438c3b00f227d430183b10f66000c32b82590d6e2f0624187d08caf069c0d481650cae423c6564657834e06a40b28cc50cfe27d430183b10f662f0424186af0d82195a5e0c1a7035205944438c3b198a19fc03c80030fa127d60d381a902ca3314119825904e232bc4fa8645161a0efc1dc83c3076219fc2bb8a310da632ea4fac1a7035205941198271195e191412c8cc50cfe27d41e686d5146343fc8c18cad0caf195c65e49f5834e06a40b28cc50cfe08cc13b8c67110e28c461d80030c0606b43098cb50936122c4fa8aa708ce021c80d4b4b835a06a44fa8bd317222a9c3b2808b011a2f445a5869117812d6e0d681a7160227d40598b5aa39f1b0431e86b0a39b19148ca50dd8da614bc26e4bf985221aea586c3bf07720f0c1d883cf239923a614884af11d121b62a78bf883a70f3c31381d309b9129e36782d5056d0ca615b84a709b5063e1b9818f10da0ca23b3c1f321b9042e08587670eca2c32085c10b15d547362bb8cbaa1c3438446251cb8352069c4ac81ab1406150c2a78a590e46297a506c81d026d1fbe2e88a0c83130624257829110f60ea40b7873501861b7c0bf813283130a440c440518522153c185835900a206260c481830fdd01461ac85a9095e0a442a7830b10f6060402851c99326069c57581a907020de404f872516e1470e061854d2381467e30781a7060e0c0c5638ad70dee21f249cc60f077e069c49c892f0f461c243ac86dd0de6470a391c60f0c060efc1d887230eb6467c3ac51c7834e25c40d4836f06ea2b7c8e2c725013d1e560d38141035a27541a5860f077e12843ad8d1523662c2c32886dd0f2a24ac5428b0e8e4b183c30183bf07621c943ad919f1a29470e3ca8b0aa383011c09b4907835206ac48351bf8a3213328dec6f50de6045a8ddc6f7155546e60d381a9029a051c3b38a60a36f06b40d389cd05222bb28dac1a703522bbc0a18a92952b069c0d48a94956b06b40d389cd095e128c57686a315c928160d381a9035628140a18a12956706b40ce81a903562a3c55a8ab31392283c5588323064a1ee41858291095e2a5c47b86ba96132acc0a08b08a36705042d48b0a9433069c0d481ab143205045074bed823e0bf45f68190a363069c0d4876b0eca1ed2578c1a703521d8c54aca9515e146be13583c8a35b0c3417a51aba32e22541fb432d865a0ada8d4c32b046125962598964a34f188c80051a59042054a5bdc41316f5468e00c801d08e146862d8817aa33f2ed43d9519d86321bdc3ae40fd853a03f28cdc07f000d466613b8232a32f06c40034b5181062d42259c40d0966103a8cac6c901fd464e368878aa177461c2bd90baa3231b2c3cd8788a31f234441b51518c7613e444b5113885e443a865c017219541f6454846692b70cfc01682d105620adc30e89f90462072c149838b0482256a836c33f046117962f287b2896f138c5d643ef8b5a0fbc25b9150a0c309cc13383c888f700ac23d5041856e0c3415c4d058c6a451263dc383039a34148964b198856437a56dc3dd089e0fda1f7c3cb07dd2b4619c82f105712afe00f900094ff00ec0664a758c8210b4316867694cf104420347cd8f9a22d2519c1ad034e251a518ca3100f201fc61d4a31986a01ec6334a2b8f52440a513c259157d02b630486130c06183c63d8085003e112c60984210159289601b9060943b138c8209112942b145c28c8ca6940f00048ad49e98da642a24f1d06d0371273e4e7808100fa30d4221c1ad0352))))) (q (q (q (ReplayFast.packedGroup 6 0x1a944ee84af02de22fc3488afd011a169c0b888f50e6a2334073848d0d5a2c020b8c1ad034e27542578bf882df12bc045823910a6214439a88ed01d612ac02080450ca245fc563416d835a069c0b28051028227540d487bd0f72277458586850d0e2bf4053808d17f904460d681a702ca01440a089d505060a4456989dd0d4a06b40d3816500a205044ea829113ba06a414488bf0d122bf434391b30f6a0d2c0858485125a04440b9413f834e0594028814112e20d2c50c819d03520ee4304813f0bd217b42a185490a9e15345828b030ad62bd4391919f013e2a5c49c875f23621bcc3cf413f834e0594028814112e228640d4813f05fa0c2c1818adf0ad62b5c392809f02a21ed48d991b1090a24b4491893102da172c582872912aa1e544ee416d835a069c0b28051028227540ce88cd095e1e8c4ee870912a9054630783b90c12128437a91930f3d04fe0d681a702ca01440a089d506962864307819d0352184c3ed8a9710e60ea4542892f210a030c8e18af5027e05b40a8887b2366169c2d18925026e2c0c342804107c627742258651145905460b280510282069c0d689d50696179c35d89dd02a21ed43cb810b0d461a942fb8b0082a306b40d3816500a205044ea81a90d0e054445f416d833a01441a58873027e1f6c5428831035a069c0b2814113aa06a4073808b011a22fc492868917f2277209fc1ad034e0594028814113aa0d2c0d484a9095e24944ee8689117e022c5d1405182ca06b40d3819d035206ac4c98aeb145e27b409f817103c215ac3dd854f00a218c48c889f3013e0e040c48b9902da2e4434f870682db06740b281a715d606b44f681ab145e07842b587bb0a9e05c409f81a900a218c44c9919113e6027c1c08189173217440d084a3016a05b41448b430d0e1ed42d488cd125a1e620b6c7db10f620c40b780e680a306ac51781e10ad6153c3dd8171027e06b44f681a715d6264c0b2819d03520ee4304816d1732014414884af03122e741c0818503020df41bc879f013e14f45ab818f0ee601040228047163a2e0c17f917e82db069c5758165035205b41c0837d013e1a945ab416d83c215ac3dd8171034204fc0d689ed033a06a40b68a97105a24bc5a1808b18ae029c34287b50b521e620b6c1ab145e07842b5854f0f76068409f81ad13da069c5758165033a06a4144828316862d5c0b686890d4a1ed45c7809f0b521e6425485d121f907860b881a1027e06b44f681ab145e059430783bf033a47240f08c070eba19445168b99118619ac58e8075008a30b20f0c165239205c40d0813f035a27b40d58a2f034e2bac4c9819d035218c48c889f3013e1edc0f08b990522062454b85ed0a9224bc5cb87990de62e720f0c6311326267a0b8c1a1027e06b44f681ab145e069c575899302ca06740d483a505fa0c2c181818f0ad62d8c392809f0ba2078437a86f70f6a2e5c2d485490f3205c4496808b011a23345a18925095e1a245cc41e1835628bc185856b05fa063c4c9860f17e106860d58a2f1326183c36e81a105fa0c2c0c78bf10ad506860d689ed03422d0c144813f035628bc0b2819d03c217cc2f6854f02a215ac08891c9075107861dc86090dba07845ce879f035a27b40d08b4301160a240d58a2f1326059430781a70352184c2a58b830de217bc2d385a30aea24945cb8041008a0f8c58e844b0a0a1b5c17f46f1835a27b40d58a2f03422d0c2a58b8301160a2436e813f034e2bac0b2860f033a0544487882b0222011443f8b1d026621f40c0856b0f760ea20f0c1ad13da06845a1808b051206ac51781a715d605942d486f10ad6153c18588cf03020782378c6dd035a27b40d08b4305121bc45cc87b9027e06ac51781650c1e0efc0ce875d2392230c3358b1d17060c1c8e183a883431b7409f81ad13da06ac51781a715d6059430783bf02da1ed43dc85a9105a0e8c1468291163a2e6446186890ad62e3c2a784a9011a279c0d0882b030621fc099482d82da1ed40d689ed034e2bac3788b990d122e3c254808d105a20c407380b3016a2d5c3538b90905b06b44f6816d0f6a1bc45cc8689171e04fc41681728de316a43dc813f035a27b40d58a2f034e2bac4c981650c1e0efc0ce81a900a212bc2b5875d2392194458788f511ee2a1439a8a9713360bf458e818f10fa1c945c1809f0a9a1744463416d827e06b44f686870d222e645c7808d0b4e05b441689e682db06b44f684af05222cfa09fc165034e2bac09f81ad13da06ac5178993077e0ee430483c3073a0e7c1aa816d06a20d645a18b63173a1a1c5cc8a390082011402386f1163a2e0c36e81bf0f3e089c36c82fe947306b44f684af035628bc30780eb0aea1cd42a4854f11ea2e5c2b584ab0ca24672378cb4316c606b44f681ab145e264c00183bf07860104022804700862c745c19069037e20ec11381b705fe1bc46704a318f3212a487e4a2d852212bc84149f7835206b44e48a8f02ca0a241488a6f0d0e27724f9c6030762252c3d949338d0a2bc23c8c16513ea464436e81a7035206ac4ae8933013e46f40d381a9149e0e042e38a9515e2166c4f9879093eb464436e8165034e06a40a3814d12b224cc04f876b0b8a0dd44f88a61069a1e4c4f9c9ef124527c60d581a9237927ae0d381a902ca46444b18933013e296c1b98a190dba067419191b10dea) (ReplayFast.packedGroup 6 0x1d62062c0510c1e0efc0d480c515261e4446140c580a2059430783bf034e06a40a68a5f13ea230a028c1650c1e0efc0d681a900a2258c54789c9018a0a24146829114de29a44ee868301ba15ac461866d12961d6a06ec051018a05940d48a8f035a272414889dd01ba27dc3da828914de1a2455085a509521a0c1468a69050629dc1d183a7034e296c0d58a0f12c60efc0ce83b10a9e04cc09a811f0242060c5418aaf119a076c49682f5088229ec155872f0c4d04ce02880c513ee1ed40d481ad13920a245378165151e0a444ee868915421694254839f074e069c52d819d102a21fc26888c50f2e173c09f8aa681bf05fc0c38b6d026903760d481ad13920a34534828314ee0a2453781ab141e0efc1e18041008e037c06e8a990cde089c112825504f630d2062c1a70352014452d81ab141e06b44e48a8f02ca03140b6817f016602d453b8aa70d5a05bc1ce834714f605442b5854f026606a4028816d034e296c0d689c9016629dc05a8aa70d5a2a3c0b2809f0292061c1b989ef102505be0d381a902ca0144062816d14b606b44e480b314ee02d455386ad013e1edc0a4818702fe2a3c1b981ab141e183c1df819d02e606142b5816f10e22194498887f0f4604d438485490eb21bcc55541858a9e0c2c43a4173829206a402881a714b606b44e4816d016629dc0b28187018a2a3c1b981ab141e258c1df819d07860104022804714d22a640c2856b0f760c2c438893103121e9404f87730d560bfc87f8226829306a40d680511392069c52d816d02ca05fc0628a8f02920dcc0d58a0f12c6000c0ce83b90c121d7c191879f0c6227cc04f87b70ed227ac2b5854f0616219443f81d3026905b6062816d035201445478165034e296c0a483730356283c0d689c912c6000c0ce83b90c1205cc3af83230f3e18c44f9809f0f6e1da44f5856b06161f6c41880e903a7010c3eb4173835201445478165034e296c0a481ab141e06b44e4800302e60104022804314d241a441d81d306920d1c53781b914f62af40df815b18d5074e0d581a900a2283c06281ad139205cc0228a69008e2a640c2856b06161eec54781a714b601041b989630c1e0efc0ce8613078621c4498818903221dcc17f8449044a089c32790fe83231b643c541898352014454781a714b60dcc4b18165077218243cf863113e6027c2e887a4830b06ac0d4860f237a21f20b9c0c502da06a40288a8f034e296c1b981ad1392183c1df819d01d21cd40b981850ad61d640b784a1232229ec6048347075106160d481ad00a227240b680e90e6a031454781a714b60dcc0d58a0f0c1e180c1df819d07621eec185853d0752047c0908349068e2a0c5578a6f14f60bd429b868d0556074a0b9c1a9035a01444e4816d01d21ffc4988735151e069c52d83730356283c0b2870902e615ac29e811f0242060c5418aaf0f461cb404f4173818a06a40288a8f034e296c1b98963033a05bc0c283a906920d1c5378a7b0d1a054438d8172830b06a40288a8f12c605940d387bd0f6e30244ee809f0ee61a040b9c7210c4d05be0d581a900a2283c4b182fd06062a0c53d872502a103160b681a900a22a3c0b281a714b605241b981ad13921ed40b785e70b4a16844928aab02e6061404f87870312078407487ff032224c406241e1835606a450781ad1392000c0238043153231940d0c3e31a1d06460b781730352014454787b5069a1ee40d38a5b06e606ac507860f077e0674400873509a20ea43c9830b0dba1d642b54189830a1e1c0d381a902ca05bc0b9805114b605fc65541858352069c0288a5b035a27240c28aa7031202cc3568a76831301440d48185154e1ed40b785a11556069c0b285a5124a179c547834d0f7205b452d83730356283c0d689c912c606745f68a830e4a15ac18587db075220c441980e903220104023812115322abc1fe8af8830b06a402887b502de168455581a702ca169449285e7151e0d343dc816d14b60dcc0d58a0f035a27244b1819d016a2fb454187250ad60c2c3ed883101d2039c023808515762a620b9c7b5034e06a40288a5b035a2724547896302ca180c1d8875f0eca1e3c09f809f154e1ecc05a8645232a321c0b8c27701a105be0d48051151e1ed41a687b902da069c52d83730356283c0d689c912c605940ce816f0eca027c09f8aa7016a173c5f6886d15061c942b5413f8ebe180c1d881a7035205943da8051151e1d9404f87b30c8a258c30783bf027e4654559875d0e36460a0b7c1a900a22a3c1a687b902da069c52d83730356283c4b181650c1e0efc0ce8797124624b44978931152e0bf41858303150615ac53d8725013e17443d188cd0e1215248dd875882db06a40288a8f034e296c1b981ab141e06b44e4896302ca183c0ce85f50bde12a425784a3124a277455386890d0a1ed4538813f0f2e24bc54b830705fa0c2c5348a830ad619b434f8d20827f05940d381a90eca0446351809e80a305940d3805114320504088816d027e0e6419291c70ad6153c0b787b523661214494887f026e05940288141034e06b44ea8a19022205b409f8399064a05bc8d987b5090a24b48e18af512562a141b88ad306de2b7c0208045158e45fc328866f161e27720b7c16500a228640a0811102da04fc8e3856b0a9e069c0d48375013e0dc4569836f15be06b44ea834b033a)) (q (ReplayFast.packedGroup 6 0x27140b28051140a03740238a87008a29940d38a4f018a18c48c8895d13e6027c1c085c70186153c3dd819d05220a0c0718a9114e621dc33781df022103760d381a902ca0314318919112ba27cc04f8051149e171c0d689c50dba030c502830b0a9e1eec0ce80dd01d62a4406f839f051229ac3448687151228c454a40df8352067450281ad138a069c52785c701d62a441c080df095205244998a8881d70a4425780de81bb0594062919100a215b42b480e51a5103160d681a900a205940628143138a052c50283b90c1203742cd85990b2e15a454a8a8d0f3e03ac022813314c903ae0b28051018a050c0d481ad138a03ac54884af0522030c502830b0a9e04dc0bf8135167e2062099c1a9151225740d689c50006011c0218133150e319417f83e30dae340a09bc1ad035227142578291038504ce0d681a9138a183c3098041008e428c54340dd835a06a40288165018a050c4e280eb1522171c0618a050a9e1eec06e411180a205940618a0506160efc1e18041044a45fc0e7818f023e0b9a075c1ad035201440b280c5028627142e380c3140a0c2c2a787bb034e06740a8811114ca04cc2fc88c7119a1f9c40e88ad125a04dc535828901d62a24342814f152a29c43b1887b013e0df43528a72826f05440d681a9138a2814185854f077e0f0c3438a95088229e40df81370082011c113866f150d03ae0d681a9138a183c3098289011e03ac2388041008e0f44543866f0895053e0a881a90d121a145388797152904ce0288165018a050c0d481ad138a030c502830b0f76069c25484a315122a2c3448a6b0d460a2404f838102660522088c16500a2050c0a881ad035227142e380c3140a0c2c2a787bb034e06740a784a909462a245458685152a05643b1811082b3050c0d481ad138a067450285c702a2053c2548a890d0a2a543448a71008a0a340a48797030224a443f813482a306a42cd8599152a1a14544414f808a0a3406fc0df0bf21f9c0744149835a06a44e2819d0bde12a454486890d0a29c454a8a97125e1e5a09fc689117e0d54045890e818b069c0d689cd02ca06a406291b705120a0c45f8acf0d122b8c25486a5027d031602881a70352293c2ce81ad139a030c0b28a0506161eec0ce80c5013e04cc09f84a9095e128c5718aed15ca1a2434286a7117e2a5456783550f2e0dfc83f413f82ca01440d381a9013e04cc2e28a4f0b3a030c502854f0f7606741dc8609119a24b42428a9503221e7a099c3b90c121d7c3cf8af0825f069c0d689cd033a1944337812e8217011c25690e0818b01440d381a9149e16740d689cd01860594502830b0a9e1eec0ce80c502161944360812f91e22bb2085c1a7035a2734307819d0c26037457686a3156a1a9457288770bf22b3c457881d141a02dc24791c100820fcc2248ae081bb067447440c582ca15cc02840c380a2059430783bf035a069c0ce81a90356030c0a1859d028e2734509896915de0374085887d0eba230c5708651018a2bb42a687bd161e23d48e188cd05fa17148e2818e821701440b280c30286069c0a38aef12d216740d486dd0c6246444f989f1013e2a542e28af106b21e64491893102160e6c3d2410b8dba030c0b28051028e050c0d38aef13e22a541ac859d0f3224ac5428923126206a4318919112d227cc04f8af10b8a03740d689cd0c1e0efc08583990f461c243ad86510cda03142558aec82171b74061816500a2051c0a181a715de27c454a83590b3a1e64497892d035218c48c8896913e6027c3db80dd033a2a5c085837b031d042e0d389690356284c0d689cd0c1e0efc8e18ae10ce21d6c3938d2081bb01440b280c30286069c0a38aef0356284c0d689cd0b3a2b04183804501ba1b744f88a9506b21e64494887f10c617c457386f705862b5206ec16500a2030c0a381ab034e050c50981ad139a01141468aef12d2183c1df81a90eb21d7431f80c501ba03ac045808d117e2b8c34890a9152a1c6c38f871d0da2042c0ac8caa81bb069c0d689cd077e183c3ae80c50ca206ac5098045051a0c1c401873510fe23d42558aed0cd604fc57040c5895e12b4576866b15c1030e02881650c1e0efc0d681a902661e443ae80c501ba28144e280c3025e12bc2568a910cd62a1a097c1ad035227145328045051a052407440c3835a06a44e28a65008a0c1c0d38a4f077e183c3ae865102fe053c5488b0f11ea030c097414f835a06ac3358075182d05260d681a9138a2994022828d060e0efc307875d0ca2200c39a887f11ea12ac548866b150e04fe2a6813681bb0efc30780510f221d7432880dd0e1205940d381a9029a256409f8a4902921b0452e4149834e06ac0d4816500a2053450181ad1386011458788eb11ea24c40a491cb013e1dac3f2414981860c1c09b40c582ca014409983bf0c1e1e443ae8651034e06a4062887d029e05344ac8148829f000c0d681a7033a06a450289c5149e2a44543814b0b8e1ef414884af161e153402388f50e6a21bc46680eb084e16642cb801b209d05261df860f00a21e443ae865102ca000c0d681a7033a06a40d5814f029a270c5018a5d14a21ef414884af161e153402388f5150a1cd443780eb084e006c0038889027e231c2cc8d16827f01440b281a7035217142e0809f0e462962099c1a7035246d40a68a5e81bb014430783bf0f22) (q (ReplayFast.packedGroup 6 0x17042e284df0ad2109a2e2c61d0b863a7464184408b87007420984d3102e0f7a2e0c61d18d6110473745a99cfa31cc2d3c61d07fe11022d1c2350585109e15a842721ad16868cb86fa8b3311242cc459d88a6115c1f145998b323a047398ead036219fc37d90650c52442c752859b84b2134a2ccc4e30b2206bc00e8629110e442c12c8597003a138c19f85990cfe39547338ea90a3215e42098a1c8b3306bc813867b207607cc75491771cc1165e7428e7f0cfe164e20991088b23138c7348e770ae706c42b6c5770cfe40f22b5c1f30826286a2b4c1ab0352045a2a5c2df0e6d152623487388a7b10540f88a1a8667091c1994505890613d612c86b689db42542b08557081112ae089909b023512860b58235015112167518c8d088111261a088868883056415a8427866a0cac17683c887ff08f41f7c269045d0f8e45c84ca84ff0204493409f84fe027a1d4c01722e10e9e03e86be874b192c5d343a381021fda1b7c03b18dd04fe31a813e80a30dbc028439f803a1f8a056c02b01590e6e1e583ee873318e463d4397804e13d21cac02f162d0dee0d78bf286f302045d5412f8c7a04ba1bac6cd1901041e148810686b3004c5bc432980f23162192ccf9213d0c2e1328950860f00e440443038c6e00bc28190de84471b6c26e422184460ef411042ff848a3412161c027166d0aae3698ad0854b343489842558ba62eda11cc6d1211108963688c20840709c47f841e18c92414a0efc6db2139074e3238d00838718d44c641a18ab646720c8c64f2249063e320918483130e542f24187872a45f2082c64f020906162af887c830715545de417389820a920b7c63316c105b61c4915882cb1b6c15c41598db60ada0a8c413029f3054330414d89c6052680c85171741051e2b2850709b904fe12281c7039a008c117917f056904de00b842107bd04d60d8841303ae21147fc8893107a41c41fb844f07b104ce0f481eb040a080c8b1412f8d8219d2088c4130c19042e1959060820f12bc073878117f103ae2c985fb0b21038e29183f881bf1b3c38140dd8b5e1e7a062c3610ef21e7a061c1a3060621ca04fc261109e08e2028c34705f21f6a021c1a7035205940288043028e0534062809f01be030c2f385eb0b86295406e8a61069a1e5c4958a85035206b40d389c30d462fe452e40dd834e06a40b280c5013e0144021814d028e037c06185c314aa1aa44ac80dd0ee6189c346823081bb0ee430480dc81bf069c0d48147029a25641dc86090ebe46e406ec79f0c6227ca061c1a703520594062809f01860144021814703560534501854f035a270c3dd819d01be0e5c1b88a4d01c603745308797125a233425786a514b9037606187bb02ca01440218147029a069c0d581a91406153c06f8397018a027c1b88a4d01c6037442a839b035a270c0ce810714a6042c07588be8217023c11c41078d2208c2071c1a7035225641dc86090b3616642cb8a6114a6295c355868b0a8e1e7a06fc1a70352059406180510086051c0d5814d1406153c0d689c30f76037c47b80e3117e0d2414480dd0bde166c2cc8a6114a61a1435d8a5c81bb24bc0d3819d035217e43cb80dd14c1038e0d481ad034e270c0ce80e30bf212a42578a530d122972071c1a70352041a06fc0c302ca01440218147034e06ac0d4814d14060c2c0d689c30f76067407188bf01be041e2cd859914c21a4452940df82ca06a40d38051008605340ce80c30f76051c0d689c30356280c18580e3117e153c06f8a6101d71a1c4748a5c81c70d241448a9681bf030c0b280510086051c0d381ab03520534501830b0a9e06b44e187bb033a0d343cb8a97125a0a4414488cd14ba22fc254868914a50316061816500a2010c0a381a7035606a40a68a030616153c0d689c30f7606743b585c506ea0314530859b069a1e5c496892f119a2a5c25484af0512294c52e8689117d0316021837500a217143b580c302ca051c0d381ab03520534501830b035a270c3dd819d018a166452986850d22297445f82910692405a062c16500a2010c0a3814d01ba0dd42e2876b0f42030c0d381ab0352280c2a787bb033a0ee443b89310f461c243858a59018a183c301853681bb06a40d681a7138612a42578a530d0a2972062c6db0f160ca2021c0c30f7601440b281ad034e06740d48a050a9e0c2c0628631232203740a1859d139a25a44f9809f0b8a042c02881a7035205940628631232203740a1896913e6027c2e281ad139a167436e80c3140a153c3dd8003033a2b8402184a9119a15f42bc844d08a624546948ae50e8a1b34083862707fe3472021c05102ca03740a181a703520314318919112d227cc04f85c5035a27340a2859d0dba030c502830b0a9e1eec5718043027e069c0d689cd033a2bb425790e08087069c5718ae1035a27342a787bb0006183c3098041008a010c560906918ca04bc071844b121a0f8c86684ed15cd0376062919102ca01445028003035a069c0d489c5149e052c06e804700862a1c06f85990b2e15b45448c6503422a3206fc05102ca069c0d48a4f000606b44e28a0501ba010c0a59069008e01140628631232225744f9809f0702171c36e80c30616153c3dd819d01be038c48a8917119a2a5c25484af15122a44344868514e1038e472830b0a9e1eec0ce874911d2197a06fc1a9035a) (ReplayFast.packedGroup 6 0x18742138505035e007404f812903de0b8c09a854d0bca1414094861d084e06bc00e809f03de0b8c09a854d09be0af426c84db0a56009c1e3811b02f2163c3af8440857b187426c85070bd619fc31485e7057917ae17281af0df618a42e145e783e610922a6c4df003a06bc2a68e9f078e398c728851b0b47147445e88f88a9b137c00e81af09c60f1c72f8e4d01061f2c7fc85c117dd04d626f861d1d2e138c09a8e9285c7241c26f861d0c363a0473d84e31cfa009c26c811b09b614ac29281790c2a124436186af02da221a0f7c4df1d56138c750802709b2026c08d8507025a05d47298e65010626d45cf4129813e141421381ef025215342d182e30bcb394431481af05ca170c37d867f0bee3ab2171c4270a0a027c0f781290a9a168c2f282e30cfe11062fb8e5485c718a40d7861d204e0b8c46085070882393a2f2c01d035e0b9431485c31112239c47f86fb0e7219fc23482bd03e61cfc0eb865d0dce20fc35c878d204a348a2e1d06503ae07c40f98d5f003e00dc82f45a39d0218a473f85a30cfe17dc74245a38e7e00740d7861d204e1864460883d0be6141c59c82b48a9b3a0c3148ea703e6153433f85f71d5d153600e81af073e1bec23490470a3a06e42d18e648a3b020c003412982521474283854d0b860b8a2a6c5070a360b8c33f854c8b5307cc824454d8892395228ec1290a0e3a84171867f1d5e221c1258685068a2214732903b0ca50b8e0d78619107a092c3424129835e0b8c28e81291d3e2c9433f84491d5904a609486291d3a07cc2128e4c825304a43148e4f03e61cfc26488b51166234480588cb0cba1ce4373824b0d7211a43c686988a3b3a0473e84c90c3a22d448186291cfe11064da88d885c73a840d785e7164907be73d8e9905c63a4c72582e503de19fc2fb8e9a884b0b940eb902d11b10b8e3148e95221609642f542618c3609820f7c1af0df641940eb81f303dd098621a86650c2a175c35741ef8c523a52094c01d05ca132445a88b310163fe4481900b180604a45f781d711b21ce41ef837d0a9a07c40f784a504c2109444c885a813f1414213809f05c6147422085a8890b0074242444189be187422085070a461364726444189be0fcc30e81350882170e33f84491d4511062208e4c8b530fcc26f861d026a3a8228ec01d09c6121631485a91d490b8e26f83f30c3a3a042718e7d026b009c24284d8813f007428e86290bca19bc04f8ea503e6104c1ef888111a2054204fc6290bea04d433f809f057b17dc75441359d3a027e0f984130ad6170c3008135057a0b8c04f45f5803a06bc838839f11a219d42fa85231c9d1796314866f0a2e179c2f2467583e6104c824466f8c3a3a9c0f989b5026917e661583de8bef0d040ac45f58df6186444983fb08a2465a2f7c3df04020fe22f3c01d035e13242ce88b320161ce22f2c517035e409c30c839f2076224c263844d07f5173e0f88b5f03aa169e11a83f48a3b007430e8e831d0218a473f84130e7e0f7c4408903056a0b7c38b85231c8d1416213861d0c3639a473a8e7318d61414736851d09be138c737906b004e141c292852b0232046c26d8e45025a16c41728615092204a4406880f108624245b5451d9cda39cc30f86291ce21cfc2e786291ce214340d890270c32230441e85f50a0e1c5c1728e448a0b18741f981f509be138c737906b004e12120face750c5239c439f84131cd231a4636850507b211ac23681f50a1b19fc2248e7683eb104c0d8907116f6234428e850d02a2196c46381f5167d141673a88811ffa038c722414d88260532242c11909b6155c2e9853a88830b940d8861b0c321bec8bd889320ca1e841fd850517dd109e30e84270b4e179c2fb85ef0c5218741ff888722160964220848509be179474e45ef89be17ba2fbc5e70bee17e2335c5ab0c2917de31483ff110e442c125844104ea09641ff85f7090b07cc30e867b068219fc24245f787fe06bc74e8c830a5e17dc342866b1d51110630e8e9318fa11022fcc5e7003a18a473d8e7d1cfe14bc2f9883d18e606bc1ff910b04ea17dc2fc8e848cdb00740d7839f103e40f22f5c1f3003a06bc269867b108a167441e87388bcf18a430e83ff110e442c125825904ea17ac26f80270bcd17ae336866f003a06bc30e86750d0a17a41a085ea8d0b0ffc00e861b0e720f7c2348411081a10240048037092203ec05246758c3a141c0d784c9116a22f47fc84d30bd2001c0418e608cdf0ffc0d78c7d0cde141c2fb856d1d3519be0d78b250cfe0d0474d466d87fe00746398e7b1cfe19b42fb8e850aee338c2f9c61b026e0f7c2f98d568cdb007430e861b0a0e132445b88b31146402c09b83df1aae104401b840b0bd20d042418e59100a3a122e2c84103a9169e7348e730b8a39bc63585a68cd720f42fcc67f0c3117de11c833322c208922fac61b026e0f7c6aa85f38822443a2e2c4e30362221c2e2903d0cfe0d0473b45f1806e10dc20645ef9cf6179473e45ed8af2020c80e445588aa132a2f5c8852076222400384cb010615dc73345e9867e0ada2f3c11b056a435c1768ae88bcb14bc26c45cf802e171e4038d548b8b18742b285770af239dc72b87a9068a1e2a2d4c1f3082616a42e0c259221516a633d81d5108a1666449883d15b515a60dd86e30cc1109e2cc85a90c5218741ff910b04b2)))) (q (q (ReplayFast.packedGroup 6 0x2d9a103c57d08c901a689490e3040e01a40f481cb05260e2c8c583c88fab05fc3ea490f927e09bc192490d8e0a1bf418c8bba91ef20f44538b2907b923d604f8dc291e306c482748ed8036380a474c6a90e6d236e00b842118c922fe00e88be919f18c471948cd8c5238a2463c6310c523a92461c6310c523f4222ac001107a22ec22a83e088ff11fc1f048bf835e1f5a45cc2eb079122be0d881af1e9522b64118156913322ec48448859fee0f7a441c51b164921f60a584cc8fdf24dc3f744418106110243dc0830916466c83e487786261d7243ac1f31a3d21be28c89188e37122c4dd88f288b714643eb8619112622ec38d845b099921b619e823290ab18c47c348539d0218dc73c484f88b213323c7c6330f1d20e61908c5c9067120c0694831891601da416c48b16a120ae31a86310c523dd240fc6310c523e7a40ec4130891206613b910a902b18c43148fdc8f6318a43d847d98fb21122405c4e30ca51fd63fa883a8f9b18d43e647a382fe1e8a404c6310c5238da401c5e3032d20063198e1c8fe718a43188f3c812b1fcc04a47ff83e6278c26947f789c645aa3f3c07b000d1f960bf812a8fc714642718ba108911f363198dfe8f6b18cc6ee47b18c623be23d7c6291c251e963fc80ba8f47148c0954799a22245723cac1f10f2743d40dd476b882a1daa3c8c73d0cc11e3e31886291f791e1e0f9883b108a169e0dc85a709a51e060f5830f03cd02e605c8ff48ef703b405043f5857606ea05ec3f501791dd628c905508911dce49f861b04de26e41838d0702b51dae61590ca8ed33ff480c476383ce07ac18782268ad307e42b4410d884207e408645a38a32168a3a4c41507ed1d161a0823087c715e404183e28e5f1464394c57920ad1c9e2098c2b02211c860f981f91b351c6e28c83fa8deb09dc11746858a321f348b545f5890617e22e3d04d026d170e1c8819688ff4024441447787be0804224c51907f107d612391a8825308f411840ad879243943078534813f027c0fa80ad025110162ea90b8815b00f405642e38a0e0642056c6290c36462c30f82e3015a003a171c5f5110d04a60fa809f0576187431482e30892137c26c85070a5e14943aa85c7003a101409481af0c3a136429784db0c52320c7538e4f05ca170c37d867f1d522bcc125847708fd10163148e811cfe3a0c39f80271cfe187c391800f0442355c20281f908422c9a2e3c61f1cd239cc7388e751c8a10940fb85c68893027c0fa82e305761d142248723003a06bc3148727143606ec41d8839204a20f446d88d30dea10846b08bad04961a142978d628deb18a437a4449835e18a415d844885c7027c0fa862905761d24171871b003a1ca40f981bb106e1fac46886290e521c8c39084210e5d1d2604f81f50c520aec3a28749003a06bc31482bb0e461c9c50d882f037620ec812883d1176234c229876308423574263824b0a0e1a123b1c62909963a723a4c1af08933a0473f850511a619fc2248e848e8b07d43148e691ce21d143918d548e8b005c0fb8421026e22043f588d10e5f0134083865e8e533a742718ea48e4f07cc0f88d5e8e4b05d408a47238c3e201a390cd5d09c6358238fc61d066a0ae41c582328e373a042718e7c83eb2da40fa46a986321d72337c699088e0292336c317215d179621081f91435165e0d481ad014115ae0b581548a7b1fb441d450d841e0792282c01d0bc9121617981e484af0d8c1ad823083eb027c24281f509be112430e84d909b6174c125888706b603745d98b350b621a6405480a7003e111a094c1f3037604a441b41f5813e0aec0fa8e6d1cf63a5c0d7801d0c523a540f98a1b105e06ec2108469107240946ad88db11a6007c5d686e90cfe3a6439e8e9b0a0a092c44383ff061a2ba405441f5890a027c15d81f50c52165c2b5853d1abe1bd400e81af073e234c2349025037a08d40d786fb003e0074054851d02ea39820fac09f1cd239cc0d881f50a1a18a4738841318d60aec30e861b11a62dec80588cb0a0e0f6437484d909ba19bc234873d0e621cdc11287b1061a42e412b82c28b230b2c1e44485813e0aec2c882e30d5206bc00e8629090a138c73e8e9d03e6104c0dd8837107640947fe883d15b6234a242c4851d01141630e861b0a09164604f82bb0c5216447368e7b1d263a540d7801d03e620bc0dd883b204a22ec46984530995164631482bb0b2219b473e856b1d3919b631482bb0b2e15ac33686f58cfe11247544597803a06bc22485968b2339cc73784490b211bce1c5804a8de3447439c447f8c36124436186af0eea1a620bcc02708fe05e405446bf912a222456d46ad912a0fe2354ce9709c63a4a353c61d0c361a9a352c77b0d491a9e292855909b102b60568c828d4b0d843cf469f83f20ea22fac3350be91a2e3d487828d03187430d86af0d021e0a33ac61b0d8a09ac359466f8c52187c30e861b0bfa1ebc39d8d210e61199620985230bdd19660d581a902251806258840a8beb0cac8d7860084af095c2fa4601865608bc2fac23d079117ce1388324813f2da404f45eb8642221a2f2d0252016232c0dd83df0cb21ba22a6c2710f4d14163d48732888315e42324427835e1bec00e851c85c739cc2718e6e83df06bc37d904703dd0af62cd910a83df07c45af85a70cf504d628b8b248253442c7fc859a813f) (q (ReplayFast.packedGroup 6 0x6c40288953051225f4029805d04da39a406c824b1bf901760288953051a25dc022828912fa08a4029805d016e000c0d781b111620f2412382b103b639a406c8dfc80bb0c54032405380a2254c144824512f9014605b894100a226b4145828f12fa25dc02e81c1048603d4029800e80bb0114114800300ba076c13688b1056101760228229016e017410e8abd00cb0c3c158405d9282014c02e800e80a302dc26080f9110e111c05b8045000606bc0d8833f06560cd41149051079225f44b7828712ee0194187820d042e255c4c4811f1d8501164c18045050a0a0c4d6819b12a501164c181ff016e000c0d781b101ce254c14d896f0166096c42d884910ce0144195833507920bdc0d28989061e0c444bb8957008a07ea0d2c2f703620b9c1748125023e1c244d28957063e26bc38689b30bba29da0c3c5bd221605ea028c983036207fc0738953053625bc059825b10b221ac42b83c1034a02dc0018991030e2584115834913621ee41a6887105ee01441e4422b86d208aa028c98303fe0a6c4b781b101ce254c059825b10b221ac4c8818712c2217442b83c1034a0eac184898913220d244d887b9069a0144438898505fa04044ab43498b7a221c0bd4309930607fc0738953053625bc05981af03620bbc32b8e68853708dc119425d875a065211bc33f20a107fe1bf837106fa26cc4c8896f067e253a073c9830362039c12e419b816e25aa073c85711d602dc0738d38830f05041a5832681cf127426086bb135902de1d7827d076e09a405b8953053a2a0c073819512dd039e541898303620df412e910b12fa06bc42c885101ce25841aa823681cf25f40d7817b0b7a26c41ab8236816f09a44c183b704fa06c405b897705360a8c4be8a83135a039c4b780b306fa096c42f87350dbe0214045808f12c226742dd817a816f09a41d781ff032a066c0c38a83136608f405b41ff877a16fc0f68269130609f40d781b112de02cc1be825b10be216c39a8849069239a46aa80e903fe07ec86c84ad0ca20c243268995162226ba2dfc0450bf6255a1a4c269130606c413e896f01660df412d8857034a08ec4be830b18ea391c1a48989023e0bec4ab85bf10e10d264be8269130606c413e896f01660df412d885703da069406a8c7506920aa44c2834f060221c21a4c97d04d2260c4b7837d078226441a4895312ee06940d781b10b9a261416884a28bf7010402485611329173613e81af060243022dfc34f06aa261408089608947278c734848f82fe3b0a073c3af032902de1db85fb0b7e178c2ef89a304462694542817b12c202dc1348982816f128c13e81af036202dc1bf825d10be217439a889d126a039c24785cd0116145c4be823b1cdd2a1613489f895070cfc1154a7d8daa4232531c63d14bd25ae2608d3891730cd41958003208a22e451947df835e06c44f18e691d8605fc4a2896b088e00dc24588ae8d471a8c3d08341064206bc0d88617045e29f453b816d0312177406980d114c6088c019817304863d547a98f4d16de15e43ef4a7d866a0cac001822f053e0f2453dc6d514f30bb416582b494ef0cd41a087b287330e6415b49f78d9a136a349c62913ed164e00e81af0b250dae31486c10d2e1a4c1b585b50f3d29ce20d90a689d313a486f4a7197021c0a537c07d08de1192274c3f109d2136a535d0df07da15448954a6988262b6a532c57b1159298612c89f894bf18ac3834a5d846a41b252dc2dd2259295e20a81f11401027e042809e8e37020438d43a780360e9a1b7c6d706dd01a601a8068886b190421a439b87362cc2417c01d105d0b6e01682da81c30f3c0704a338c9243b2097c629025d241601289048be319042f842a594660a92528c2771679293e32591948e5f122c3974a4d806a0e82524c3cd202128f613483c8947346547f54a3184ee442c7074817902e04da509c42103f244da0c5c02d142500a6014818a8ee700e43b9490f807a243a0adc0390c86056a517d10d1b4128b62418b3c94370f348544a19a12a18140bd4a1380423632507c0171b29283601d83a0940b00f48144a038f361a6a4fbc6c10ce527d628b89f28d3b1a4c34e8782927f104c0a4430788262e92107c4e31749056e49f826f02b60c1c117833d041e257a4f9c01d22e9115630c84550fad27c626f870493df099456649ed8aa21cda4e2c6c113891f9e28b84c88433006c3f341c38432070a4b4c579010640f44b490128b4f41942d349eb8a36109243ec87d20d1278e0d881af1e050cc6124833104612776234869a93ab05fc85d49cd8f42473a308c579117a22a47fd861093931b0433b49c583da428243ec51b101e22ec43e45c38b86033a4ddc0171b25267e2bc815693371e6c38249938ef21a6a4c6c24516cd24c630c88bb126125a61eb87d6926323e42bc80831261258e122902292bb092c59049598cfe3dca4aac67f1b6d252e0bf8156928715e46128440927301fc6e949378102398a3c8c2bb0f221c0a442c4e3110924ce2838b849263141c5e0840e925f138c81e492d907a04da495d0f50371249686187028fff08d412c87fe8b4f07cc2d3487d90fa300a3a8c07f02fe24943e94435886a1d4433949298f1a1dba456c07f02fe22b43e949278e7a2dd2492c80d0255248e03e8dec80d3250c0344919810201f46e449178d921d2c38149158486) (ReplayFast.packedGroup 6 0x16ac07586db09b2065c29d83191fe505de02980b706820cd4195833f008a000c32486b11172411400483c905d6079418d8315032e442c2c691a121b5039e302858e80a701142ea85d70406014c05b83350656000c1178a3d016e01142ea85d70bb2039c0bb8053045e0cfc4f18187032e0b7c19081af03620bb41898ec31ea6069413b8e68834b0f140bf89750e1625ca029c0e7016e01142ea85d70bb205dc1e785ff067e08a402986b5034a034c0688033221603f20d2c1af036239a43ef8945001e025c2854053816e08a40738187032e011419a832b00060bac02983c8830f02dc02285d50bae0cd419581870452000c35a829f0b21061e16580b7066a0cac00183ef079105de16883350656000c0cb8245225e0c3c1e4829505461ad2099c3350656000c18583c905d60cd4195800306160f2416481330283188415a4133866a0cac00181330012050430e82ad228a072c114820512f50506001832b066a0ad4164814081cf02dc1a0833f01d6011205bc0450466039c8cc80b702ee06920c0c25702b105de13a82690ebe061c0d781b11cd2000c76181e302fe3c0c0bb816104620f242d8818120823d4c0ed86cf1e9a037428d85890bae174c4d489ab0eca263a0f1c1af03623b0c13a875f046206047a981db1e9a146c4b685d30a6e18142c441db82ca46b40ac418180061b540c090d6834b08cc0c381af036202dc0d28f548383012c3a241a5816e08cc36c800304d209d415c8c1d061a0bd41e487a906ce463205bc23304da0994001901507920bac05b41a385920bac158418785a20ac415b861d11be1f0a0c0d1670571039e8cc80e681eb14e429b85530815039e119839119d2011205bc2cb0561014e14f85d50bae1ad2028c6050a75011605b908f016e0144022800306560cd407a805301ce050618583c881eb0cd4195800305da41844a883c881d3032c40180ce81cf014419a82f500a70d04073898301d20dfc1be805281d30144187897701ce260c140831112ae068c18989af0f760bdc154898506560cfc02280ab0362096c07a8857136221c40c3835112c1039e028830f055202dc061c229225d02de022827700a2030c1548985066a0cac02280ab000602dc17683c9045e09f400181af0362257c14e829f12ee254c4d683010b7e12bc0fd80e90e6a213205bc98300a2030c1548985066a02dc02280ab035e06c47a982f5035e06c417b8313061e26bc4bb828104be216c424886303fa1cfc16240c3a332011205bc2a50089014602282a50186065c4c4814113060ddc02287a7130a0be402881af03623d547a680e70daa27e41198f5313c60c8405b885b10ce060417340e7836201440d780c3032e3d3402281410f4e3d542f482b313c63b0c19080e70e12060628d81811349065e36d82b4830302ac0d780050362130c85d853902fa34bc24b80d281cf26240a0898306ee030c4c282f90362039c174414184ee0112061c2cb01860114001825720c1036619a82328187014402280c3062a000c119833512f5030e4c4898306ee02ac0d781b112ee0a0417d825b10b6212443381fd05d2030c16582d50e1219440d781b10eae3d4439f89ae818700e40f1405185a20142029c0d912dd01464c4805300a2216c05b405180a2255c4c482b100a60d044c282f90362219c174870901860c7c0d289af12de1c3406cc1891365030e4c482b1130a0be443183350302000c0d783c904760362028c9890562014c19a898505f2060402280ab000606c40d1805120c20f244c1827d0476096c4be80c310ae0d3c15188710f7a26b2028c9890562014c4c282f900a2039e434885d016d036606c897c816f011405581b104ee098c4c14053808a0ddc13b898280a30cd419f81b1034a0b9c4b78123032e177c4d2404580a6014402282cd0301011602982d100a20ac405b8003066a0f24029804504520b2431a90368187071c02ec61d056901460298045016e000c1c5819b07920b24187805102822642028c0b7008a0e2c001805303360f2418989af0f7601744b782c90622255c4c28051068e0dcc06180e710d60c9a0cdc32b223d060619582b081cf25bc0cf80450716014c02880b700060f2417b82c906260c3c4c289af01ea26c4073814184520abc5c4813e81cf25bc1e08991130205044b080658b7a05ea02ec38b0006256c0ca4053835e06c40298e6900ba019467b82f3044626947228e750a3639ba02ec1af00a6391402981af0782395c4b78c6d036239a4634805d00a2011405b80030302039c1e482f705d6262408f8957063e0c5c18d89af130a25dc0cd8347069e2644114897c833706bc0d887db10e6219442590c510ce07f4160873f05d103d60d783530dc20b1a073c053035e0f0472b896f065626440a0896106d246a206cc34f057d014e02982710089019602e80b7000608dc15882cb059e0f22029c05d016e000c029896f00ca03641e480e7067e0972073c989035e06c415c82b10daa1b6418c8f53031226bc38689b281b30cac0328231065626441da8989035e06c46668cc900ba014402280030096431c4c2406580ba02dc00181af036233dc11189a51e9a03641e4832b21e6019206cc1af03620bb4761851b1ea501960b3819480a706bc0d8817d0782014a02ec045035e06c41c8826d0782128c4b74053891e278a028c045035e))) (q (ReplayFast.packedGroup 6 0x211c7fa4799835a06a400f80a28ee315e4379475f9ff20d32159c75f056633c23b2c891118223623afc1f103ee33723a8d03b064d1cd67fe82f88df700740dd46f38d461332378c1a70352058a370c1a9035613e466b46df802a07c435dc5bd03751ab62168ab68d53004c17b46a3800e22f2345c0070d5919f628c85231a49198e233863991460d2230cc8d90c2f230419345fb87ee001c44a45ed879a191c84b45df835a069c24b8a7e8bb333b42bc8cae8b9b06b40d3866316b5171e24583f68b7f180c0d381a90c12058c0b083450b1116f617b883a8b7706a40d58659022a0aec26f86f08007000c55645b9800629ca09ac0030269115600184548433000c10c45b5800621f22d0c0030b41168e00189308adb000c2b6459d800625a22c8c00311b5163600188828abb000c49743bb80060eea2a0c0030ea11476001887a8a17000c43a445b8006116a256c0030f31128e0019002893b000c418448f8006466a242c0030fb10fbe00185c687c7000c2f643c580060f8a1d5c0030a390e8e00185a28733000c5bd4393800616721bfc0030fad0df600183a286ef000c81e437180061f421b4c00316490d5e001901286ab000c33e435180062e7a1a7c00318650d3600187ca8697000c3e3434980061f3a1a3c0030fa50cbe00186fa864f000c81343098006234a180c00311ad0bee001861885f3000c83842f7800641a2003c003000d01de001807685d3000c3ee413b800604ea173c003207d0b4e00188ac8593105414e42c787a20b16309860921d50b06368868a857f105486942b383f207dc66542ad80062d1214fc00314c90a760018c648537000c827429989fa140430a4293826e23f45d642058daa0ad20a0c6cf1ffd017610282c9028201740e5428f8bb614da146c55b17010a2e281863701bd0a1e20d866118ee0fe2142c4130bdd0a0e16881968503157c68a427d8c9a1212136c55b09b1098e0f4829503d5097e01e826b03ce0a8c8a3425d8d6212543d941e385d6078a12dc5570aba1362129c5550d510506004814103d1090624085b90d2908de1978c1c8457085c7e7857d1e59085e2bc85771e69072631a81c8842b0a54036420b87060bd20ffc63b039107f611d8213039107ee36782d30731071e154891f0089070618890ae835f06bc00e84130e4e0fdc7fe91ab08ae41c20d8c1f70836019a0d2c30d0e8a1bcc3d341a38f3646443c285d70b56162a0cdc113023216dc0bd41998d9e0ada0c0c6410c4d04ce2d585d70c290366135820b03c902de03f894a80a309d451e4005800a15e42be8fba800b3cac2bb8f22800704cc02880050aca0d0436c878b000602dc06c82b3071e08c48b7823281b301443d380b700a200142b283410db21e2c00183930381030e1a090b4816f01441a086d9208101460028003035e014405b80c302ee06040cb8165066a066406c8181035e001402880b702ee059419a832b032e030c00182650b21066632480c2830306bc0028051016e05dc36d856509ba19a406182f305de0bac02285510006060410181870bb60f2419582530459061e32490450d61060606182ef05d6000c13283c9065606bc0028051016e06040bbc1771e2215dc78441778afa432209fcb6f0a323da2099c32b2029037619a90b681b30794458822e818702dc0288005035e06c44f1857d1ea902de002856500060f0405b80d901860e344fc804b20d9036616580b7867e00142b281670782014400181af03620564158838d13f208c4149836907920bac7aa85771e990146001895b00a20b2412280b7061e44ba05bc051016e0b2400281b1032e014a05bc1330345014600180b701b2423c1958335079208ec18580dd0f3e1b3c1698051042a04fa06ec0050aca06c42da804500a50366001895a818700142b283c1067e000c15889f904620e4402540b7800602dc11d824107920cd406c838b05a20ac205bc19b00061504117829916a60f22029c0531f3a15f478b40538aee15e478f40458db6136a002c005016e0d0419a832b067e011400180eb00a60f241648197061e030c05b83350656000c02983c9008a0cfc1a080eb000a0b240cb8311045e090c8d08113005a0012029c0dd016e001411d804506820cac02940dd92a20012069c2c905da065a029c2950532014406e854080a30b4c31c81c6800b011405b833f0682014c06980eb0db60f3c19a8051033205dc0d781b11cd23d544f1832b064200140b681b1035e3d4c761817f12ea061c16f82f5062606920c3c2b512ce1c44386896d12e60c642aa8bbb14c61d62002c6db000606bc00281b10c2e1914761817f02ae209449087710f42440c35b829907920bb40c382b481a702dc190833f02ee014424181af036239a44f180050c2e119c452882312963b0a028c27703f605dc02980b706820cfc02281fd01a600ec07581ff0d6e42e42c7864500a232720ffc045016e0cfc1a0805302ee07f44f1816d0d46191435941fd8906001430b8497115e42e407586db09b2119c283900e83f702dc0af8044830f0c64399417782ee02dc19a8045000605b413886490daa0bcc0f2897b062a0ad20bbc0b706820cd4195833f008a000c0bb826507920bac0c38647007a462c0cb80ea830f02dc19a832b000605dc13283c905d6014c1a0833f008a061c2c681e38596065a0c3c2eb0c0a) (q (ReplayFast.packedGroup 6 0xb408a408f835a069c0d4808f14a6022c4e8408f835a069c0d48091011e270a05ac0890f4e02d40058103186a0b4c2b283738682010a05ac089035a06a419089cf069640943d38839016a30d463980a7157208d43cc8380816b06b40d489e1016a010c4e7834d1ff2180c304813d0b161b5c3e883bf07720f0c1d890b31882150c12c822d046a142c1b945438dae134c1b9d18318a502d60058043139e0d347fc86030c1204f42c586d70fa2183c1df81ad03522ae4620823304b22fbc24e8c5b188e457c29786450f5224443ae8730811302d41b980890a86040c2a345678afa32322a3c00b035a069c62f857d043e0b4c61a83ab115220142418170843f007410f4543811206b40d4894d0937278461d408980fa180c304894d0b1e0dcc00d80b5035a069c2a3894709363314657846f0cfe02242bb8cb9008a137c478449b929a0dcc0d386030c12163c00d800b035611bc24d85431a5215e42b345438cfe150a2b3c6f315fa048451d454788de006c1df83b907860ec42a38567198a32ec2e6c67f0aee02222b3c5670b77002c2dd85131a5116ee005857905a5159e6468c7f0cfe0f8a2a3c6030c12163c24dc04509be126a2a1c57d0111144e2be82d28937006c14d44438a321bca1c0cc6b16be304a1b9c0b5129a1a3c621819d196601ec6878603035a069c304858f0afa19fc02187df000e0d24454882108ce11940aa84830122034411486bc858f120c06842c18a361bca046c1ad034e06a45658a4b011a272a0cec0190339087e49e8c3c833b24f4669415380360dfa05ac321016905460bf91a5069104c60bf8152819319fc69b40898c721192005c00b08d20224651821f0c6e225c098821f033a318c0448ca30c6e0f2c4e786030c26182426f84f7193603242df8c8f0b1615e402182290b9a120c24d8c270c8e425c6554131843e06746318089194618dc1e589cf001611a45018cab0d3619fc0a884df09ee151c64d8131184d05460a8821f9096002a0cec6f5046a1e9c655867f035a069c4a38c95077e0ee41e183b10496091461c8c93033a32840f98834833b0224651818d8796298a0a8c089194618dc0058469112d040e01381ad03520b1a06dc2d50bed002e06d800b0fae318a06dc0891946002416a86588017036c0408cab0206002c1ab41318916191c64c41038aca15f43788c8e81b70224651863100161e9c63180db220a122c64c83cd0c8e42aa06dc0db1926040c64b801d0112328c3cd86cb0c62227c812900b0e72137c38282bb037a08d43a241038112328c08183cb01b6324c3d38c630d96002c3078603077e0ee430983c3076215c48e686490c8e3284653875b05ea325410f8c99093607cc2458379162a1c3c59540db81122634651400b8112328c30783bf0cfe32ac36586310f36002c1e78bb5239a1d6c80f400b8cfe32ac3d38c630112328c3cd81a90356032464b8151192604c426f81150016009c01080db18720ca460b4151835a06a43098609157212048a641318192325c64d867f19561e9c631808919461e6c39c88811ffa036c1e687d919320b0450a88f281b723440448ca30c620efc1dc83c3076242ac5da91cd0c92191c6508ca7192a32640f981508193326c33f8cab0f4e318c0448ca30f3618c4365860f077e0f2c0818571239a191c653875b1932145c37e848b09be448a044c089088630e2044c08918c601f43d38cab0cfe24f464980bd80320dfa05ac6030c12010c42b858e8113022405a8079017a02b464b40bd811202d43708c9b129a0f146474089811206b40d5801b0026325c60b89050916326205ac4df016a326c2718c97005e333a05ac4df0bbe0aec0d481ab079e1b8408a8c97002200b401086db182e324c03c837b069620ec3f481bb1426275c64f90a90c863252056c46f0535022604480790bbe0aec49e8c93003202b41a4908b017902b6649801900f208d42514089835206ac06b8c170042045426f80d7182e036c03c80ab0c060efc0d683b90c260f0c1d881ab016a241427c8c99093602b424585bb027a0224064808d0c722162064cc9b17fe180c0d3819d035218240d58a5514162a9428985430262204c43f80c9118a06342b3838106e62a9c5548a8b0efe1622044c1a9010e00640448c93048a29b22ddcc9b0c0606a43048c8f0b1615e41e28087154d02d62ef84df01ae305c01080ab010a0aec30181ad034e06a430986090356325c240801b08de216c2dd882f011607b4529806d016a00dc24d8a9c90b724f4649485988c2159437845df909a177c425c469192e06b40d4846f13c230e22efc5df18c6241c4268c97109630e400d80790535177e483884d10b2325c0d681a70cb2002401080cd182e120c237801b07c222047fe87490bbe326242cc84b18710b1e05182c70b2d215e0d381a902c121462bc8376909b00bc32c484b804e19623efccb318f20b4c64b45ed8a9a0efc1d886d906821d142f6884b05ea1ea43ef484b8682010c4a686030c121f6c2c548498c66189a0e4c2450391211e0d681ab004a10fc037483185ee1e1a401c4f909b11f7e34687848fbb1b641a082b88fb70d040b247d9879e16fc3e847a784ee1e9a3ebc1ad034e276a3e9c277136d1f463018609079e162a0dbc1f3036d1f3e02687e906951f2e03f857b0de51f1e623801919b11f0e26f8c9c8f7b) (ReplayFast.packedGroup 6 0xa5c07c45c58afa19fc1b845bf8c5a1ab48198a7500120c745ef8be280c7191c031458987060a720a0c5d70b11002e00581408b77187c31186770ce60a5418e81928b430cf40c941098d9a04222a2c54507a6433a2b1c08106e1158618f85632129018603085608b2f01642b0409d897602720c2c671030a1d6c36486310e090e161ad83850325162e23787268b0f15dc1ab424f84e208cc3248a330706093a2c1c6c10d5d15d600481bb07be0aec4a445678e6a40622a7c017003635022a3d115064d150e31e8629139114de7688ed90a2e3b4a285c73507ed13a617c8ffd0b4211441fb44af88d20d5224dc49103390de601784f906f112062c39107038e0d0a23fc8610bd20cfc4fc82cb041b08c41c5804a8323193c0c884b30baa0672104c209041a064a21cc4b1080b10e41f643d989b2101426e43c98d9a13dc1bc43c3879e29121dfc3b5062a066a1dcc57706e10ec624591228737104c1ec43958102122c064437986f213621c0c2b9056a42f41ad819283f707dc1d4400b801607ea1bcc00b09d10146005805086e7002c535429980160a620d2c00b034904ce005813286b3002c2f9426180160982085c00b02150c96005895a849b002c12642ff80160bfa039c00b00e50bf60059060858b002c1cd42b3801625ea14ec00b12bd0a460058324849f002c564404b8016012a0ffc00b072906b60058af28357002c2c141a9801644020d3c00b1161067600586148327002c1e44171940e138c23f41458016186c20785d509661364353866a82870b7c28388d8813b027407e4125849e0a8c0ff41238326421a081c51706f102d61f080a7a0160c22047c7f506b1002e4a6800a80b7193483a404989164412023c64120f5010e31d87fa8017016c005860f0c061824081808f0a7601242c782230086346c65a822b1a26020c16040438016180c30480490b1e040c307808f0a76088c02d81ad034e19f40218cc5198632e42bb89df0de6120c0b8819c8087180c30480490b1e040c307808f0a76010c111800b0cfa069c0d5804714822c1408f80b516ed011e04786030c1201242c781030c1e14ec1d8804304460c8402d85bb001619f41df81ad034e06a40d58567128e0bd402389ff1501011e04786030c1201242c781030c1e14ec1d8804304460c8402d85bb0ace1f5c01981ad034e251c2ec83bf05ea002c33e81ab028a050c0538add142e274c02382e5186101260248372814f016c005867d0d15021e1e588488093021c024408f927a06ac02481ad120a040c3078603077e0f0c1d8808f0a6e0a4417a821d024a029c091800a8523180c3078103011e14dc0d58049035a24141e1864f007a30141388762824b180c3078537035601240d68905077e0f0c1d882f5043a0494053c2910c5a19042168be3014e19e400486cf0d5a1bdc15a4291856630a460d81f3183d049600581a703561f02091c291024a048c50842918016069c0d58a21023e2b1210fc3cb0c662e1a05ac2a90169040e02483cb020629f20dfc57708c90676041808118cd04161e58828820718cc02440b5909a0122047c6e10091021e30186090dc2162a02dc04900b6004423e808e80b7016c00880490016183c30181ad034e06a40d5893d020a00640098c1b0dc224144238cdb0f8e14d401980b50a321964635810302fe021c6588cac820b24f4024800b0c1e180c1df81ad034e0ee41e183b1035630f400a8c0d0dc224144238bf5006a10fc62687c70a6a00cc26f8c4100ea146461a81ed0d0a45ac44685c4810f06b40d48a81010e2792081c00b035a069c0d481ab024a27fc04389c0816b002c307860307e6146429a810280b724f400880490016183c30183bf035a069c1dc83c3076206ac0828019002a314c60686e1120a02d462685350f8e104428c844911162244464880d00b6274c0958a1705fa02cc0f681f300da00d462040b38cbe198425782910a9e15d202dc1ab009206b40828019002a303448287c707620efc1dc83c30dc23134629800b002202d42088449112a419428c860f0c0614d402d804900220f2c007405b835a016c01a8033188230d40f984d301662762082c0110092002c1df81ad03520ee41e183b1035642cc0098c1b0dc2241466d87c7016a104422488912076045426f916a820706b40d381a913a6021c52c40b5835a06ac03a89bd00dd029e320860f0c060efc1e187590a6e19e42f881050439024e209829c80ef031434a40498c12184c02480770901023628382e881131b6c27d82d50e0901de0248027058a165a024c049011201dc3d38c7880ef02241a08043001601244a68cb302fe023411a80830112180c30485650b1617dc15d8077188606741a59025127a06f46694077801601244a68cb30112023c00885ed00ee122c67e408d809206b40d480a7011a310a024c0490022006c10f808f835a06a4051408b8a320ba203bc2d3144e01da024c1ad0352024c024849b0112069c0d4808a809302240d381a90092022e47785be8093024c04487a708de01f4024800b01121e9c633846f011a022c090837d0bda32d2046c08f0119022e0d481ab141206b40d58a23011626fa049c0890f4e02d403d846f0e8a01261a587f1035206ac11a80930536137c08b82bb053a128c08182ad008e012463581bf143d040e0818c1b0042333a081c1ab0352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23be30e861b03d707ac15a41438c3600f41318143028921fe2ab887e91d70f3487748df862e012a382c30f062a065a32ac61d057626d432a45358aa614d22a4c6310e0a1a6c26f854891b718a458f42098412436246bc61d06220c5c15a41a7845a069c15b4381866a29e40c943678c360bcc131c03d04c618741c0918b0569062632786fc82d31b6415c8789056e0d9c1868192828306240b081690b620502371c6e30e2d234e0418e58918b19fc1bf48b98032372a458c7b706f620ea2d3d0470b4d0e1e1c380ca915f11a44a148ad8aee01ca0ccc1990235229630f913c8f2b1cfc69a88d88ce30b7c10241eb83d60ae22f1c41b03ee23440a74589802a1e520c8c5ab0ab206420eec2b7053a08120e6c02d0c5e0b443f881dd040a16240e64163805e05d433881630bfe178c5918409008e42922c8c07d08de164244ec2d909d50e6e209839b20de0fe23dbc1f9002a06ea1d8c4e30761054603f81508347068c2d044ff89fe29c20cfc7b7033d1bc604186f08593005c164479980261e622c3c67f0b0d048e2ff8122910b221458d46fd885e1bf2103c083040d060e318818286731b6419c431f8a060c7a127d02f049d064601e819084bf192412f45558c7a1552035c63500d5153e00e854e887318b421c412580620492349c01d07bd061e13281868c8718f4349428b85aa0a2a06cc64301b107f601181fc80d3008c034488d8c56245a2c4c30f0b111fa624b87e88eb31b4c3ac45b38b5a16ca352c5af0d49084632182108ad30a946724431802a15a21f7c01707dd09862188260910b00c431d840122e61a6a3f7c5190731180e81181e70f02162411945d1844e0884187909e833f067c2e887ee8bbb176c2ee86b680e71d44266406f80e601ba150c5db0bba1aba07cc5510c0503de294819c80e706742ab80f901ee0a8403945378a6e22147c985191f35221628d85231f1921fe2d685d3033921f6777848b1ca521ae4388da703e6365a432cc2305f5024e00d809290bb065c36d8c9d10ca1cec31f81a081cf174c073853a8fb70c34154825700a208ca307c7db034a17da2efc33f13f2177c11841998c1e136204dc2d50332042427d80e5022e026c42e85b1217d219e41e88bb110909363d681da8427064c126821303891af631a8028815b21f41e78ed30d7a15b476d88671d660f2c76783e51bb601f405648678d7a21f41e783c51da51af61e78ed307963b3c26f886b0d7a3acc2ce867f1db6168668c886705b201441198acd0b411af61e783cb10d6137c43f867f1db6346443382d90d7921fe43e887f1bb6220e03e837e90ff0f3c1e5886b09be0b541e3487d87963b3c30f801b003a376c0148ec28a17106c285487b8daa11fa408c277045e027406747e9807631423a6c33f056119ce01980ed01d1170e16f88108b7f01f423783548ab700f432781e6886b1904216862d0ce610d43a6855b0b7d15d600b87e9204a402c027812d0ae903362e180cc90eb0f3c4e343c98c6e0f22439c39119e504662b0811890e3362c7ad81f71e91151639a80e2894b12942cf854490d740c4769486390c60ad22aac5530aaa1a4a100d15d04022f1a434c07d06ad219e3658631133508e62ad81a121860ad2112c3cf044a4734846818304712196322873690c707ac0b2458389ee27da136c63d0b05051630e8144830718a430f861d0c36060c1368d2083d7098c0f5918b0709217e0ba8b8a90bb133c0ae811690b70ba414d844f06fd216626e84db0a56215e279819c8c27184c5d6484d805e18ec168829d05691c0e366863706f1172e30d86210e0515be2b785cb0999212e1d588a88cd7187425cc4130cd62f1a147c40d051e102a1b9c4b906e5211e36d8378906b1b5c1bc482f889e0be2414c61d09b10ee633f83b8892b125424d46fd806e444c37e840a902719fc24583b890230aec05847fb85aa02c23fac4e30ad91fc616890d68fbf2364095881112151f6602e82d1056e0ad4255830b15d10a5600e829516d2153a3ebc5d30b1d1f461e68a048f8f104c2854295848a0a523e0c28d0ea90a5600882ff03920a5400744bb88264062223c44701f612ec34b47bf8dae0f3c833405d85d60172257c48b010212bc1f847a58102224c45382f7002209fa3ccc07901ae1e941a647638db21c3a3acc0090c9614bc2eac4dd09b212ce20784b30baa16ac2ac819c80cb0d7c0ae80648b671754258819c823b18b401285f117ea04740c785510b66176c21c819c83030f340c0429d870607340e5830f05391d162ad89ec8e4f1a8c264470f8682083615b820d05711bf62ed868e8b2f01fc0bf851921750c7e36786370e060f2c017830302320c7c2cb800e8def1cfc87482f8841b0c3410682328de319fc2be83568dc300b452d42958c3e0a52035c24500d50a56118822f039a450c14a83848d7b01444db468f805e0fb486f84b10531130626084bb0d3117d626f85f50d5d19f633e8413204119f65d88f2e8ce3009c0ba8a9b1492339c0b1466d884207e437d918f0cc119ae283906b07bd19660f986fa8cab331c32a88450dc61efa30ac2650325184e4658308828b051426e460f8cda0452304c67f0731180e2ab81148be7424c74445ed813645922efc2b72082012a2ecc6d9220e06942f442a385460c3c0c9438f897e015407d433986721e2c1c782b8852f) (ReplayFast.packedGroup 6 0x27d2100c73f08261f8c29180e3050e22446a488c1006a141438b41e9882638cc28b8de504021fbc22b84848243013c30e861b024211dc318801d03d2000c7158e3d0826379429184d1040217bc41d88e508d2137c26c84db0ba614ec305825b0aa616940f681f90f760a5c86c45a5803a18740dd90f70cbe0aec11a86b9056e1a9434c41e988ee048402781e91c5a18a471c841309a2007417d89310ee63754247827b8bbe37e20f4c62908ee013c0f4827b1bc5134630e8893107a24841fc427b9bbe104c13d8893107a0fe4349846b8a0e1f0a13dc4130e7e007430d88e51212198432d81f90d7234f401a88ef05be236438a85070f4217d464e41e98c5211dc00e804f039e186c0f48e290a46134447782df08d6001c17483471216177c241880d0e3237d43d087a31ba209ec35b446b8f1e11aa268c0350072352c6e884150f1e1a2a0f4c477003a130c027873f09a2148c2098201178e17bc445889109be2324460866111b20b7c0f444d18e7e11dc00e804f1892311435888bf000e0bdc485834b107617e416f88d90e2a141c2908511193a137c14d8353a016232c37386930b4a1d8420e887909a20d4a358c0810ee63732335c6c50d6117e630e88ef056a00d415d87b71a8d141616f88ee88ef048402787f30f6a18cc7118e1b0c52387c291873f050e22946a2429780ea1dcc14b428783f20a1a13ec035049d06be6f185e51a79048613e804f809e09ac31986311c2a04847088e0f0c66383400e847709be06ba23bc4130c3a136428383f9112a177c1d58dec835f18cc7068413003a164c2fc88c712610486706801d1c1e104c27184771bb5013e13581af03e6013c31886331c56386c0908e2703ae138c30e8845107e22ec28282bb056e177c1a08df122ee38ba090c121148d11161958acd032504863198e1b03e6187441f8843204a232446090f70df608d415d82b7024238b453c822f23520142099c6310c3a186c64e84dd0e62137c27886a502661ce436190e6824318c4715861d0c361cfc46c865d0e2a141c35c87a1193a137427886a50d5e16cc34c404f84d606bc5238845112620f43a3804f003a19aa027c74704d606bc5238845112618cc42d81f3148e20fc81286330a0e187426e8845104a1fb432881b31bba252c6a28221088a162420d8015009e0aec09082b702be2b0a4a5c6330042141c30e8ddd09ba187c00780331b96252c0ac82bb13f606da4a5c565064202dc4a4c5df1bdd216e5dc83fb1a8a216c2458dca90b700843d7c61f20011d1e0d7826b0e8e20045238ff905f2211445d88930f5e213c1fd47af835e09ac3a388010a321ed23a3ca4720ca0074498832e84d7000c31486331c3e0074135839d09c60f143a3426b8c5218cc70f87470c1e09ac71d46e984b22b320d7c1af0f5e0b7c30e82b50c3618a44a686e9193a06844a546e98c5238a44a4862905be187415a85070c66387c00e82b906b6378c2ef8df510b6137c3748dd1070209dc566485b8c5218cc70f8df50106216a4a6c6290c66387c16f861d0572000c1ce84e3068215b471d494b8e6e252671c82e51bc506be16f81af0c3a0ae41a08e190c6638342ef882f9bda09ae041826a835f0b7c0f98949129607544408111105e06ba4a5c61d05720ad41a082bb1c5e1bec812867f061107567fc81d504b223447fe861b08260fdc32f8483168d252616f87b505ca18cc3f986dd0c3a388c15a82cb128f187415a82b906b6194430d9117071225160c9894180a22b3249ec6331a8924d659d889991322362498c889112a29a2497c5411ba52486283906b0d25245e24580810bf5241604082f683d3104c30e861b03da07e40f480351a921364283839908ae1a2a47ec45d07ed23c68868e00918f117400348c388421874449883d026e181c26f8e030cd613642978e009057038c1728c3f0f45207e2838108902b2254335480983e60b943c947f38c6218cc71047bb8c62353218fc2d5063d1ee620a820e8f630cfc8cc42b38a2e0bec45d918685470bcc13e8a7d001a28ca135c01d1189097e33487b084bb186c0c9825f04d6079c151825c84fb09c430e82f304fa081415c8315066a0aca3d8d157081d1e5e3198e1e8f1f01fc3a3c5df1be90cb6167832c8dd7122c4ef44af805e13e425746e98c3a136c26c85650a0e0b4c2a0832117951a062978144844b08943d48a2b0a4e1a0436181aa8b83187c30e861b0c5243fc702446b9c261dcc6e8439d8c5238c2182c5c108d6460443c90d109a20d4c3a3839d060a1e5c37543538dd21b9c1a987968b831ee43dd86e68007000c2ef87f2800723c446388151186122c415878f003a02041a687f9000620243d885c10df120564158815007a207c01b88fd11e2231c0408916902b187c00183a11011000e3c788f1118e20ac00e8921103e20544618003107621148868904902b1e3c237881492431e3c23783591186205647888c7010220ac3c7801d09160df414d8007124222a440a84c508c12486040861d06fa41bc14d48f191e21dcc40f48f18c3e23c451f88fc91e323c4461803b0c3e003c013880900fa245c41548f191e21e3c20a882b003a22544448adb065d247e190820c922f1e3c00e891186960d348128ff90b9d241e2de8b5e920b173c47ec6310c5236e2478d065208e20ac3b985cf103d177e30e871f0bbd)) (q (ReplayFast.packedGroup 6 0x327409988371ff2291c16f82b50e8a23a2099c61d21ee1bec11a82bb032e0adc0c1813280eb411c832807483d300741b3861d1c22437434087590a5e00dc01d8c9d1a86372426f81370bca222415d8a79091e0adc255815d1bd904ae88684e3003a04ac0a58739072611520a5c88111123fe482380748257138c1b3812b0996350c09b83ef107a117c17d412b916a22cc7fc9025201601d409b8d4280eb18740f98a4709aa1bea030c63104d6013c03081f900ea44346a6407584d601840f981f900ea013c30d910d1a9e24f46a1873f003a00f41318d3d05be146c43389090e2d045e30e861b1076239448481bb09aa1e52030c04f221a01d4318804f00c238f41ac86311c2a1fcc00e8de520e621142da85df1bed018603a863304d6013c30d80611c4624f46ee851b0bce383413182df11b2242440788bb06f604ac266814b1291018603a84e30c6618c41358651009e187c30e861b03d2353c17984210bca385c4f982bb007a098c283800f056e0bac206896500c2156408b89ef15d107a6271863304d6013c30d83a91a7a146c264832d116a0d4c4688903007a098c096c2df0f2901d603a826b009e187440088cf189e312c71a801d0e7e44346a4842103f20ea433680cd0cc2139c27282bb1202239447382b50fda20f482382df1bc2183487b88d90a42013414484a9120a28a2066c8c9204a10840fc84310751026600e84210caa19b203ac26b009e07a412a80990c3a136c29286330c3601d40f681f903e604b42ef823705be098c6a180710356033211bc01d0a4a141c3198631046e06ac12680cc846f141c31880711a9a34fc13d88d880e3186c01b8070825b013c319826b0fe638340a1890b129200f430f800f00220eaa03ac04f04d607a412a80990c3a136c28386330c6201d42bf8581046e04b412687f31c4a19fc30c424d803a093471f8dfb028609ee1d5890a849b19fc1ce8619075637da096c04f04d607a412a80990c3a136c03a857f0b0208dc28386330c62033409681d71c7e41941ce4237809e18cc30d82df04c6033417287b51bd2082e33f85f8819b38344178e1880eb09ac02781e904aa026429585250c6618c430e861b033a033403a82df056a0aec105873f049a383433682371a850936135873f0c3a0b7c15a82bb009e186c17287b50cda34f411bc03708661244205420b9bca0b9470a4075819a013c0f4852b0a4a067413582550132187426d85070c6618c409687f31bca385400e9073101224ac422883f057608d441e90251192065c15b83830d4a0bd426088d7061e01d430684690b4901d63f98411084201d43dd412d8c3a1cfc46c89011216409446490650cc2075c70684210df6350c15d8197056e13ac10540cd809e07a42958525033a124430d804f04c60b7c01e81e90a5614940ce826b04aa0264283863118c2104425f812d0fe6177c00e80cc825b1cfc0a188e30cc1026630e84db0a56149428386330c36388c00e8511033a026401e812d03da07e46a780718866102c25a8070825b18cc711801d0c36098c16f861d09b614446f3827b027a020c2c786bb06a20aec09682370bd9026670b81f31c2e18cc71185f90cfe390424886c30682093404c45f986120cbc81290650df617d60eb82bb05be065a288c57f0b0239046fc85058cfe126e1d5832e84ab013c8868254819b37946fb80cd125d0e7633f832e84ab137c0f485070c6618c4135825503e60bcc19687f31bca353440b9072865b09ac2f387b503f634f212ac4df009e18cc13582551c46385c6a7801d026e222430d826305d60bbc01e861d07560cb46fc425583d2013c12a84df0a561494318826b0c3a186c1ce87f31c2a353400e803d04c60bbc09b82eb11120eac6fb832d89020cb412e439d84d618cc027861d0c361cfc1a9803d02862424480883d204a232446586e70f1a0e7449e81f916ca32dc32e8661046a067435c84110c021a621cec61d0c361a4c2088cb70936102a1a9c3531c1907a602786330c6209ac328861d028a327401e803709be08e40f48e151c1a385c1a9c69f1a8507a602780370c6618c413581e905e7388c71e8d4f003a108432a85e483d309ac0f986510366013c01e8037044200ec31881e90fe637946a69073084215d441f41e984d607cc319873f165e07a46ee893d1b9641cc00a8201920a21120f4c73f03e607ec6078c0b1a7a0b9483985210a22211441f88431ff220f446082f90e720d4c38a41af89c6146c393404f8242013c1ce81af003a233400181af09c618a46f1851910de0e4c1b441af8c521e5a027c121009e07a410081af10021ed428c850505e618cc71145058c3a23bc15a8035057624f423bc7b7146e2ee20d7c20103d204840278631082606bc7198e3d05e63794477881d006a222c6a681f90ae906be00e820103d20484027861d035e38d417988ef056a00d415d8d490f6e40948238931061106be209865109c61f8c30e8de705e623bc15a8035057606ba100c1e90242013c30e8e2d1c4e18c431982f31c56386c47782b509c600d415d85e51a8d07a6090804f03d2389c31886331c56386c6ef873f09c6146c83c88b51166240c812871705be17e20f4c121009e07a43f988010e7e145c143893d006a23bc16f88d90c32235448488bb109d07a6090804f0c62007420981e9052e08046f0429789c6) (q (ReplayFast.packedGroup 6 0x83221ec4f909ad10ee21e868e884b154442b43ef8c5a211a0e8c5b103a10e9631b86cd121a16bc2c14353804a10bc470435189e611ea196c42921be0fa400484b117ed03de29880f6860f15ac08d42f3804e2922170c64107850b3e36b857f196d0aae239843b004a101a154c30911920c0448e82fb11760e74823827b0aee43ec31b85171c1e2fec6a187b703f20aec330873d0e161c043c6876c84f709ec144c03100d509ee70a83cb05123864026827b1c221b6431386470bb20d047078ded0572145c47c82df11310a9e1b48bd90acd0a260268e150cfe0c2446482fb11760e748238dfd04f638442bb84cb005e0f2c26f90df07e2104423484310b0e350c04090011b910a1631d883484f701344234273848a2c6a135c6331069099e369837881e3193c26c80f109b9099632690dd0a5e03c426c4263802a241a0f3c86b10e2079c0fc8f8484b71cac8aa41d18236074408a425585720d6c15a4253803a23b20eac7c5169a0752126c5fd0ba6112c2044237814e0f72104c2090032004c6c542099bfe00546a241e9803a005c6c741e783e221c20eac1f70cbd074618b84ec835707c437d41a78e9e086c09741a186321bb436a875683230cd40c9418388922f648b5417b8a2e23ca0a1c667226904de7c585771f05012e133827300960e141184133810602046e2412b8c3a455453b82b8824f00dc34040e983260bf407440ef8c3a15040a382d281d300cc07780e8820f041c0f38209023f187419581a6820f00d447782eb05de187408382b704ca0cac0c94107806a23bc17582ef059e1852038c61d0c36438c1688baf04520ada027c02d0fb10136026861f0c3a186c87f80611c06047c0278e010a323762027c04d0c3e186c30e90ff0b821f34038804f0822108420680371a81013e0938107009a1f34027861f0c36187487f80611c06138c2ef8deb22ee1d8c7054127809a170430f861b0c3a43fc0308e030f9a013c2718565099622cc80581370c0e35040088740823f01c402687cd009e187c30d861d21fe018470184e30b82047c700812716761594459900b026e350401b840d0822268450e411f809a1f34027861f0c36187487f80611c06138c18385c080e301343e6804f0c3e186c30e90ff00c2380c27185c10a0e01c41838e0080e3141c02687cd009e187c30d861d21fe018470184e30b82049c59d88b511663fe480588cb026e04ac6a08e09023e01341b38dfd0a52174c31886290c3a04cc16f872d03ae07b4038819d0b5e410a099c61d0c360ae415a877f04a61cca095c04d0b82013c3e6861f0c36187487f80611c0612dc15d82b505be24d2093c04d0f9a013c30f861b0c3a43fc0308e031676041e45988cb009a1f34027861f0c36187487f80611c06138c083811f8ada382a083c61d06820adc3c482bb0f1a40d2030c04d0c3e186c30e90ff00c202bc6fe40f1807a0642057c0af09be01341518e091bb2013c3e685c10ee6177c6e38deb00fe05fc1f78d41006a23bc16f87df0a0e148c0a28e00815f01341518e091bb2013c3e686310b8218a430e861b09b2136c283916d015e3804131814305be242440787730bbe371c3f28dea815f174c283873f0c3a0fcc2098bc70a76224412d8553118228d446c811f05be2bdc0af82b880c3013430f861b0c3a43fc6ec804d0c3e186c30e90ff009e1f342e080611c1202bc26f81fb1a8223c4059c2e50a461d945e340af85ca013402787cd0b82187426c8507084a236430c81ed03ee24246a08893178e380403881ad0cfe382a030c04d0c3e186c30e90ff0f9a17040308e01082602bc26c84db0a0e149c2b28bc7111e208453c80b31b8e18240838e0b05720aac0d58d1905be1cb40c98a010f7a1e1436380f103da096434682a6820f187402680611c0217043e684d90a0e2f1c53c889509b618c4314861b0c12382c240857f0efe34646f5817b222e0eac1548011023502ce30f861b0c3a43fc0598321016e04aa059c61d14f2141c30d82b705720b3c16f82f10e5a1ef40c982590cd502be30f861b0c3a43fc02680611c021f342e0862909be02bc0208107056a068439b8507050a000400887af1b8e122c02687cd0b822f1c448880d111e422c44588c9082604ac0bf86f918aa049c05d81d105c202ca083c61f0c36187487f804d00c2380426f80af0f9a170420982df0266041c37f8259159a41741c08232820f187c30d861d21fe041a099c04d0c3e186c30e90ff00c2380426f9133015d04ae2ef8dea820f00cc2458dc6815f01343e685c11a8207dc09b81d51101018602685c1009e18c43e686290c3a186c340852f006e32746a0854f03ee230c4228a7909e2075c3ae854a809f0134318861f0c3a186c87f8e06809b013c1358061009a1fcc31883671c2a07cc00e80af020e0b7c17881d71256211411a82f70bbe46a41178df70326099c49c41078c6219441b38e1503e6187415c82b5074a0d6c15d838903261bec41b8ff90dd2134a057c61d14f10136030826b009e0d9c02680af221a24f2057c6331c1a07cc30e801514f202bc16f858912560aec11a82b7235225041c040af8c62251a026c04f04d6018409581e9009a4434099404d80ea239c0a581f3003a108409b865f086220dc81287eb1ff20134269834b015e041a099c12b03d2052c0f986310ca2187430d8d490a5e) (ReplayFast.packedGroup 6 0x5140d58f0f0a22181c799465f8826197a303cf470cfe007422d8ebe8a2300747a385770cfe0bec4538a6f1bf2009c4828a491cc906ae3b1814509861a3c00e81ab1e3e014c33f85891e2a0bec4538a6f1bda009c5248e5901020b0475941ab8d1e1d8c0a281ab0a220a5c1ce858920ca3cbc0f985c3a0e63ada2ddc4df0ad90a5e7a08f3503e6104c28b8297140213ac7a245118a2219fc193903b0b1243ec28d8eb68a9337c42bb867f003a18a42a4824b110e3cc40bc832b02e21e7c4ee45898cfe1b1a2b5c51721f515263678df1094e0b54125832112521522288cf350a2e14446c3856b1e8a083c1d884111cce150c8cc821b021515ae34086c10ff6129c16f8383065615ac59e9157239d15ae12c85bb08221ef2288c5170ad6295c28885c31e8906ae3478763028a130c07585890dd219fc2bb82fb114e29bc193903b073a4194184900b204a0f3400e81ab0ab200dc20684110c0e1a041d08df6881b1bb420645599b0207cc8398d66835701040f8825f0ab206ac11082df0e170aec15883210a8e1c343888b3322da2cb2374c6e91e8a1c061e686808dd33d0427181fb0dcd16262c486e88df717c4376c50721f5162633f832720760e7483283cd21521b3c33f8309204a15dc2e7855d21f616246c146e9879a195452f8f448dcf44346c3468f8ec605142618f1102ee19fc34786e39e0e1b1e28b88ac8d1f3c441e6866d1e1a1a0636780fe8cdb19fc2ae45998aba3c320a2c763028a3c3c2cc8f388cd7104c00e865f89d212b22cccf470cfe3c743498f3f03e617e20a2c763028a3c7c78b867f0b323c6417c8ffd0cbe3c5420980e31d65197e781867f0db60c241e78627073e18c46f68f1b0e4603346bc4599828a1a4c78b4197879e2afc1cf8dec828b1d8c0cb82df028a3c2479d867f0cbe1a020a2c763028a1a4c00e82df0cd61a3c33f8f410cda3cd442284130b311a3e16f82f91ff20f3c36d839f0c4e0184677910a8cd70b7c347867f1e8207cc1e786db01fe19ac7a2883f1086033446488c11b0e00dc3ca468f85be1a3a362cabf1cc11a3e17c8ff904be443430945a5808a14a60738c9c828b3c4433f82f91ffa15447858145096b3c1c20980e31d6105161ce906505be331c6bb867f079e00dc88d8631028a1a3c78641978ec61b140cb8f0908d73cdc79d81f3073a41948398eb8832f11ac25a85a50cfe3cd47a0841303e60f3c0cb86db057603fc2948f448b4b0cbc82382f91ff20f3c36d8627073e048488582590b4a3fd2309ca471b0112d600e83cf032e1b6c15d8627096a19fc7a088091d8112d6197839f208e018432c81ab0e463602235c46b1e15054e03e815288d73c4433f83cf032e1b6c15d86270c623c3425a861908d6184a362c7630d263cec33f86b1873a419417c89031d72199e17286668b7f0bec4538e5f091601242df84690d3337cc12588da8d270f3c521465f8cfe0be4481839d20ca1d0c32f8ff48d1f141c30c46818c563cda336ca471e81169617285a51d7519ae7608c911e81199e7fa81d70cbf09640f691cf025e1e8439e87148cb70aec2fb439f88de21a483b839e812711bc03e80928cab138c00e83928c9b138c1c941a58682069415b445589be1594022439388aa0e4c14d845f127513967828f0b1e0e145c272462b83e61d0a2d2c5a5032d185636086290efa1de481c91ce8ba3092c4c988868ab71554147425f83e21d0a0c3c633030d096e138825a831323bc84b418784e2192401e818904be156c0c385d084b7473c12d8b3c890b140c2d043db883612121b3c2dd16ce140c1ed405b8796016a153c517054d016e1b3805a8c030cbc1849127208e232426f87910df517f61e68a4e8bcb138c09a42e389060b8a140c543050204ba2e0c6d5109a1fc21b4c51906d116d61e5864b132d11160f8832f0e86411c16f87b7057608121fac517083642645dc40b18e860cbc16f904707ea02c2085c10b066a11122d7c51b05ca41cc3c98845108622ec46086e320f10466017828b05aa140c08c45a5857619622c4c5070be1160e1da84aa8b03137c16a888c8aff145c3dc456b882a0a5a2acc1f105f20c247fc902503ae170c0d5429d805a0a722a9c223193a21742eb87a92171154636d83cf2305041e08386268a970a1c49384768a5341248c786fa8a4f16c42c745218c76211a0e4c1ed005a0722288cb73146e06aa279c73516e513b631586cd133113ae16f87fa874b0f3c36d8848865b14bc29585250c6e13dc1d2832d03390a76168829c83ab12540ea44e78db6218a14ec197053a0562132c6d304c909b6321826d0e7a23ea272c41307322e94107867f09be3c342d08f10897f18c47868f110cfe12fc78481770ab912fe33f87c705f620f417c8ffd0c3a0e6c228867f05f620f417c8ffd0c3e18743e3839b06fe122c23780171cae12de6f58abf1aed10ce01b819d092a10cc62844b585ca3ac2258cb590de509ee709827b1c2d12a633f857710d1124683181d688f7122c732425b8bc2096a215c6491a6510a6122888488071cc443b873a87fb41942e743e99b3636cc0f98d8e815300ac05441d1805e13e421583eb085e00bc1f484f90a560fac1f8842907fa100c30e885903a20672215c02f09f220a41f840f18db603c2126c5ff04990fa6277842b07d20fac00486a6889318cc423420d8db6)))) (q (q (ReplayFast.packedGroup 6 0x155447586c1054105c678f85771e32007433f83cd08063c6c0b8832d08de02041f74403879a1b2485443ef9cb228346f6432d89c610d2176c0751e3205142288f1685530aa40a2428d88260be41848593032e234481284311af10886245858a840b234417c412188fa44ea074c6d3005e13e484084d9033214b429340b1865a14bc36990dd09b213bc85c85d7080501d60a280750daa021a03ac2210ec601d4261814501623c140028f2b1e4a19fc193903b05f23fe436a8a4721f60b7c283873b0f42151c19082b88163051411080750ec602c407484bf0cfe0fbc2bb867f0daa0f3400e871505f6229c537855d1b0604841bf40e989863c440bb866d1e1902c61108075028a1b543b1828d003a11ac33f871505f20bec7fc82d5040a435c16f82ed05e202c4482861303e6398419580e888d73d040f987011e6a104c3fd82df14021464760428d8daa130c78881770c6219fc180891d05aa129c190876f0f1a27c41bb42218ec601d40a282211e5619fc782828d1e420bec45d846a851b1b5433f82fb0e2a22ec146446b8ae63ad2146c6fb1af508863b18075028a088436a801d0c52060423584bf0cfe15dc29a855d051914d62ae8f30897f00743268f4488d718a436a81810c4e00743a5846b0cfe12fc18480b1201607b433c841109d2183225fc67f003a0c24180837f2016247403e854888d7130c79a8ec10a3211ac22d845f08b20ba2235c0eb134e1b0432182a10a6910d6351914a8443130c0bb8220881b020440942219e2219fc1108f070aba3c343a5864308221dd475842219e2219fc50d86c90b3101d603a81450ec63c1420684351e423c940f98f2b0cfe3c8c36983cf0e2a0cbc17d87431af6411c44982df0aa6081428382bb11e6088221ac24d1e4510362288f2282970ffc0fa871f032504866fb8abf126d01d63b18145086a01d47848f3b1e6e19fc090866b1e59048679b83cd081a41d203ac763028a0f3c3698627049a11ac03a867f024101d600e8f351e8201d40a54121803a1b4c1e787150bf20bec1cf81f30242360455f86b088d73c1c25f8f0a886b10d42288f091e5a114479d867f08d512ce234846f0d3111ae36a87150b7e35fc8cc81a7021511461e789e8886b18a41e69074849b14bc36990dd07b2093426c440d80ea0cba126c4b3217200dc12643ef864e0c2481d902507de07cc32c8743057619c21f7cf3d1e5e1fdc75d42a98da21c3a146c45b1d79089626f84e30b423c32088c4130b4e1e1c44a888905ee0fdc2288110844306ec72d80112001068636882248297052c40a4145828a068478e828d07de3c5c3748f1f01d6014c33f839d064e411c81d82a9005e0884235840c84433c6478e8f1b0e7e3c0c6bc822103f21edc59982bb0f8110362b58f1485533c0c78e8f190cfe18dc1bb84df005e0c0c1f8841108d211f443482a887df05143478528851b068478e8145051a3c5c5f48f1f0cfe0fbc3638f1487df10b433f83270ada40ec26f840d00121ab2146c3ef0289097e26f837683431ba40d08f470cfe3c3c0a284351e860a3479f8327207614a479c857704be36142358f331d7e15ce28c90fa84bf0cbc82390f9123a1edc12f82bb05be15ca146c3ef1e720a342bb867f03e20054197832704be411c44d82df03760aec2b9c2b106420b9c3b74435831a0462146cd8517ea137c2b9428b8cfe22b20d0c6e9051a06840a2843502320a2c2ac85af073a4194839867f05f2240c18488c90cf6096475d8ebd1d6e197439f89df0a2e1ae438984830f421ad22d7c67f064e40ec0f9856b1e5d15667a28f351e82145c2f38ec089ff3d1479a83f51e810a2e0d08435028a1ba4146828b0dce19fc1ce832720ca40ec2ac846b885e00dc206428b834210d40a286e9051a04640208221002a07c426180eb08d619fc1ce857704be411c16f870b037504663678637005e140c08c828b05aa13fc44e875a886b0a340d086e9028a10d437185af0e0e19fc2bb8327207616ec6be802f0e4516ee2dd8bf48e47145c4328beb098d1c1e3768d868a8700bc55b86430a8613f465446e3823a16bc6c3867f064e40ec01786ad1ace137c83c45af88d60e741fed04707f911ae00a81f11e8a16bc760428d83420514374828d08d614a628885288d63241473045298db613e429490808a231b6c0e884f921022cd464e852b0b1d10d60a283a58c6e0f2c383428d851a19fc1f786b0851b18b44238f3a83431ba40a28f11074a130c07584351e1619fc1e582f9005e068478386eb0bc6395c8008d7683433c2c2888f0d0aee1cfc0178f0b079618cc31386fd1aee08840fb8b330eaa068414645118cfe1b8c31b86fd023110d618f8f110d82015c78389df0dd6144202bca7500ae10d465443a5828a0e947844511890614421a8c47d06a2092c44380c50d351c5e01283cb0e811c56197904703e2005412f871189aa06ea376cbf5087e13f42a18ca50c851ba60a286d9010d1a3e36b8086865b0cb41ba46078906122c288ca511cad05163b181451e523cac7828f130c0e1a3c2888f248d1f3cac2bb8f290cfe0c24193902520761a3c6bd86fb0ad63c82347c1f1002a097c33d81bb05be096415d82b1064227342a34607828a3ca478987631e5619fc78286071e4a07cc3a182e51d69181e3498f228a2307cc1ce9065035741cc75a41458ec6) (ReplayFast.packedGroup 6 0x13be2bc851c89cf0f3440344e58c8e021a1f4c1cf03e20fa2268c6410d82015a264c4df115d131619081a38d96068a134c341047e09a411644bf944e1be225bc52305ca1f8225ac697082240aa04ac095069112ce735801b1b8d12867af801b1c11124601b8ec688f70b94291849088ef11a4250430789be1314183446b8c8a021a21ac7e717b2406214bc523052d10c600e80191c3d10ae26f83b38d46132a1d2c75f03ad0e561d98308852f0b942a04119807209fc0ad81ab023219fc1ca83f30c463c2478583a509ca1bac72b856708361bbc6bb4119872a0fcc7888f3b0c8a3d1c14b8f2b1e220fcc7a381190ab10e6e0f9841b08ee13545004395872a100c33f842b03e6191c1cd82f91ff2170a215c6471e5d100e3238f34832f19140cb43a58c8a3c3a1cdc6450c8e3cca1cac6471e0d0b8e3238f2c8473192478b4227802a106c2d38787112a23f417b42178f36168411c90068357089c01c415b807219140ad41978c923c720adc0390c1e06ac17182bf02b6188430d83ef042e3ccc0cb839a85c719fc3248f1e842f0fbc0d582bf02b600e4310861b042e0c24310861b032e3c541ca842103f2033417143958c420e7c6f88623074906ae01c86210c360de41f782bf02b607cc30781ab0cfe3d1c79a8f2b0826019c76041ab83e60be47fc85f903563ca20adc039072a00e43078f110c8e3c1c78782bf0c46188430d815b0cfe1f1c17d82f90916224c41e85e31cae0a3425b43ef8c8e00e215fc27f0072188430d82bf0c1e09fc7a0867f1e1600e431086450c923cfc78c839d20ca0e7c6fa910b04b22fbc75d42178c92085a1d2ca4d1af90e6e1bc8f28872b192478142ed8c92191c78a42e38c023cc215fc3791e49065e209862105f6164c44984df0b8e13642838bb90c9235e40cb8e58851b11bc1cd427f8c7a00e2113c6210e1d085e1bc8f1283cb022407281090f3a1f5a0adc3791e09051639a8748807305141518038820f0f2c46e40af844e079201cc403072a1d8c057814507de00e40838f331e8e3afc79c815b1cc9041e15f82e3006a0e94083867f1d823cd47a28e671e8228cc291848b0e7e0b7c46a4107804a00d41e582f906023ff44518a3305de041c30e828d04fe3adc10b8f2c85c70bb41d282e30cfe361c79d8f4103f213fa15fc2a5057d041e01a810688070e540a280af030f1d8c01e818714650fbe05787630a510e560a2876306590b8e17c8ffd072a122c17188f2872b354c7218e5f002a116a196c271167a473c8a98c5c85db3ccc1158d7d1e5a397400a808105823ada171c9130a2e3ae215fcf111e1e3c1c72b86eb1e110aa6291837c8543145c1be428d9cbe0a9c72e426f9126229c13f425d8a3222b212dc5170de508963608694842f085c1dd4221986e0bea108c51b21f5069600a837e82e31cfc0fc866082b714641ca40af828a0a8c057412d8cfe05c2057c0af098604b40ad81a51e52145c3b180051e5613340f0c67f0ea1069600e81450ec606947a3867f0aee00e4732847b0102198a01cc03904de180c4dc41a5803a145c2c4837d054a399a0adc12d015e05147828f0f02b61624788415b844a145c49f84c91e1622d40ad8ffd02f6395a096c0af028a04b479087631e6a085c33f8b691be20626237886882e3198c17186f2825b0d640a2411f8aee0eea057c0af05460512057c14502e202bc79c8f231e123cdc08f8f371e7619fc17d88931e4604b4796841301c63ae2096c67f1e460074487828d1cbd047e08f8f2d054a2da472f82211be5047e01e83cd0db206940c440af82e2183c0578f0f1e523cfc08f8f331e8e19fc2c984df0b49047e0a2803d09ce1b6c1e7811e815f183c0b88145015e3cac792867f05f6224c0968f211d6a0f3c29188f31cb610ac8988f2705be1862096c67f007a0f3c07884e70a0e0b7c30c842b1e4d02be0a281710c1e04b400e83cf0db608442d284df0d02189c12d825d0cfe0e7c89381e1015e1f2433e425b9e8219fc12d425d9d82199479a425b803a0f3c75d8f2f0a4617bc17d867d073e224c6fa88f30d89084636d81450c1e0f3c01e81ed89ce047e31382ef05d600f41388d2b023e0972096cf051e163c4433f82fb112612d433f82f9120623441e7803d085634ac5198f0d03da04b20f0c0350cfa0be419782fb09a2449c46890471e5e3cc42188d7c82e305140f081710d263c8c79d867f1e5a0bec45384b3054a0a820b8c145007a0f340b881e184b607841e182111e450a860248e5e84233cb400e814502b6397c24584b304e2084415f8d7e851b241417d41e1828a00f41e690a90d823064138861503c21e0411682490325096e0a28f051e120f0c788867f04b63c1c17d889304e2181c10887491aed096e0a2803d07860f3c0b8d0a904b628ca0a2c07505523c7c33f8171028a0a34000808100fa39646f682a11e2a116c75942a180560f2c808428d9e3e097e2bb867f0b0e11a4017825f080105160b88075028a3c5c133c63304cd05c603a82a91e3e19fc78181451e2605c4146857705423c4c33f85fd1e2a1fbc759428d8ca23c4c78f867f1e2e1b4c1768f1b065a3c5420982f91ffa171c1468e58865b093478b42ed879e46520b8c0751e260aa478f867f028a0bb4261857701d605c4150c55d1e3505c67818f131e3205c478a8f1f232a15dc7598519134e)) (q (ReplayFast.packedGroup 6 0x3d32037c5570c0a01ba14ec08100fa373a14ac01b229d099617d801b08de23da130c051067a195a128c01b0b4901c600e801b1bf9017602e8070816b11bc00d80b508aa21a210cc5a70739074603e8dfe809f017c027419d843222a2093c46f0de101c6177807081a73d8400d8e0a81633b6c1698f1e813307e4210857480c305fc09d404f88920184008819d0c8e074414e804f0c5e034c86e81270161013e36d829d009e02620e8c19d05a217da0cec061033a443410441ad802a3d520cec0610022067436d81ad09f207448408511193a1c9423a887e833b139c32383970db6183c23f8063029607d446b82cb056a17b4278849504a214ac334819d0d861aba128c4950c8e088c204858f04c217fc225424d9dca0074765420b9e92006470642019ec200546d5412b8256365c0098e0c81f72f6c07d41ed8966007445c41eb83d6355400e8d5883d7005400b8e6a83bf077c00a80191a75077e6aa80131b8d067e6d080131c3104ae00b801b052a350a08bc9bb1ebd03ee6968f4881e3382c0098d9481df006471140cd804601aa04cc6db053a0b440ef802d013102c605882d103be05742554099856a0e0c17a83b50e0a235c0e2802d05a211fc121819a80eb029c1ef4061877e183c33e86db00c2192c23f80b080c301840e780990c8e01d436d80610cfa033473a8e731cee3914738867f073a0b948328619198e141c0f58d54819b01d4030867d0db603347578ea70cfe07cc38a85f91ac61c5c74740cd8c8e1b6c043807500c219f40668e491d223a2c172867f0c55033603a80610cfa1b6c03180ef019a11fc0ad40ef9caa19fc1cf88f4819b020c17283ab073a0bdc7548845148d01d603a867d019902660f284a70ff6026c19b831105e901d603a86db09c901d632386db00c2073c04c80ef1efe19fc03a40ef81321b6c0318061079a11fc0ad81ed1d8a3b34378846908de3764013824b07420ffc0fa80a5006e05e43cf84c101f5026633e80610db6026403180ef1df63b9478081f3041503be36d847f02b6020407782df056a0ae415d83210d76144c0f98fec8133191c33e86db00c20f3407880630402093433f8efd1dce07cc39f847f013245e46ba80370baa1f2435381170a5645b46f4883d086604ac2378595166a0f7457f8bcd083a107c0cf424d85f6229c17c88d10db61c54323847f02b609347708ee71ad607cc8248805006e2d3a126c6db0e2a17e40f9910d1ae1080636d806303db0b9407741eb806e1752077c6db08fe056c48f80ee80eb0cbc247847f00e903c636d8063000607cc0788eff04163b8a078c1f301e1076e03e8dc682b313ec1e3410f925a0bea07fc251071d03c6100907280e30c2c0c982cd06560562027c071009d018603080ff0c9e0f3484b803d0db607ac17582ef01e2149468c82cf0326125433a40ff83da01863078060819b13ec08485250db618c43fd82d512490186170810f00c2192c058c0b10499018632386db00c2179c087854f06fd018636d83cd21fe043c8bc86db05c20f34132815b0106001c07f862700c20e74742406182b6020c1a5800700c2221c273832103b60e747aa8fa7019a36820edcfa90a263b62030c6db01060dfc030867f08de3ea476d8fa7053605fc39f84df193a0114295916d0b1e2cd457f410f8db6076c29790dd021e327222ec6db08b9076e36d833f10c242c40ed45e78cfe021c7c5454f8102234a1f4c46f040d0b8617083bf805a01aa170c65105c209921c0c1b307d1079631881e486a318741a8433986560e020b4c33902d1077636a81dc86370c6c1df4055803e015202bc64100ad114631f8450826701f409942098a9e082218ec017227d081e33f8206811318c40444185863a06121b9c42d0c5a0dcc65f42bf8afa198a132c67d03da1a5c15f82650a223e12132cfa30cfe39fc04086db0cf20c842f382648d2f1b6c23f4265910e384a0f6c6db079e193c01e826503d9043e2c2833f0bd221840878b7d02c11a4e24788a88d1f0204462467d8c821a4a33cced51cfe144c7d144d786d6135a25ec0830af2198a24bc6330c2503f623784ac819f363c0098e02812f0f34129880703d1017e32383cd2022125c3f4827700761acc067822f097a017c04b80fc8a1305fc284414988fa05bc1f8841109be0522338c3cf147d19b613b86728343068443a466b8a3641cc42088f88ccb15e41bbc37717c20d5a30ac9b70355184e1f18be1078916fe28c85be8c0f145c039460388d2299a22ec07d0bcd115e22e84570ed517be04189108bcf001c454846f14de41dc14d45d187961bba1e9c3d308c1170e28b85bf8ea223e22d7c5170a323b92264cbf50992108a2d2c46f22b5166628c837c8b27007400c8e1c88bf117c22e90588b171aac3c5408f88de023c87b4263846a098a2b9c51911e511b63af8bee860b11b4182456b8e6a05ea2b3c47d2216092c2e880870ab31a8434b42878e7e0a1a2aac5230bcd07fe3af9072835b13e40ff84750359154e4498bb886f318cc1bc45098a460b9462a44a5908241ca244c35706e20be41bb849f09123ff42cf84a507f2142486745498f4a0bea2a1c3030a85111e1ff8633049611f422380a480ab092c23e816f00aa02922a0c48b19bd14d6028886d032514b62348c10842f1b6431882168a4f229c17d426f84de0bea27fc23d0325) (q (ReplayFast.packedGroup 6 0xf473a8e6b03be395c722851b1cee15ec8c388b51ffa240c057905901c62074241841104da39c2057c03d006a0d64736403d806a02bc01e81df019100f67b4854d007a0f347bf812d07421282057c1df09861d8c01a80af04e20a4407340af806a179c3b181770a36133445b8821107202da02dc035015e39bc3b18e7700b6078c73641eb8cfe09720f1c67f006a065612e8e44815f00d402d80af1ec604fe7b8854d12b2077c76481770a461c6a057c1df006a016c0578f6901933c3c03f848b0a9a0322057c1df00b60f2c3248035015e18b484b80e707961924057862d212e016c01a813f0a72179c0bb80eb02fe15a458240af806a016c057854d01cf3b1c3758ecc815f09f43b1805b0a7200d409f86490bce05dc075817f160a06541d683af05de02ba02dc55b00b503660ef854d01b102be13c80ae81b3192436d804f04e2078c07380d91939078e02782230bba12ca06cc3d901b1041e36d8146806b00d406ec20d01ba0cac4f781e3032503662d5858f0bae080a01ac0d9020e00d43b18ea3003a0e741d581df1cbd041e06c824103d60a8c06c8241049e00d408382a10916020400e81cf1fce0afc0ef8238854319fc1518fe6849f041c01a801d0bb2179c28a849c8483041c06c82410ec6020424581df1dee17142f34241820e00d400e82a883d70a8c77a410781b20d6401a801d0ec61a3c7e740d983d6041c120876301b2162472a4241820e00d400e83a30481093622d845f05821164045410783d60d6472582a303d6041c1ac8e98820f00d400e81cf03be0a3c041810683d70a8c01a801d049a16640f587631e02077c33f84ef0bcd09360f58035049a0a8c1ac8eee849b0074151854d01020d1c81d8649039e15a40ef828f01d605fc2bc880b12e2093c09686811fad09060ef85e683d700d400e82a1006a00740e7854d03be0a3c0f583590a1a3bc20f5c07f020f15e416040d98546394a01ac03501b2041c74482a303d609f431341eb9dbe0aa47dc410781b200d4083824104fa07aa120c7631d2219fc22d8e48820f0a8c01a80d9020e0abc1f9856903be14e42d780050bce03ac582817f04820932157c03501b217642f385af0b0509063758ee683bf09c44fc4107806a03642d7837c81b300d406c810704822da40ef424184e227e429d85e681b309f406c8035039e09c42a689f9047209042828ea284831534151832d048235bc77b8ef3091619fc2854241891e2254454848b071e244c7f340d984fa03620c3c5770e450366151803504e227e42f382af01b20e8c72940d98a9a036424788bd112a09040c38bb9230e3fb2157c54d0542126c1d18678849f1a047f742418cc637020c3c5190102090201ac03506b2061c13e86568457146c4ea418785460f2c00a8019030e36b45268e26830f0f2c00a801900220004138854d13f208ac0c38a4d1c5e229433f8376830f36bc6d88d6d0cfe0eea02dc05b030d00d601a835905463a4c2a68e9b1d3209c44fc8e4b1cba146c0f0c1e1230d00d61ac82af1f56036412780351b5a3f248118235010216f2286c48f07390abe15183590ec60abc7d88fb31dba146c13889f90f963c82157c6a301b319241388571205e08cc19a82af01b21432351c27113f2073c1278035204608cc11a832104560a3c169807f1dd616f46b6455b807a1924216855b180912e6444889509711a862be87d481933dfc0648eca8d2b09bc30e81468b07122c3944401800e10ba1b5c02b08fa0dac20044d788d2141c2b284d6885f2254217436d8d82236c34a8c89190a0db42c140c98a320322286c50d03251a6603e8dca828f122c0408221028e0dc2345d1831d5119e633f8e548cc7020424585770cfe198a0b8c41b02e117ee27c81208a77111c00a80190c7e1cbc69e444f889e17ea1c7c48b100909061f98efb1ae621f42dc41d383a6090207cc0f90a7504b6040857702590c2e2bb867f0615000e001838e80f301e433c467d8aba3d5a33cc0d70f9d19d600e80191c3519a67ad801b1c09195e00e80151b45194624081aa8c9f007400c8e2481df007407740a7814e0c722dec5bd16c9189e00e86268c7f006400a8d488c2f185c38c4627802a369230cc46f0591181604186648be3020c1bb45ed8aee0dda2f3c649007108e611c80388bb715e412d40d581aa1f3a2eac41b10c901b6076801f00d9169603e82f48b2b188423f4585804a0f220e3c6db067e21842f481c722d216145be457581d214a22abc0711e9114be5078f608a5701f41ee44758da61392202c4750809076e04081da8a4b05f41e045118d9e11fa223c02b088d13c603d80068983104c26044e5802e1054260c2f91ffa0fe483780748967011489c8222896318a483a446b8a3220b222ac08302b5112e319854887bb004c1ee443789f244ea21ac33f110d10ce0fb83f4885f22f421a420f841e1f8c28b8eca883f0b7c3a6441d9c022afc6c6440b8daa11aa1efc3ff0671079606d81e487bb106c34543c786961a2c80585070f860f7a1cbc0d501450e3e8568a38867b15e42d1861b06ed0cde1088e468617020417ac4b10cc50bae04182f685c725641bf42418d82090446d42e1809e0fcc171803880df00942178037009e444c037840a851f0bb401c418f804200dc02785f1086e063c037c5db051e182c03742cf80360e4a166c04f06b2) (ReplayFast.packedGroup 6 0x18b453e802f0c5a0f2c0c1832703de09bc81d8187200216ec72a41879ae6061c6ba41d5879618b453e83272076075408e824083ab073c1e5862d14fa07bc193832f20ca23040ea8d6d0cce36ba120cbf50b76137c77890791fb508ee03e837a847318cc25a8406845b161c30186f6845718cc1e58a7d0a85088e832842e813f140c5b383030dc2262c16e83670d22027a106c2d1041906c61e5821d045618cc1118f631d923db403b8a7d147e3dc40d88d8e844700bc111821d063e18cc05485770cfe08e40f5822d1c0108e66ec822d80fa0dda115c077035309dc0d44223879600bc03b8f731d9a08747b5851904ee442c705807d03523de41ee90011b2906a60788633005e2cf48e78499087210ec0d4421d80be01da106c84d056d082e03e86a884073abc72a866b1ccd060e17c8183064d078e1598e42830740ec7fe818283bf00fc08241db846608ec19d819281470f2c051419580fe08aa0c7c0150b790616320818e812f013c04b40cf8c7e033a03cc01300f1058e218866881a7193c069407180e2082a09fc6cd06a104b636a833880db00cc03640dd809e349a06dcf4d01670a9401a40afa226058a04fc55f030901de03b80af1cde027c06d8077015e39bc04f87dd0bee0c341a0804f1cda09a41e786d7230639c473980351cd234640288193045a0bc43d68e750f0a391434680b3106a39aa04fc0771cee027c0578e6f009e39b41e786cd230639c433f80dd1cd6207c1cc40dd80ee027c05787031cdd027e03b8e770cfe02bc73786db08fe395c2be808306ae11a404f84371cd5027e03b867f015e39bc0278e6d079e1b6c8c18e7105f620f417c8ffd08fe395c2be808306ae11a414686091b8e141c443824b013e088c352869a81730c8410640af8ec601dc73b80af00ee19fc0ca40af80ee39b405780771cee19fc03b82fb1176391410885fd1ce902be03b8e770cfe15dc05780b90152076a05cc07704be39da057c0771cd6157473940778ec602e40578077010203747ac8f63012e0b8a06ec31f015e02e403b8f6301ba1c5c6c740dd815e02e406e80410152033a06ec0af0172020417140b98ec600d405c80dd00ee3d2c18f812d079a03ec4038556825b01dc05c80dd094e0cfc1478321006a3d5414f8ec281bb02e401a8f511eaa15dc33f80dd0aba3d2206ec035017201dc06e8f54823f02a46fe40dd9e9619fc1e68ec301ba047c7a940f18c6604b205cc07703be03c405c8081015e12147ab813f0036005c0088e011b1a0ccc1ff85350272227416c84df10be044c783816b0af2194c45b8821098a055209fc007117a168426f83c509963c1c2b2813e81733dac36784a708fe3c1c18f8f5703c60ffc700801b0171078e03f832106723da41158ec6817319fc2bd87fb05be129c1908081120a0d2425e8845104202e20efc0f10c8e1c0205cc0b902ad03fe2bb800705ea22f445480090a5a1192051c3a102de11f40ba80a301fe0b0a078c76301e1036606c8a7c81e301dc07881df0cfe15dc0f1867d1ecd078e03b80f103be19fc17d88bb01020ee424181e306fe43ec10485071449078e042807701e2077c33f82fb117602042c383b9090e12342b6837f21f60f5c2cf853f19aa334487841df9ed63df47b084e303be034c1c941df9ec2139c2978392825b11e4280889681e3077c09680af015203c20eac1e309a103c60178e0b0c8e0204101863306ee1bf46ca80f10652001c7fc88d1117a132c26f913b0d5a437c58c84791ef210440ea42039c1602042b28177221a3654078837f08b214943cc41e3805e18cc323842d0d8219dc321836d0e9e08fc10e41df8102097a096c0770102097c7b54077815e01dc09687631ee619fc367847f1e12149c1c7417b8e6a171a0bcc5191d8505961a084a6829715942bc81ab068a162c4db413f868a4642096c0af00ee1d8c09f848b025a41642888176827f1b24206847f02ee150476641078c66159a03bc76300ed02a6319802b08fa221c12583f101521a6c2db835f0f3d01de05780770816041c09f848b01020ee47be84e30d0a3b3209fc40d1ec1041e36a847f1e1201fc4ac817701cf122c1b840dd8c6629f203bc107015e01dc0968107015e037428b86eb07623d8203bcf591ee22564245808106aa0dc43e3846f02ee039c701807708fd04b62068f7e820f02bc01a81071eaa3d343758f52820f02bc2458081020e3dc41dc8f7e820f112c4ac867f02f6145c44888952076419447c811913f209645f78ecc81cf3db43758f7881bb3dbc3758f7c815f112430786db009e02bc7b5867f1eae0f3c23f8f070afa0c9c05a86f110463804234888704960e84190832b02f2079401380b70f3e124433740af8ec602ba06cca7b029502be07380dd006a02bc07383cf0da6460c040867f1eaa3de406c841305be0f1c0b283df01a5039e05786d3028d037633f8f6081b3122c33f8f790826171c37f888b04b2402c88580c9852a382a03bc6c10c3a221c125895d00ed02be05781070db611fc1e7867f02b63d847bf91831ef2104c4158ecc815f00d47aa867f006a3d2424580810f8e3d3c31e84ed04420dc426b835480b719fc0a34035806a0374151805a807b0bec2918552806b00d401e82a3015e036473740af815e00f401a81cf01ba0b347b140af8546036401a82a3027e00f6151854d006a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb2033c3bf0c8a18f40b8818b00ce01dc7bd8f7d0a2e12ec448903b04ee07ee47c861480cf062c209876303e63fbc0338efe83171d8c7f5417182e216247f441718b120efc7bd801d0431058e0b181710caa138c1df86470c8a01dc0ff8f6903f636340c591a683ff0efc3228413041d05c60b186470c8a188c1df876302e23d8c7e68fcf03e60e7483290731dd105c61df8763082605c40ff8893107a0a541238077049f2afc7014247882600743068a6909d107fe1df88e505f619fc4ac85a91fcd05c61df81e90ec605c44498413107a2b6c32f417191ca0bec33f89591b6e05c47f34163877e191c322863d02c63db47ef8fc903fe36cc0f891891de507fe31e87631fc2191c7e4802103fe38c4237807d0cfe0d5424591a71d3907fe31e87631fc219147ef86471f92188c310867f05f6224c55f8e9d0916244c0ff41638c7a19143238247077e058c3264247877e188c32a80771eca3ddc55f857f1b21090674180e31c8d08e68e68e14824300bc09085ed00fa383a116cf910b423e520c8c3ff0dea46641238190844f0ffc096888683cb01146b541c1808a3d8204dc077002e006c20e4089874a135435d40658ff6019404d810900420702032c4a705aa022427d80e500ca046a0acc2d502b207920ddc01d03e612e482390650bea06ea111c1f30e2218aa109c2cb0325037e1e784fb05aa18c404d8a3f0ac2037a0dfd1831ae1049633f81be808718d412282730086322409290048407212c10341ffa3063bca0fec1f708361bda018c031079107d62be8a6e83d716c43eb41e38cfe361a0efc48b0ac5061e01682d1038a0c940e5861d056e0ad4195819b0622061a0e5c02d05a2071419282db0396061a0edc05103b50716825824303ea187431781c516a608bc15a830f042645fa0c3c1870335072e01682d70636072a0edc1db045d077623784a8836f129410841b180fa09920c3ca19095505ee16d914104c203120a1c48b06fe0d541ea817a8267194c18388f8822700b416881dc819f020434c40c585b607f48a0819280c7138c1674059805e13f458c40458ec6018c27c8045193a174c42385df005e14a42c780e90b6216b408a83eb00b20412031c28900c502f603e8e2680c70c7c0678133018a018c0c381b1079600bc800867f065e0c0483288a3028618ac13182df02260a7405e8df3071e373a089d06509a60964823882707fe169c117823320ba000411a8321066a06dc0c982bb02720ad4089862102d600e42be8154828719fc74e826f071e177c79b40cf8362061c06281330cfe0cbc0a180a9019e169a0a1c3fd1b6504ce0d88187018a3f840f98063005e0f2c0998db720023a8c2458ef708f6102c7f34133802a08ac79d808306f61e1a062c063030e06c406280a90286077c1e5802f200219fc1f9832f20ca07fc1318133077207ac43e848b03c507fe2bb867f03fe04cc1dc848b0c0e3a9a0ffc5df04de060c72741df879600bc800867f0c8a21ec01c813309360ee40f580190916370a0a1c1430aee19fc017832f064e419481d81ff03be098c31981830be2359a0ffc0150456126c1274143815219fc01783cb0daa29ec3228a7d10f600e438a885109be050a0efcdbb042235c2062c1870362018c01783cb018a400405481df0816080c319822708be088c1168579080207fc82c422d9e8a155476042238446098a113ce411d5e006403e848b01163c02101c1b100c6102c0c381df03e60f2c0179001065e419413181330406089c2b58f46844f15e424d837103ff00642458dd683bf0f2c01790011c763aa400c807d0916022c77e40c5805e02a40ef840b0c6603141138dc11aa2117c00c840083bf36f471d8015045601f47a0857903be096c7f640c5865e41941fe82631b82170c6c34063863e018c0c381b1045a00bc1e5910d1f923f3c0f9867f065e0be43a1904720ca23441318f2d0de211a40628e27168208d411c40c581b23ba41728fcc80c706c40c3822d070200bc0318fc91f963f3c6d6867f0e2a08ac222861d1e5a3f34378891b0ded018e0d8818707020f2c02f863301e202a40318a7d053a033c0ff867f065e19ec3a1904704b20b7c0dd81b913f20aec11a82e105621bc406289dc83ff3bdc0ff8fe6845b09040c381b1005e0f2c8008633015229f4886825d0cfe15dc17d832f0be222ec832825f03e6098c0998f33045a3cc2131c59b13f1097e7e982111dd509767ea8fdb1fb207cc4f58ef08483061c0d8840b0482097c33f85770c6600bc19785f120ca09744fc833104b209d44a28ff50596107a12fcdbf1b7a37040f989eb1ae909761f78d7c848306c43198015005e08ac120867f0c26093a120c0150bde0902127c0390c421c52120c4030071050e33f80830daa1bc417d846911760fac87d81430a0e1cdc16f82f70c5600646a541df8af2020c00a86df078a0d2437982bb1042435c1908306831b19fc1374187831a061a0eacb3d0bc2473a0c3c1d503be07540c381b1049e09046d6424f879618b453e84d084833f3c33f8bcf05f6096445389f904fe28b44024187830e06c2063c02f0d5a13f42808495008e14c438e8373018d061e0ea818703bf0fcc0e781a903bd061e0ea81870cfe0f2c3168a7d005e0dac2688e2f1b6201f4131836c845727e419f8259046208d464541d5887e08aa0c3c1d50796) (ReplayFast.packedGroup 6 0x14dc1be408b8002192431e803301fa04440838645029209ec03e81210c3602740178ed90306022c22c84428293000424280fc82430064242827a813b000401980fd0222041c324809d1b9200641268e46813b00cc088806701fa027428b8621029601ca04ec0330222145c000806701fa188c310845f024210440a5827723321bd426689b7064222dc0d588211146267c0be86ef013a101c00886f2813b11a404e82c708c10486019811100ce03f428b8621029613343b488b4822303f400081070066019c07e86490c8e383c03e86490c8e3d2c00c86451f2618840a582c11da103f601980010c8e192430d80fd1f2a15b426f867f024103f6000802f0066000432286490c3603f47d4867f03063b6207ec03300ce0004324861b022203f47aa411181fa052470c8019049a3b6a07ec67f054d026e23e898b0151019e144800080670004310820d0c9200cc03380110c8e3e3400086230c36036c00a8d9b147e39f40c687631f39019e01986490c8a191c7c6853700ce3e743d3837d1cf9019e32380330c8a192429b8ed30c7a3e5c7cd8f8d000219fc2a28221083639f42e88d9a80670114000c64500660efc04d80fd00023d647dc87631f7619fc31582e51dbd000604d864500660efc0888f5f0ec63f1c6858d090c8e3ec407e80670dba19fc2bb832f0b4e000424441118c4211fc088414d8ec63eca088c11101360efc0a687631ec1053608880fd013600cc3b18f2b03e619ac773411181fa026c01980670c8e1654088867f077e3d5c1598118822319fc275862a81fb026c32386450c7a18847df8fad0ec63f040c58fb5019319fc159409b8c7a188c310809301361d8c0648fe1073a11fc1d58f368193032401986230c8e024c04d80670ec603f410c8fce81fb07cc310861b0826180420985a70d7d032604983bf0c4601dc0648763049e0efc31e80931eda191c7b186230136256407e40c98c8a024c01983bf1ee218f47b686471ec6363c2f1876312b20be204dc3bf003a094c04d81e881270efc32286230192024c00e84a1022e026e55f80768127026c06483bf0c8a18f408880771eee09dc049910b1c110446019876301360324322863d02223fb433f845b1df5026e0648033077e191c322863d0c46026c7e983bf1ed21d8c10c8fda81931d8c3238033077e188c064863d00ce05347b280771ed6466451f8577073a19fc1908d8d20ca0be42a381f70842331c468870d0cc1053632383bf0c46026c31e8621029a3f5433f847f05f60bac797414d877e188c04d81f30c4211fc3fd82df0c56075c33f884505d6100a04dc01d0135032601980670a2e053420984bb174a222c26f90251192032432c81f30576198439e85ca8193053425d88912076222c80584130a2e0efc03b86f504ee053c12585890191053e1df81fa829b1d8c31e814d077e053c33f8f78829f188400e847f0c7a053428b814f1e82117c3b8415786560cd44a2414f8cfe053628b863d0c420e643b1847f0b1216747a040c18ec63f52019c6470c9200cc7c08067029e1924323813d01823e541a081a28183191c324861b024e1bc470784692216092c2ac40338182191431e86490c4205347c48f850a2e11fc7898579010623e445a88b71ffa20844798bb91cf2365c13b919900660c841a081571f1605f441989de829b019c060814d02e2191431e86490c42085c2c4847f1e3d05c6310847f032d05363b185790c8a18f4324814d0826058c3ba8eda82c719fc2ce414d829a3e820a7c62108fe0bb20a6c5891f4503063248f83029e19247c1806700360074708891501b5019e324861b00ce03047c1814f003600740a6414f8c92191c7c6863d1f2e104c48b8e7d0dea092c0498e10829b036c0148e108183019c060814d0c8a19247c485170c7a3e147c3814f02c6365c0b88071049a3b3a0b8c6490c3605ec1458f8a82c7145c14383f503923d220a7c6450c923e2428b863d1f0a188c310861b00523d241438d971d9e1d8c23f8a3f1f163c4c73c891f03290536322863d0c92188c30d814f0c9a006c00e801702c6384c0a68e1682c70e840148077006636220a7c6450c923e9428b863d1f3e104c25d888b1122402c81d8589052a23e47d38e1507ca3c6a060c64900ce191c7c0814f1f2a19243238f9109c619147c9863d1f1e188c31080c11e96007434f8d99004211fc8008f151cf601fc0d78ed0818319243238f910c8a3e4c31e8f8f0c3605ec0168d9907520304149414f8c92019c3238f810fea3e42033c6470c8a18f41df8067029e058c7ab8fad1f623ebc0f989eb1db9058e03381710ec63f140b1867f05f1058e0b88067077e3d743b18fc50c7a3ef40f986451f863fe42f1907302c505c603386450c7a191c0a781710ec63f0433f863d0ec63f043228fbf0c420acc0c5c47f1e4905c6311863d0c8a191c033814f077e05c403b8f5f086628fc6c5417180ce191431e8647029e05c432287631f8e188c3108ee50b5e0e6c23f8da91e5228fc747891f0b2d05c63b1863d0c8a191c033814f0aaa10cc773816380ce191431e8647029e188c0f28a3f0dd639220a7c3bf1f563d647da8fb91f6e155476f40678c7a0efc323864502c6019c7e58fe31fba3dbc209876303e63f9433f830905f223240a7406782c6191c31e80671fa219147eb83bf1ece1d8c7ec81f3036e)) (q (ReplayFast.packedGroup 6 0x840ba80f880631b3436e804f1cf60f3c73c885309ee161401883751aae01dc283854b20ce39fa033c551000604f40278e7b00d61d8c73f82fb112614a4033406b80d6013c01f806f020a39e2037c003009e39ec03584751aad01ae03580cd00ed01ae1338e7908a239fc0278e7b003a1b4c02640679cf2104c120404d80061302021c37f00071d8c035804d0cfe01bc0d7809b01620f3432380031f16019c3408fa6800701bc02681af0136010c10e80d3000619fc03580b100be02340408007117a191c0208633088e386402c80f1005e125404380fd03f201e420888e112661022043c647010e031c2168542808706bc33f806f0112010c7c5408980de06bc33f86bd1c32091417f8635009a026c00183d10b22074c07e406b809a19fc037804f00d606bc7ca406b809e0f3c026806f00061b5c240854d1e2a460c0418f8f00d63d2c32d88b080d7013c037804d0a9a0f3c36b91831f1e000c31a86bd1c1e164441a8f8080cf000c00b864c809b000c026801700cd01360d7867f00de0134261806b01123b6c7c58001049a0f2c31990751f510226035804d00de02241f286bd03560e8c0838ece811301ac026806f01123b3c706851900fa0ba422c86f2811318cc1e584c3018101ae037800300220054009812100d637f2026c06f0006022400980d30242384402688351c1904860698003002a01bc35e81071e91034e00180150cfe01bc020819f0d7a3d52044c67f00de02247c58f9d0aa2034a071c2891ea9034e33f806f1db618cc43a8fa90a46000c07e8379027e1b34295827a811301bc0448ed304d63b3a044c00300de02247c183cf0dae12048c18f131f0a020c1d5841b0b72225424180e303423e22044c3cb0c6609ac060406f824201bc0908003002a0efc04480d282431d8c1df867f00ee044413b89f90232020c0a48f6b024207020c6c0010d0104be02f8a3080cf019c22b800280cf019c00141218c32000a021c2450c66000c020809f05b6053c02140fd8cfe3e8a069c911000503060009096816319fc7ce409b8cfe3e52046c67f1d0901be115800280cf105422782c88067120c04683d880071d8c03380cd031a19fc0378003221a00ca044c08302b500ce0668077024200cc060883100320074717809b1f6500ce0ab83b50c52022410d812f0ea60c64189814f04520ac2001c0fd091602c4037867f00ce03343b18157000600cc0ad8ee70a1229ec7e34033800603f404080b100de19fc03380cd0ec641b44fc887b006609647e3846d1dcd000e03380cd02ae03f4037867f031a01dc3b1801d000616640ca815b14f60b2c28880d30e9a3bf41878280800703f4245806f0cfe1d8c001847f13f221ec36d82591fce12dc77b400380ce03340c68077003a055c07e808100de19fc3b1815b0006069a0abc1570115000e0cb850700ce03340ad818d00ee007407e808100de19fc3b183cf0aa205c464e8efd1a62137c14b848f0a1e147c14d8fed11fe0c143228002834f3bdc14b88311fce069c7f0419780ce03340c68077003a0df407e4195891602042bc848f078a245c45483d281fb019c066818d0ec619e403380cd031a1d8c33f807700de02c474880fd1d4600741d1864d02b6144475640fd879e1b6c0b8868a81630114037c67f035e1d8c07e8f8b0c66019c1e580cd031a01dc0588e1900323a1453e8edb1f520aa47ca864700dd03f63b181af0cfe02c403380cd031a386423780cd00ee0064742910d1f2a122c86a8fa30aa23e742cc8eda81631d8c0d78067019a063433f8e8500ee221c885825901363e2c00e833f0162056c0278edb093a3e52058c88706423a1419f80530161022e118823304920142044c1950465019e0cb83bf031a01dc3b1808903c611fc28886db01fa19fc045806683030aec20f4089811203f40008197077e063403b87630cfe020c2bc808b000e0ecc4188895115222246de81810d9e019e6df864d00cd06063148197077e063403b867f01161d8c6b28087030236ac6d88adb09160f4a07ec76312a902260cb83bf031a01dc3b183cf0db6460c33f8083011603f4044415b82b607260008038832f06bc3b18196836f386400d8f8a835f258c05941a3808a368a0cad1cf0712251410d819482970e240a54195825e1d3c0a5418d84ee06340ca819b831604e20cac7630cfe442c6a8418d8dea08d48cc833504ee017c3b1818d159a04b40a580b30ec619fc6d08d951b6236f40ca8066832f19fc6d0419588de1d9a0c6c085027328fc01081388317466419a833f0cd904e6312810b076a11fc16581388217042c119804b056d05ee12286f482e31b6c0dd41398272066a0a7c225190a236a0a5c1d50f66473a0a4c0771032382a090c08100fa3a6c40c8e2e82230efc10e40fd83e607c46de40d3a0da1ffc4fc408b8ec6007400a8067808a36aa019c67f0496034a000c001008a019c0458649006604443228f530a2e18f47a780fd0002191c31186210c3612147a8873f0242053c0a5814909be0a6426387ab11661e0c4658cf4829718840a5414f9e9e3d4c7a8873f0bfe182c15584730a661d546c48bc917ca114c2ea41218aca04840a4c02f21be10443ba8ec2824315947a78f53005e145c03b84df098e22d47fe8bb92002362204ec6210c361a72045c6490c7a191400080fd0222041c09086470116) (q (ReplayFast.packedGroup 6 0x13c7cc85950bbe030c7a880eb0062020407886fd01fe00546cf40f1819a3e440278f9901323c6c2ec8fa70aee0cfc7c38087110e3852075c003019a3e440278f9901323c6c2ec8fa70aee0f342ca90110076004407585a51c2903ae06682f31f21033604c8f1b0bb23e9c0668f990b1221ec7d240cd81321a5c78d40998006030c7a880cd1f0e3b5c04c8f91003a0e8c7cc845d1c2a1d8c7d3857d00061474073c8190061026676b804f1f3215e40668f870132021c70a40998006013c7cc8579019a3e1c1e680c31ea2007404184e71b3e0b04003834b1f4a192c36a90a90c2202647cf40cd8106030c7a883cb019a38540738f990af203c46cf80151dae0b0407540f181ce3e640668e1507963b5c00183a1147e00dc018846b1f21039e00180cd1c2a020c027860f1f223e9c0738d9f031600c476b848b071e0afc45086a10ff212fa073c60f027a01042ba40cd8892000c7cc80c31ea20064017849681870a24001802d01ce38540618fa7064a3c6c7c381f508de227c80580cd1b3e072c18e862f1f3d03b62bb8c25024903ae06c8fa481cf0b440e240e580060512065c003030502c63448be680db000c197406582b20192025c07b0085007e0c58030801b007c00780058c3e00a4025800500da0032050c003084d01b616f806d04b202ea036c23320ba08bc1c184fe801b001431282b904aa0ad4006801f066a064c079823d014208bc0808214800b0b2c1de8623016200e41e78625056a0adc187806d00ee1d8c075824b000a15e44c38979036a25fa05dc00303b1001604180030ec60f3c1e583cd008600740028e8901ce3eaa034c0030935012e31180b10072012c065807700d2007c001803100fe0c841e783cb079a02b40bf80e51f063e3400e848b075604ec1a688a902d61fe488280bb08d20e5a072c3cd07960c8405680030af211ac169801d1f01032e02580b101960ebc1db83bd05fa19ca065c62501960ad4036c0e506220c3c03640e58706007c574819306ba1dea065c0ed001a0d6c0658385070e064a065c317062a01b2025c623016200e41e780690c4a007c15c82b7061a012c06d80e5006203b4065812903260d8c1b2877a81cb0f3c03483cb1f0600741e68f8d0006122c0418625056e0aec1e78069003e123c28e84a3115215940298235220a05a423480f30149012e0018625056e0aec15c8623016200e403483cb079a007c0418579015a03940788f81003a012c018815107c611dc251404b861a03b402580cb801a032a078c00300d202b431180b10b7e00e2072c00300d2188c0588039079616747a440d380061672065c38b071a032a025c04b0ce5031e0018081028502c6312847e80d3187c3118069016500f6001803c8127000c102865c80df000c11b4059800604d2018c0591cf200c473e809300de1d8c3fa8e848127016473c816501263a1202cc00300b239ec017809b0c6e00c40588e7c8137026c03740b18306391a057c1b9204a028e00183088137000c02c80c7006239f401783cb0c66181472c8b8701463a1448c85ec80b30c7c0378e47013639fc0588059015e3a0a04dc00301363a0c2e080770daa0bec1978717208e355c3db837b057617a42a7409b800600bc0188e7d0e120c04063809b064e0cbc4108d572076411c06980770f6e0aec0728e850686307472c854f064204ca072c031066e39f2069c63b0395031e7418e7b018e355c00180311cfa145c2ea8e7f005e000c3168031054e39f2063c003006239f47418e7b0a2e31c40638e7f0e7e0bec1938893117623048908e47048241e41088419082e15bc2708bbe8137000c0188e7d06a6137c04d40c79d06031c73c80d31cf60f3401b87c90309034e00180310bca39f2063c0311cfa2fd408e808d09be39ec45d916b1c8d02be00180310b1a39f202cc003023a355c058842d0c5a19040188e7d02262f9c03b8469002a250c72c8059123203fc3b18e8480b310b40178ab70a0218b45f380590c82101407b80470b6602ba058c4df005e1ab204dc58d1c8d024e1e880311cfa026c74185891cf60f3404986808137000c0188e7d013639fc72387ef0bfa39ea04dc5810bfa39ec00180311cfa0da4723408d80060bea02ec00303dd00d62a8805d006a01140184035806a148402ec08d006200d4141808d0062017401a408d81360b7c06380b10119031e06380428163071c05840c780060efc03b801d0c563a2a04dc09b0162000c1df807705f23fe415e83bf00ee3a2c060c01d008502c600183bf00ee0c2481286db03da088c745839f1ba1026e36d8861011b0efc22a4089877e01da037c3bf006a3a04022806e810f000c0c4406f8006021c74083bf00ee01bc74b832f208e419488685cf1ac1021e0378e970fa200d2037c06f1d3e3a341df8077003a01ac728406f80063a3472883bf006a01dc740806f1d560b9417d8523065e18ac44983fb0c2e419475284830f423fd431e84f480df01dc01a8e810da606ec2288ea480d7000c22d406780060e52018c06b00ce39e40188763015101ae0018dc900d6355c009891906fd01ae00180671cf201ac0278e7b05f6224c0378411048101be27c802511c1019e36d806b009e39ec1e7800305f6224c1208413230639fa018c00300ce39640278e7b00d61b340188109131a039428380770ba613cc1cf8d571b92) (ReplayFast.packedGroup 6 0x3ec0f380af046a1bd4018848b0249016e0128059007a01040148e0d0256068201ec0250082054c02d86d7007a136c26e80750926126421240758dae136c13b86f5043e46641e780750f561ddc1b7800f10220f9c04e80e080eb1e0c34386b4807b46642b2877f00ea141c26782c50ca2020c03d8483007901ee1fd900d01d500f613b86f52332092c01e40758dae200a02dc02502a609dc8cc8041011a224c27c802f00b6188430e86d321be10441fb83f90906141c35b816d0879016e01784f92102066426c815d03d500f635a817302be0342012c05900ea01ec0128075006200f403a803100b2122c02d808d10ea224c7c489131d9d0096018802502fd01ee0188d970136002c02d818880eb01643388d970db611fc3b1857480b3031c01891990dea0c8411a8059082a005c07c806d01ca05940378075123a411c22686d70d9a11bc03081bd0016026437280cc80b3031c01886710dea0f4403d8d89048604ac02c407b803a016606380310ce215446ce86f5020211bc02c407982f600c2030c24b048a37f202cc24b1a85015e3b1800a807b002c36b8146805704dc0a78f12804f04dc7c04023810218e200fc4351c21002e0138f8b0046007c0158f55004e3e2c005804f1f2a0164018848b026a070c7d1402b804e01ec7c54027803e002c0278f95079e049c01280a6803f03d476d800b009e3e546d080a51f16015c7d1803d01d23ea2005c00b01c6002c030801f1c3200640d0401f80163e74015807880173e2c7ce807b1eaa008c01384351f2a002c00f407b80f6028478f407b886a008e70c807d004501867ca80cb1f3901660c5801f814a3682005c01f0016026200fcf1f003e138c01180271f2a01647d48edb025207347d1402387a206dc021400b8046002a00fc07b00fe007c70c4027804e04cc7d14027804e44340878da0804f013c7ce82f3006210d478f807f004e138c04c84df122a0b542538f5502360c8400e816b00c23b6a099c3cd0742190476d804f079a00dc01d8da10062005c09984b11f5104ce0408f9d02660b0209fc0830bb504661df8118820734bc055807681cf06cc01640a7a00200c2052c017082a02940d28e18814b005c20a80a52216092c13b80310102052423488db0b723e8a052c48b01cd01e603c84351e3d01e6053802f006202946d0807902050296018807f009e3e74017803702b101e603f81f9031e08d403c8e1902de11f420880a480f307e40278f9d00f2104431981cb07d900ae0158a491f2a032e76d80cb1c32146426180fd20761334099c43500a5032e31981331b4200940654133802601f41ed810380ae3e8a053c015145d015e0538da100ae040c7ce8f1f0c5a04cc0cf802f028904ce0158029035a0512081c04f1f2a18b409981a90061029e5fa80a709f23e72053c057027e3c7a02bc0a71f3a015c7ca887b1f5203d42e88423006211a408140f5886a067c0d08e1880af21ec02b40b1890603d202bc42d0c8218b41e5906d14be02c402b40a788a210d470c807d0e06023437686a91b41022600e80fe805b0224524802d026e022452480211b12009c6fe803b08de029c3208192814f029c7a741378c8e3b3c027815109ce1d8c09b818702ae0bcc0184187830e03ea0abc081009e3e0c16082271f110546706815702a244346cb415180fa013c7c180130ec604dc0a841579c1a01f40278f830ec600dc09b812b05823e2453d815681ab006427840a581aa02920e5c46901fd071e482808c838b020c0ac41c1886a3832038c43500e1053e7c0814f00621cbc76741698af205a20a7c6f5049601c403441438a320782045c2450c6a08940a783b506c2022a091c1bb086a3c542bc814302463e020ddc1bb122a3d2a0ddc43503823c520a1c5fb1f1a050c0dd41c181423e040a1c02b0c66060a054c6bd1e9607040a18e7b0db602a412b83ff0fb60ae419a82128153183c7ca86db056e17a41908f151da2144c00e80a91f01050e0c581431b31070604181bb886a3c520dcc0db009e3d2a0d3c1a7008506d623781008247042404c40f58076013c09180f5081d06c60c48030835f004c89b409b8dae1c0c0a3809a82a71c0c04d81278c660622003c00702a5035e2f58e10811f3e0c21a85d9064a16542ef8e111f3a036c0248f8d221a366c52e846f021a3e5c0c980dd01ae023c4e283a680933e0c04688a70092384421a8f17071e039a024c08d114e11bc09380491e2e1ec401841ab9c2238343fa8e18815b35a40568a3e834f020c49141a588de01ba0a9c8a901e1000e00181528343000c44141978006077a0cac00303f9029e00180a68327000c0d84189800615220c2c0030cc9060e001860482ff000c34a4175800608820a3c003028d043e001810e82d3000c3034165800613920acc0030679054600182f480eb000c03a40b5800602d20a4c0031a210516001861280e7000c03941438006069209fc003099104f600187148277000c2fc413580061f1a024c003009104ce00184ae8253000c3f741038006040a092c0030a15048600184e8823b000c2d141138006250a084c0030ab9041e00184408203000c25640ff80060f8a07ec003064d03e6001830081ef000c88240f38006118a078c00308c903ae0018466819b000c3b740c380060b9a02dc61d00b5026600180991e3617647d380cd1f22)))) (q (q (ReplayFast.packedGroup 6 0xa40b487b1005b00441df81c8805300a401681390052068a016c18b034500ae1df80d3001500a61df80d3004f1ec40ad4025804a28fc2e886250c46062c1df80271ebe11fc07780690071009e3128623077e009a012c3bf015636bc02280251b52188c312802781a611fc01c4025877e364c0228da9003a01ac012401f808a3692002c675000a195a00dc43504110046003801b003e00441e786db004e04f40a38035147e0792013c007003e006c0b886db00220f3c09e8147006a19c40df40259ca628fc6b94023808a3b7200fc551000e011400880070036013c7758edd03e604ea008c3bf0022020c34b815a8023010c00d801d00220efc02783cf003e400400780fd104600d40118675029a10d40ad857d017202da011c6db028d007e0038045000e0efc10481cf009e0f3c1d08819007d006e1df807704ee442c00383bf009e006c70080b5008a3d5a00dc3bf0db611fc0ad808300ee09dc37a8763079e003c00d8a3f0412007c30d868300661aca00fc01b000e0efc0078077079e28fc104801f0db629f483380231eba362c7af81951eb5008e1df86db02ca01346c8401f877e037c03b401b877e206403b400f808a001a005c43502b5002602e8007877e02cc004898d0012144400780070056056c3b181630015003e18f8008800f002418f800680130024012800f1f060efc06d81050036005400c8d9b00aa384200dc05b001200940078f830ba2366c0048025077e036c046806d07563c5c11d801e801f0f440048007804a001c02480568013003c004801b000e3c0c2bc817900e5006e00780230c6a00a40138f131bda006c0d340278af2001c12286f5032e00c2011c0070c76091437a81b0801f008c004800f051201f400380770ba21f4c6c4800b002615dc2218ec28047003c03e83bf00e2010a007c0090132003c0e082890bb2047a007c06110361fd40054009800e06cc00480150032003c03880270ba2008c018851902e9009e21a8d42801f002400a801d0366001c0ad85790ec6002c0cb8143006200ac2e88d68801306cc004806902b500262ec81b30012003c046806902b6082c011c4351bb5003e004800b000e02b43318030801301ac003c007001204dc007803b006e009c0818447007a001c007803b00b500260038009079a0094011802d031a0262011c027051e001c013800f020600741e8803b0062020400483cd004a10d4011802f0582021c70b85d9035608e2017c435004600246ed82510a220262016c5790211003e003802d004e003c147802f014204da017c027001e0a3c0048007005e071201ec0150032350a016c007020a00b2011c0090aee008a007c00f00471764005400f800e002402f8031004a00041e6800f00220c2a004c03d020a008c234803d004e001c01280db001200dc06e8763197e3b4c6cd808100163e5c00a8721008e3c5c28989fd031d011e01285df07da104400f8a5d168214f40d74023807a009c003802501b60f340288037007603743b18d9b0102002c00a80531e2e177c19f8595004603dc07884830aca29f41e0851113f23e6c0a0887301321abc02386b91f2e1c840494023802a008a029c693040d01463b18027004a036c01e8b131c22001c1e680510062014c82d8d9a80a7006403e8025055a0d2452e88a300a603c2028c00b004e009406d803d1626384400c80070ba216d40128e1100fa0d2410188a31e2e03cc2ca80b0807b009c0038025079a04dc04b803d00a23c5c04180590ec6002c10388a3069e44346cd4059804a11bc1d08e1080a30094047403d826e009401b80dd0ec63b4c6cd808100160d3c451803d011e3c5a01ec0250a260fa406b4027800e0a240734007804e00947c680071f0200f423781bb1c1d00f601e8f15004a3e340038f81004e0144707891501123d2a028cf8d033a041a01ec0071f0210d4707801b08de009c36e80251f1a028c80583e109be12a41164007804a3e34013898b08d2140c36e8123013e08b47078f4b0aee01f400c8006804f00947c68099007a383c03e8063004e0164234805100ca17640058577085644ea032c0251f1a3c5404c803d1c1e018c013863300fa00bc0c24051804a3e3404c803d1c1e018c01380590c6611a400980191b323d2c8a080c50852091416d8051229101660128f8d013200f47078063004e01640088013003236647a5863b22820b6c0ed81831e2901660128f8d00b203fc78a4059804a3e3404c803d1c1e018c0138065005e137c03e807510360d144db805902c2045408d839111bd01d60128f8d007a383c03e85cd0015019601e8e0f00fa00947c6806501da002a032c0251f1a044c78a803d1c1e01f440d834500b2059c2b284cb212203c202cc23502d6025201ec02502463e32012c04f004a00f438180590152383a02cc03d004a013c0d08013003236647a5863b050a454416d9141001611a437881db1e2900f6012804f1f020164707801b007a016e0e3803080b300940278065015100f602780251f02009402783cf0986466437a8277046a05ec0dc812f08de00f47c7810d147e366201ec63d078611440a591ce804b01d403c803d004a0164245805b024a3e1202dc07500b618bc3df808a80eb0094020803d01f6016436d847f00d23c4a02dc03d00b21b7442a86cd007a00940208059079e419c7c2805b1e92) (q (ReplayFast.packedGroup 4 0xefc03b83cd147d0076012801e802f008c1df80a102b5000e00883bf000607a4036801d1afe00840088003002e36d4012ca7b0daa042a010c48f1ab9005e0088007000601b48328021002e442a010c011000600746bf83bf03d2012c6a4401d8022001c001806d20ca21ec4fc8db5002f09645f78d6e8007008421a8003011a1d8c1df8077003a241400b4021877e0082011c00720da27e411a825900ce060405d400387a20efc015820900be001403580031a790086069815a802f34ec0ee8d648017002400581110009002e20a8017000e04840374005800e011401083bf0016001401080a1011a0efc03b818b1b1a005c21a82eb1e0d00860028003077e380400e8021038e3732010c003077e380400481391a8d00161df8f57000a3c8421a86750342386a002c01101063eac003814d0aee33fc67d83bf1eae009407c808d0de215b41dc8da3104222ec2cf849f004223e429f85c9219e21e484288ab004e0c8c0348005003240044f38e870262008a013c06d208e03e448e882102aa03348d184710122030c0de4025877e00247ab401f800e009400880270336007a013c011077e009c7b18dad003a062c05e8042804f00441df80271b1e062c01482531c0606d47b64029a33209dc59e91cf093229da013c3bf0182020c0134025804a) (ReplayFast.packedGroup 3 0x229c0058fbb0be63a241c78081032e00b42b283c102fa298405f400b8ec6000c0078005011a22ec004800b1d2215dc8df8e48801702344498763000615cc2068ee68013003c00e80050016004c042800900221d8c00183bf1eb23d840e886f5233215dc11f812d04b63d7a005c011003a010400280070ec6000c1df8017002a002c100801b1eb200b411380c9022d005e008801d00060efc00b80091eb1005e00e800500060efc00b80091ebe466409f833f0059005e53d800900060efc0c88dfe80170efc02282088007002c00183bf002e01dc010801f0022001c1df876310f605dc08c80770316034c0438e028043))) (q (ReplayFast.packedGroup 2 0xefc03b808d00ba22ec0058043003200342738dab1b5208446b5400d9c4a388c1088ddc8017020406784e71ab1002600883bf000a017c03b800f00063a2404080090c4e010a004c005006e0034008800f077e001402f80770b260044007800500be000c0e38e88800b004400480050ec6000c007808d0ffa) (q (ReplayFast.packedGroup 1 0x1c1df815b079a017c36a8077027a01b406a800101b23512000c011000a002c1df887b02b6002400080370239002e003800500be000c00787630012) (ReplayFast.packedGroup 0 0x6003c002800b10f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35932 : (runProg 6 (evenMask 217) (s35932,get4 s35932 0) p35932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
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
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s35932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1015,Z4903,Z1015,Z1015⟩,⟨Z1798,Z5895,Z1798,Z1798⟩,⟨(R u112 Z2475 112),Z6950,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3633,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u32 Z1206 32),Z5132,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1972 u101 101),Z6144,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 Z2771 118),Z7104,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3850,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1424 32),Z5287,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2180 74),Z6536,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2995,(R Z7397 u75 75),Z2995,Z2995⟩⟩,⟨⟨Z736,Z4389,Z736,Z736⟩,⟨(R u32 Z1582 32),Z5707,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2328,Z6787,Z2328,Z2328⟩,⟨Z3150,Z7588,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3445,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1038,Z4946,Z1038,Z1038⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R u113 Z2512 113),Z6998,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3663,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1244 96),Z5160,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R Z6272 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2820 119),Z7156,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z519,Z3871,Z519,Z519⟩,⟨Z1466,Z5370,Z1466,Z1466⟩,⟨Z2208,Z6632,Z2208,Z2208⟩,⟨Z3030,Z7444,Z3030,Z3030⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4617,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1634 32),Z5747,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),Z6817,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z7621,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5042,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1865,Z6050,Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z7036,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3710,Z331,Z331⟩,⟨(R Z1329 u25 25),Z5197,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),Z6338,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z7306 u75 75),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z621,Z3954,Z621,Z621⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5417,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2248 48),Z6717,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3055,Z7478,Z3055,Z3055⟩⟩,⟨⟨Z921,Z4745,Z921,Z921⟩,⟨(R u96 Z1654 96),Z5791,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6883,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7758,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3564,Z182,Z182⟩,⟨(R (R Z1172 u21 21) u55 55),Z5071,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6100,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7076,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z366,Z3794,Z366,Z366⟩,⟨Z1368,Z5258,Z1368,Z1368⟩,⟨Z2142,Z6390,Z2142,Z2142⟩,⟨Z2959,(R Z7356 u75 75),Z2959,Z2959⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4169,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5597,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z6745,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3107,Z7530,Z3107,Z3107⟩⟩,⟨⟨Z980,Z4828,Z980,Z980⟩,⟨(R (R Z1737 u33 33) u50 50),Z5851,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6925 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3333,Z7822,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,Z4912,Z1021,Z1021⟩,⟨Z1812,Z5951,Z1812,Z1812⟩,⟨(R u112 Z2480 112),Z6957,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z259,Z3641,Z259,Z259⟩,⟨(R u32 Z1215 32),Z5139,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u37 Z1988 37),Z6160,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2776 118),Z7130,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3856,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1431 32),Z5304,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2191,Z6561,Z2191,Z2191⟩,⟨Z2999,Z7404,Z2999,Z2999⟩⟩,⟨⟨Z740,Z4493,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5715,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2342 u101 101),Z6793,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3156 u117 117),Z7595,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5001,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1845,Z6006,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7003,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3670,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1281 89),Z5171,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2045 48),(R Z6288 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2830 119),Z7162,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3876,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),Z5381,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2223,Z6650,Z2223,Z2223⟩,⟨Z3035,Z7451,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4685,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5751,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6846,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3248 119),Z7632,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z160,Z3510,Z160,Z160⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5057,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1869,Z6067,Z1869,Z1869⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7058 u75 75),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z345,Z3760,Z345,Z345⟩,⟨(R u89 Z1335 89),Z5211,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6349,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),(R Z7313 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z632,Z3993,Z632,Z632⟩,⟨(R u32 Z1521 32),Z5478,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6724,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z7491,Z3078,Z3078⟩⟩,⟨⟨(R Z932 u81 81),Z4763,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z5804,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z6888,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,Z7776,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z186,Z3577,Z186,Z186⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5083,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1924,Z6113,Z1924,Z1924⟩,⟨Z2670,Z7082,Z2670,Z2670⟩⟩,⟨⟨Z378,Z3823,Z378,Z378⟩,⟨(R Z1382 u25 25),Z5262,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2158 u10 10),Z6412,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7363 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4212,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5647,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2302,(R Z6766 u75 75),Z2302,Z2302⟩,⟨Z3120,Z7537,Z3120,Z3120⟩⟩,⟨⟨(R Z986 u81 81),Z4849,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1759,Z5861,Z1759,Z1759⟩,⟨(R u48 Z2457 48),(R Z6931 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,Z7840,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3430,Z35,Z35⟩,⟨Z1025,Z4921,Z1025,Z1025⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6964,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z267,Z3647,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5144,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2009 119),(R Z6236 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2780 118),Z7136,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3861,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1445 96),Z5311,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2199,Z6568,Z2199,Z2199⟩,⟨Z3018,Z7410,Z3018,Z3018⟩⟩,⟨⟨Z749,Z4533,Z749,Z749⟩,⟨(R u96 Z1606 96),Z5727,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2346 u101 101),Z6800,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨(R Z3179 u54 54),Z7602,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5015,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1850,Z6022,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7016,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z304,Z3686,Z304,Z304⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5183,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6300,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7293 u75 75),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z587 u10 10),Z3880,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u85 Z1500 85),Z5407,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2232,Z6669,Z2232,Z2232⟩,⟨Z3046,Z7458,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4701,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1646 96),Z5780,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6855,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u119 Z3255 119),Z7739,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z172,Z3528,Z172,Z172⟩,⟨(R u118 Z1137 118),Z5063,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1875 37),Z6076,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2628,(R Z7065 u75 75),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u69 69),Z3764,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5225,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2112,Z6361,Z2112,Z2112⟩,⟨(R u113 Z2930 113),(R Z7323 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z639 u9 9),Z4025,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1531 32),Z5508,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z6730,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3092,Z7498,Z3092,Z3092⟩⟩,⟨⟨Z941,Z4775,Z941,Z941⟩,⟨Z1712,Z5830,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6895,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,Z7784,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z190,Z3614,Z190,Z190⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5100,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R Z1950 u54 54),Z6117,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2674,Z7089,Z2674,Z2674⟩⟩,⟨⟨Z389,Z3829,Z389,Z389⟩,⟨(R u89 Z1399 89),Z5266,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2166 74),Z6426,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2979,(R Z7369 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R Z694 u10 10),Z4236,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1574 32),Z5658,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u37 Z2309 37),(R Z6773 u75 75),(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨(R Z3131 u57 57),Z7550,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z992,Z4869,Z992,Z992⟩,⟨Z1763,Z5866,Z1763,Z1763⟩,⟨(R u48 Z2465 48),Z6937,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3436,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z4932,Z1031,Z1031⟩,⟨Z1826,(R Z5968 u75 75),Z1826,Z1826⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6970,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z287,Z3654,Z287,Z287⟩,⟨(R u96 Z1236 96),Z5152,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2023 119),(R Z6258 u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7143,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3866,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5362,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,Z6592,Z2204,Z2204⟩,⟨(R (R Z3025 u51 51) u57 57),Z7417,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4588,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5743,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6809,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3184 u54 54),Z7615,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5022,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1856,(R Z6038 u75 75),Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z7025,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3703,Z320,Z320⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5189,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z6322,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R Z7300 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z605 74),Z3886,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u89 Z1505 89),Z5413,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2239 u75 75),Z6712,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3050,Z7472,Z3050,Z3050⟩⟩,⟨⟨(R Z906 u50 50),Z4729,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6871,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7752,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z176,Z3538,Z176,Z176⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨(R u37 Z1885 37),Z6092,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2648,Z7069,Z2648,Z2648⟩⟩,⟨⟨Z356,Z3771,Z356,Z356⟩,⟨(R u74 Z1349 74),Z5247,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2133 u73 73),Z6366,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7330 u75 75),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨(R u32 Z1535 32),Z5550,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),Z6738,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,Z7524,Z3101,Z3101⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4793,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5837,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6918 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 Z1192 119),Z5116,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u118 Z1967 118),Z6130,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2678,Z7097,Z2678,Z2678⟩⟩,⟨⟨Z403,Z3842,Z403,Z403⟩,⟨(R u32 Z1414 32),Z5276,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2171 74),Z6448,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2989,(R Z7385 u75 75),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z715 74),Z4296,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1578 32),Z5697,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u37 Z2313 37),Z6780,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3138,Z7556,Z3138,Z3138⟩⟩,⟨⟨Z1005,Z4888,Z1005,Z1005⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5871,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6944,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3394,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1016,Z4904,Z1016,Z1016⟩,⟨Z1799,Z5930,Z1799,Z1799⟩,⟨(R u112 Z2476 112),Z6952,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3635,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u32 Z1209 32),Z5133,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨(R u118 Z2773 118),Z7105,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3852,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1425 32),Z5293,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),Z6542,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2996,Z7398,Z2996,Z2996⟩⟩,⟨⟨Z737,Z4401,Z737,Z737⟩,⟨(R u96 Z1599 96),Z5712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z6790,Z2333,Z2333⟩,⟨(R Z3152 u117 117),Z7590,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z4957,Z1039,Z1039⟩,⟨Z1839,Z5992,Z1839,Z1839⟩,⟨(R u113 Z2513 113),Z6999,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3665,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1245 96),Z5162,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z6282 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2821 119),Z7157,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,⟨Z1476,Z5371,Z1476,Z1476⟩,⟨Z2209,Z6644,Z2209,Z2209⟩,⟨Z3031,Z7446,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4629,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5748,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z6839,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,Z7622,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z152,Z3503,Z152,Z152⟩,⟨(R u85 Z1127 85),Z5053,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1866,Z6062,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7053 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,⟨(R (R Z1330 u10 10) u25 25),Z5198,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z7307 u75 75),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z622,Z3977,Z622,Z622⟩,⟨(R u89 Z1511 89),Z5459,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2249 48),Z6718,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3056,Z7486,Z3056,Z3056⟩⟩,⟨⟨Z927,Z4751,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5797,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R Z6885 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7766,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3566,Z183,Z183⟩,⟨(R (R Z1174 u21 21) u55 55),Z5072,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6106 u75 75),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2664,Z7079,Z2664,Z2664⟩⟩,⟨⟨Z372,Z3797,Z372,Z372⟩,⟨Z1378,Z5259,Z1378,Z1378⟩,⟨Z2144,Z6392,Z2144,Z2144⟩,⟨Z2962,(R Z7359 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4172,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5603,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6746,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,Z7532,Z3108,Z3108⟩⟩,⟨⟨(R Z983 u81 81),Z4839,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1749,Z5852,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6926 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3335,Z7830,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z4913,Z1022,Z1022⟩,⟨Z1814,Z5953,Z1814,Z1814⟩,⟨(R u112 Z2481 112),Z6958,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z261,Z3642,Z261,Z261⟩,⟨(R u32 Z1216 32),Z5140,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1990 37),Z6164,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2777 118),Z7131,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z502 74),Z3857,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1432 32),Z5305,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6563,Z2193,Z2193⟩,⟨Z3005,Z7405,Z3005,Z3005⟩⟩,⟨⟨Z741,Z4509,Z741,Z741⟩,⟨(R u96 Z1603 96),Z5716,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2343 u101 101),Z6796,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R Z3157 u117 117),Z7596,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5002,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1846,Z6008,Z1846,Z1846⟩,⟨(R u113 Z2550 113),Z7006,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3672,Z300,Z300⟩,⟨(R u89 Z1284 89),Z5173,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2047 48),(R Z6290 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2831 119),Z7170,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3877,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5394,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2226,Z6652,Z2226,Z2226⟩,⟨Z3038,Z7452,Z3038,Z3038⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4689,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5760,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6847,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u119 Z3251 119),Z7734,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5058,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1870,Z6073,Z1870,Z1870⟩,⟨(R u113 Z2615 113),(R Z7059 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3761,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5213,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6350,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R Z7318 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,⟨(R u32 Z1522 32),Z5483,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6725,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z7492,Z3080,Z3080⟩⟩,⟨⟨(R Z933 u81 81),Z4769,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5813,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z6891,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,Z7779,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,⟨(R u119 Z1181 119),Z5091,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1925 37),Z6114,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2671,Z7085,Z2671,Z2671⟩⟩,⟨⟨Z379,Z3826,Z379,Z379⟩,⟨(R u89 Z1388 89),Z5263,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2159 u10 10),Z6416,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7364 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4221,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5649,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2303 37),(R Z6769 u75 75),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3121,Z7538,Z3121,Z3121⟩⟩,⟨⟨(R Z988 u81 81),Z4851,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1760,Z5862,Z1760,Z1760⟩,⟨(R u48 Z2458 48),Z6932,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,Z7841,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,Z4926,Z1027,Z1027⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z6965,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z270,Z3649,Z270,Z270⟩,⟨(R u96 Z1229 96),Z5145,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),(R Z6238 u75 75),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7138,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3862,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5312,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2200,Z6574,Z2200,Z2200⟩,⟨(R (R Z3020 u51 51) u57 57),Z7413,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z765,Z4536,Z765,Z765⟩,⟨(R u96 Z1607 96),Z5728,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2347 u101 101),Z6804,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R Z3180 u54 54),Z7603,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5016,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1851,Z6024,Z1851,Z1851⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7019,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z308,Z3697,Z308,Z308⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5184,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6310,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7294 u75 75),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z588 u10 10),Z3881,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1501 85),Z5409,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2236,Z6672,Z2236,Z2236⟩,⟨Z3047,Z7459,Z3047,Z3047⟩⟩,⟨⟨Z883,Z4705,Z883,Z883⟩,⟨(R u96 Z1647 96),Z5781,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6863,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3260,Z7740,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z173,Z3533,Z173,Z173⟩,⟨Z1138,Z5064,Z1138,Z1138⟩,⟨(R u37 Z1879 37),Z6078,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2645,(R Z7066 u75 75),Z2645,Z2645⟩⟩,⟨⟨(R Z352 u69 69),Z3765,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1342 89),Z5230,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2115,Z6362,Z2115,Z2115⟩,⟨(R u113 Z2933 113),(R Z7325 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z640 u9 9),Z4029,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5531,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z6733,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,Z7499,Z3093,Z3093⟩⟩,⟨⟨(R Z958 u51 51),Z4778,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1723,Z5831,Z1723,Z1723⟩,⟨(R u112 Z2428 112),Z6898,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3323,Z7785,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z191,Z3615,Z191,Z191⟩,⟨(R u85 Z1188 85),Z5104,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u118 Z1962 118),Z6118,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2675,Z7092,Z2675,Z2675⟩⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,⟨(R u89 Z1401 89),Z5267,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2167,Z6428,Z2167,Z2167⟩,⟨Z2984,(R Z7377 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z697 u10 10),Z4241,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1575 32),Z5671,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2310 37),(R Z6777 u75 75),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3132,Z7551,Z3132,Z3132⟩⟩,⟨⟨Z993,Z4873,Z993,Z993⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z6939,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z4940,Z1035,Z1035⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z6992,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3656,Z288,Z288⟩,⟨(R u96 Z1238 96),Z5156,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2025 u101 101),(R Z6266 u75 75),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7144,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3868,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5363,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,Z6594,Z2205,Z2205⟩,⟨Z3026,Z7420,Z3026,Z3026⟩⟩,⟨⟨(R Z775 u75 75),Z4596,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1629 32),Z5744,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z6811,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u118 Z3189 118),Z7616,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1122 85),Z5024,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1857,Z6042,Z1857,Z1857⟩,⟨(R u113 Z2558 113),Z7026,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3704,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1307,Z5191,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6324,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7301 u75 75),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z616 u75 75),Z3894,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u85 Z1506 85),Z5414,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2240 u75 75),Z6713,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3051,Z7473,Z3051,Z3051⟩⟩,⟨⟨(R Z907 u50 50),Z4732,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1651 96),Z5786,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6872,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7753,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z177,Z3539,Z177,Z177⟩,⟨(R Z1169 u21 21),Z5068,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1886 37),Z6094,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7072,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z357,Z3773,Z357,Z357⟩,⟨(R u74 Z1350 74),Z5248,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2134 u73 73),Z6374,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7331 u75 75),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z648,Z4129,Z648,Z648⟩,⟨(R u96 Z1546 96),Z5561,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z6739,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,Z7525,Z3103,Z3103⟩⟩,⟨⟨Z967,Z4803,Z967,Z967⟩,⟨(R Z1734 u33 33),Z5842,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2432 112),(R Z6919 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,Z7796,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3619,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u119 Z1193 119),Z5122,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1968,Z6132,Z1968,Z1968⟩,⟨Z2679,Z7098,Z2679,Z2679⟩⟩,⟨⟨Z404,Z3847,Z404,Z404⟩,⟨(R u32 Z1418 32),Z5278,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2172 74),Z6533,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2991,(R Z7386 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z721,Z4333,Z721,Z721⟩,⟨(R u32 Z1579 32),Z5701,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,Z6783,Z2314,Z2314⟩,⟨Z3141,Z7564,Z3141,Z3141⟩⟩,⟨⟨Z1010,Z4893,Z1010,Z1010⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5872,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6945,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3395,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1017,Z4910,Z1017,Z1017⟩,⟨Z1800,Z5942,Z1800,Z1800⟩,⟨(R u112 Z2477 112),Z6953,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5137,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1978 37),Z6148,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2774 118),Z7106,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3854,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1426 32),Z5298,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,Z6548,Z2183,Z2183⟩,⟨Z2997,Z7401,Z2997,Z2997⟩⟩,⟨⟨Z738,Z4449,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5713,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z6791,Z2334,Z2334⟩,⟨(R Z3153 u117 117),Z7591,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3447,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,Z4969,Z1040,Z1040⟩,⟨Z1843,Z5996,Z1843,Z1843⟩,⟨(R u113 Z2518 113),Z7000,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3666,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1247 96),Z5166,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z6284 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2822 119),Z7160,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z531,Z3874,Z531,Z531⟩,⟨Z1482,Z5372,Z1482,Z1482⟩,⟨Z2217,Z6646,Z2217,Z2217⟩,⟨Z3032,Z7447,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4673,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1638 32),Z5749,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),Z6841,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3235 u55 55),Z7630,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z158,Z158⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5055,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1867,Z6065,Z1867,Z1867⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7054 u75 75),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨(R (R Z1331 u10 10) u25 25),Z5202,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2084,Z6346,Z2084,Z2084⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z7310 u75 75),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z627,Z3981,Z627,Z627⟩,⟨(R u85 Z1512 85),Z5467,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2253 48),Z6721,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,Z7487,Z3075,Z3075⟩⟩,⟨⟨(R Z930 u81 81),Z4757,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z5799,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6886,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7767,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z184,Z184⟩,⟨(R u85 Z1175 85),Z5077,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z6108 u75 75),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2666,Z7080,Z2666,Z2666⟩⟩,⟨⟨Z375,Z3799,Z375,Z375⟩,⟨Z1380,Z5260,Z1380,Z1380⟩,⟨Z2150,Z6396,Z2150,Z2150⟩,⟨Z2965,(R Z7360 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z668 u69 69),Z4197,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),Z5616,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6747,Z2295,Z2295⟩,⟨Z3109,Z7533,Z3109,Z3109⟩⟩,⟨⟨(R Z984 u81 81),Z4843,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1751,Z5854,Z1751,Z1751⟩,⟨(R u112 Z2437 112),(R Z6929 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3337,Z7831,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z4915,Z1023,Z1023⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨(R u112 Z2482 112),Z6961,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z262,Z3644,Z262,Z262⟩,⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1992 37),Z6166,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 Z2778 118),Z7134,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3859,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1440 96),Z5306,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2197,Z6564,Z2197,Z2197⟩,⟨Z3006,Z7408,Z3006,Z3006⟩⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨(R u96 Z1604 96),Z5718,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z6797,Z2344,Z2344⟩,⟨Z3158,Z7598,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3455,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5004,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1847,Z6018,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z7007,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,Z3675,Z302,Z302⟩,⟨(R u89 Z1287 89),Z5177,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2048 48),Z6294,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2833 119),Z7171,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,⟨(R u89 Z1498 89),Z5403,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2227,Z6664,Z2227,Z2227⟩,⟨Z3044,Z7454,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4693,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5773,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6849,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u119 Z3252 119),Z7735,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3514,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1133,Z5059,Z1133,Z1133⟩,⟨(R u37 Z1873 37),Z6074,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2616 113),(R Z7061 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3762,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 Z1338 89),Z5217,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6351,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),(R Z7319 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z634,Z4013,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5505,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6728,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,Z7494,Z3086,Z3086⟩⟩,⟨⟨(R Z934 u81 81),Z4773,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5815,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),Z6892,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,Z7780,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z188,Z3595,Z188,Z188⟩,⟨(R u85 Z1185 85),Z5094,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u37 Z1929 37),Z6115,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2672,Z7086,Z2672,Z2672⟩⟩,⟨⟨Z380,Z3827,Z380,Z380⟩,⟨(R u89 Z1390 89),Z5264,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2162 u10 10),Z6422,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2976,(R Z7367 u75 75),Z2976,Z2976⟩⟩,⟨⟨Z679,Z4229,Z679,Z679⟩,⟨(R u96 Z1561 96),Z5651,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2305,(R Z6770 u75 75),Z2305,Z2305⟩,⟨(R Z3126 u57 57),Z7546,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z989,Z4854,Z989,Z989⟩,⟨Z1761,Z5864,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6933,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,Z7842,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z4927,Z1028,Z1028⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u112 Z2487 112),Z6968,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z272,Z3651,Z272,Z272⟩,⟨(R u96 Z1232 96),Z5146,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),(R Z6242 u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7139,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3863,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5355,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2202,Z6576,Z2202,Z2202⟩,⟨(R (R Z3021 u51 51) u57 57),Z7414,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z771 u75 75),Z4569,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1608 96),Z5729,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z6805,Z2348,Z2348⟩,⟨Z3181,Z7604,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5018,Z1095,Z1095⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7020,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z309,Z3699,Z309,Z309⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5185,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6314,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7297 u75 75),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z590,Z3884,Z590,Z590⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5410,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R Z2237 u75 75),Z6704,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3048,Z7460,Z3048,Z3048⟩⟩,⟨⟨Z894,Z4720,Z894,Z894⟩,⟨(R u96 Z1648 96),Z5782,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6867,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,Z7748,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z174,Z3534,Z174,Z174⟩,⟨(R u118 Z1140 118),Z5065,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1880 37),Z6080,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2646,(R Z7067 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z353,Z3767,Z353,Z353⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5236,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2121,Z6363,Z2121,Z2121⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7326 u75 75),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z643 u9 9),Z4032,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5534,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6734,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,Z7500,Z3099,Z3099⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4779,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1725,Z5834,Z1725,Z1725⟩,⟨(R u112 Z2429 112),Z6899,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3324,Z7786,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z192,Z3616,Z192,Z192⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5105,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1963,Z6119,Z1963,Z1963⟩,⟨Z2676,Z7093,Z2676,Z2676⟩⟩,⟨⟨Z400,Z3831,Z400,Z400⟩,⟨(R Z1411 u75 75),Z5272,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2169 74),Z6440,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2985,(R Z7381 u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z702 74),Z4249,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1576 32),Z5692,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,(R Z6778 u75 75),Z2311,Z2311⟩,⟨Z3134,Z7554,Z3134,Z3134⟩⟩,⟨⟨Z996,Z4878,Z996,Z996⟩,⟨(R (R Z1786 u33 33) u51 51),Z5869,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2468 48),Z6940,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3439,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1036,Z4942,Z1036,Z1036⟩,⟨Z1830,Z5976,Z1830,Z1830⟩,⟨(R u113 Z2508 113),Z6994,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3658,Z289,Z289⟩,⟨(R u96 Z1241 96),Z5157,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R Z6268 u75 75),Z2030,Z2030⟩,⟨(R u119 Z2818 119),Z7152,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 Z511 74),Z3869,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1457 96),Z5368,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2206,Z6598,Z2206,Z2206⟩,⟨Z3028,Z7421,Z3028,Z3028⟩⟩,⟨⟨Z777,Z4601,Z777,Z777⟩,⟨(R u32 Z1632 32),Z5745,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z6812,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u118 Z3201 118),Z7617,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1124 85),Z5035,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1858,Z6046,Z1858,Z1858⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7034,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3706,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1325,Z5192,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z6326,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2865 u55 55),(R Z7304 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,⟨(R u85 Z1507 85),Z5415,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2241 u75 75),(R Z6715 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3052,Z7476,Z3052,Z3052⟩⟩,⟨⟨(R Z908 u50 50),Z4741,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1652 96),Z5787,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6873,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7756,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3540,Z179,Z179⟩,⟨(R (R Z1170 u21 21) u55 55),Z5069,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1887 37),Z6096,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7073,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,⟨(R u74 Z1353 74),Z5252,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2135 u73 73),Z6378,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2946,(R Z7353 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z654,Z4148,Z654,Z654⟩,⟨(R u96 Z1547 96),Z5565,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z6741,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,Z7528,Z3104,Z3104⟩⟩,⟨⟨Z968,Z4808,Z968,Z968⟩,⟨(R (R Z1735 u33 33) u50 50),Z5846,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6922 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3328,Z7820,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3620,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z5127,Z1201,Z1201⟩,⟨(R u118 Z1969 118),Z6134,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2680,Z7100,Z2680,Z2680⟩⟩,⟨⟨Z405,Z3848,Z405,Z405⟩,⟨(R u32 Z1419 32),Z5280,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),Z6534,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2993,(R Z7387 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z724,Z4349,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5704,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u37 Z2315 37),Z6784,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3144,Z7565,Z3144,Z3144⟩⟩,⟨⟨Z1011,Z4900,Z1011,Z1011⟩,⟨Z1796,Z5879,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6946,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3397,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1018,Z4911,Z1018,Z1018⟩,⟨Z1809,Z5943,Z1809,Z1809⟩,⟨(R u112 Z2479 112),Z6956,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z258,Z3639,Z258,Z258⟩,⟨(R u32 Z1212 32),Z5138,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1981 37),Z6158,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u118 Z2775 118),Z7128,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z500 74),Z3855,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1430 32),Z5303,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6560,Z2189,Z2189⟩,⟨Z2998,Z7402,Z2998,Z2998⟩⟩,⟨⟨Z739,Z4452,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5714,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,Z6792,Z2340,Z2340⟩,⟨(R Z3155 u117 117),Z7594,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3449,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1041,Z4992,Z1041,Z1041⟩,⟨Z1844,Z6004,Z1844,Z1844⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7002,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z3668,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1250,Z5167,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R Z6286 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2823 119),Z7161,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3875,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5379,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2218,Z6648,Z2218,Z2218⟩,⟨Z3034,Z7450,Z3034,Z3034⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4676,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1640 32),Z5750,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6842,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3236 u55 55),Z7631,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z159,Z159⟩,⟨(R u85 Z1129 85),Z5056,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1868,Z6066,Z1868,Z1868⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7055 u75 75),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z344,Z3759,Z344,Z344⟩,⟨(R Z1333 u10 10),Z5203,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6348,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u118 Z2882 118),(R Z7311 u75 75),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z628,Z3989,Z628,Z628⟩,⟨(R u32 Z1520 32),Z5470,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z6722,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z7488,Z3077,Z3077⟩⟩,⟨⟨(R Z931 u81 81),Z4758,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5801,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6887,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,Z7768,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z185,Z3575,Z185,Z185⟩,⟨(R u85 Z1177 85),Z5078,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6110,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2668,Z7081,Z2668,Z2668⟩⟩,⟨⟨Z377,Z3800,Z377,Z377⟩,⟨(R Z1381 u25 25),Z5261,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2153,Z6400,Z2153,Z2153⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7361 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4205,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5624,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2300 37),(R Z6764 u75 75),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3115,Z7536,Z3115,Z3115⟩⟩,⟨⟨(R Z985 u81 81),Z4848,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1758,Z5859,Z1758,Z1758⟩,⟨(R u48 Z2456 48),(R Z6930 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,Z7832,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3428,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1024,Z4916,Z1024,Z1024⟩,⟨Z1817,Z5955,Z1817,Z1817⟩,⟨(R u112 Z2483 112),Z6962,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z263,Z3645,Z263,Z263⟩,⟨(R u32 Z1219 32),Z5143,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2002 u55 55),(R Z6234 u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2779 118),Z7135,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3860,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1444 96),Z5309,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2198,Z6566,Z2198,Z2198⟩,⟨Z3009,Z7409,Z3009,Z3009⟩⟩,⟨⟨Z748,Z4529,Z748,Z748⟩,⟨(R u96 Z1605 96),Z5720,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2345 u101 101),Z6799,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3164,Z7599,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3456,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5007,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1848,Z6020,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z7008,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z303,Z3680,Z303,Z303⟩,⟨(R u89 Z1293 89),Z5178,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2050 48),Z6298,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7172,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z586 u10 10),Z3879,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u89 Z1499 89),Z5405,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2229,Z6668,Z2229,Z2229⟩,⟨Z3045,Z7455,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4697,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1645 96),Z5778,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6854,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u119 Z3254 119),Z7738,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3527,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u118 Z1134 118),Z5062,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1874 37),Z6075,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u113 Z2617 113),(R Z7062 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3763,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5224,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2110,Z6352,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7322 u75 75),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z638,Z4017,Z638,Z638⟩,⟨(R u32 Z1530 32),Z5507,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z6729,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3087,Z7495,Z3087,Z3087⟩⟩,⟨⟨Z936,Z4774,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5816,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2410 48),Z6894,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3321,Z7781,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,⟨(R u85 Z1186 85),Z5097,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1931 37),Z6116,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2673,Z7088,Z2673,Z2673⟩⟩,⟨⟨Z385,Z3828,Z385,Z385⟩,⟨(R u89 Z1397 89),Z5265,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2164,Z6424,Z2164,Z2164⟩,⟨Z2978,(R Z7368 u75 75),Z2978,Z2978⟩⟩,⟨⟨Z680,Z4233,Z680,Z680⟩,⟨(R u32 Z1573 32),Z5652,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2306 37),(R Z6772 u75 75),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3130 u57 57),Z7549,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z990,Z4867,Z990,Z990⟩,⟨Z1762,Z5865,Z1762,Z1762⟩,⟨(R u48 Z2462 48),Z6936,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3359,Z7852,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z4931,Z1029,Z1029⟩,⟨Z1824,(R Z5966 u75 75),Z1824,Z1824⟩,⟨(R u49 Z2501 49),Z6969,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z285,Z3653,Z285,Z285⟩,⟨(R u96 Z1235 96),Z5147,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2022 119),(R Z6254 u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7142,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3864,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5357,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z6580,Z2203,Z2203⟩,⟨(R (R Z3023 u51 51) u57 57),Z7416,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z773 u75 75),Z4577,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1627 32),Z5733,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),Z6808,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3182 u54 54),Z7612,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5020,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1854,Z6032,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z7024,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3701,Z310,Z310⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5186,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6316,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7298 u75 75),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3885,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u89 Z1504 89),Z5411,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2238 u75 75),Z6708,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3049,Z7468,Z3049,Z3049⟩⟩,⟨⟨(R Z905 u50 50),Z4728,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1649 96),Z5784,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6868,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7751,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3536,Z175,Z175⟩,⟨(R u118 Z1141 118),Z5066,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1881 37),Z6090,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2647,Z7068,Z2647,Z2647⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨(R u74 Z1347 74),Z5242,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2131 u73 73),Z6364,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2936 113),(R Z7329 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z644 u9 9),Z4101,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5537,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z6735,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3100,Z7522,Z3100,Z3100⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4789,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1730,Z5836,Z1730,Z1730⟩,⟨(R u112 Z2430 112),Z6900,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3325,Z7794,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z193,Z3617,Z193,Z193⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5110,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u118 Z1966 118),Z6120,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2677,Z7094,Z2677,Z2677⟩⟩,⟨⟨Z401,Z3832,Z401,Z401⟩,⟨Z1413,Z5274,Z1413,Z1413⟩,⟨Z2170,Z6444,Z2170,Z2170⟩,⟨Z2988,(R Z7382 u75 75),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z703 74),Z4293,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1577 32),Z5693,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u37 Z2312 37),Z6779,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3135,Z7555,Z3135,Z3135⟩⟩,⟨⟨Z999,Z4882,Z999,Z999⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6943,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3443,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,Z4943,Z1037,Z1037⟩,⟨Z1832,Z5978,Z1832,Z1832⟩,⟨(R u113 Z2509 113),Z6995,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z293,Z3661,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5158,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R Z6270 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2819 119),Z7155,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z518,Z3870,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5369,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,⟨Z3029,Z7422,Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4604,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),Z5746,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z6815,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,Z7620,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3498,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5041,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1860,Z6048,Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z7035,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3708,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5196,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2074 112),Z6328,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2866 u54 54),(R Z7305 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z620,Z3938,Z620,Z620⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5416,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u48 Z2243 48),Z6716,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,Z7477,Z3054,Z3054⟩⟩,⟨⟨Z920,Z4742,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5788,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6882,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7757,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3542,Z180,Z180⟩,⟨(R (R Z1171 u21 21) u55 55),Z5070,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u37 Z1891 37),Z6098,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7075,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z365,Z3793,Z365,Z365⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2136,Z6380,Z2136,Z2136⟩,⟨Z2958,(R Z7355 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z660,Z4153,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5586,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z6742,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,Z7529,Z3105,Z3105⟩⟩,⟨⟨Z972,Z4821,Z972,Z972⟩,⟨(R (R Z1736 u33 33) u50 50),Z5849,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6923 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3331,Z7821,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3632,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1203 32),Z5128,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1970 118),Z6142,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7101,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨(R u74 Z496 74),Z3849,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1420 32),Z5282,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2178 74),Z6535,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2994,(R Z7396 u75 75),Z2994,Z2994⟩⟩,⟨⟨Z735,Z4352,Z735,Z735⟩,⟨(R u32 Z1581 32),Z5706,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2327,Z6786,Z2327,Z2327⟩,⟨Z3147,Z7566,Z3147,Z3147⟩⟩,⟨⟨Z1012,Z4902,Z1012,Z1012⟩,⟨Z1797,(R Z5891 u75 75),Z1797,Z1797⟩,⟨(R u112 Z2474 112),Z6949,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35932 ok35932)
