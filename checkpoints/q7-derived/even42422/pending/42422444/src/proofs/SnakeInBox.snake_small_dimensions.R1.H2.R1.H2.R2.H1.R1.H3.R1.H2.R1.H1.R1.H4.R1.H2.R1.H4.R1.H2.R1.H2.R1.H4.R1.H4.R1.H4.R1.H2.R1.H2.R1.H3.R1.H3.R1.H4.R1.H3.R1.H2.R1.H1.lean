import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s39375 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3309863) (lf 909805198242299918) (lf 1138821)) (node (lf 26940786663433) (lf 8043492064049366286352) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276964839556) (lf 7822338316140471222316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 778273) (lf 1157560355171254308) (lf 778273) (lf 778273))) (node (node (lf 95117487743109) (lf 3473751) (lf 882795691481907236) (lf 95117487743109)) (node (lf 11142112670088899641358) (lf 7379454317788934766616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432139) (lf 7379535399074901999670) (lf 14027432139) (lf 14027432139)) (node (lf 138554573095116) (lf 141300532723782) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 12147990661) (lf 783715955024183312) (lf 9076707904856236048426) (lf 12147990661)) (node (lf 65424767508519) (lf 9371783744745506291740) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309248215) (lf 9298276019115222040654) (lf 16309248215) (lf 16309248215)) (node (lf 13798732086666477846582) (lf 1107960283043086344) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 103914386186381) (lf 927841589735833654) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 6863008542915004121128) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 747686058359308302) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 7453367388276404027404) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 7305658335394219212826) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 7379508356586416799760) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 9371756733043346669614) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 141298385240102) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3342691) (lf 9076707901557701165092) (lf 43433863553039)) (node (lf 3288719405) (lf 7379481339386699038744) (lf 3288719405) (lf 3288719405)) (node (lf 44535523106831) (lf 8043681238323460374586) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654084542638) (lf 9002641686692668473352) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 14362787992) (lf 954852741401444376) (lf 111058862293042) (lf 14362787992)) (node (lf 8120639541) (lf 7379481342685233922078) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 9372081032898448162936) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 5682236762817187397644) (lf 2039929) (lf 2039929))) (node (node (lf 12819095695) (lf 1080973872671359048) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 8043681228427855724584) (lf 12819325087) (lf 12819325087)) (node (lf 14698504347) (lf 1157559254183215118) (lf 14698504347) (lf 14698504347)) (node (lf 3178761) (lf 693632411296284686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 756688309946753156) (lf 3522881) (lf 1107970178647736346) (lf 756688309946753156)) (node (lf 102816082649227) (lf 9372062961325334003728) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455598217) (lf 9150548926545760272430) (lf 114912455598217) (lf 114912455598217)) (node (lf 133056343867554) (lf 1157560355573907498) (lf 133056343867554) (lf 133056343867554))) (node (node (lf 113811198828687) (lf 3277173) (lf 91267652796454) (lf 113811198828687)) (node (lf 16174686381) (lf 7600959361861928157208) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 9298276008120105762874) (lf 14966972619) (lf 14966972619)) (node (lf 2023667) (lf 693629112761401352) (lf 2023667) (lf 2023667))) (node (node (lf 32437673631771) (lf 837759151492251678) (lf 9076897071433748742214) (lf 32437673631771)) (node (lf 34638576115755) (lf 9150485867354883948574) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856315822150) (lf 141296371384328) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727732002875) (lf 9002704739286475030540) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1351717) (lf 1144031964036055126) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 8855401018067335692328) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 1157532866709061658) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 6272640660667535507470) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7453250302387237781643) (lf 3195211) (lf 1107970178916728858) (lf 7453250302387237781643)) (node (lf 11879686315) (lf 6346391613663047041048) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 9371846808334429126708) (lf 120410416455883) (lf 120410416455883)) (node (lf 8120770601) (lf 141303753916466) (lf 8120770601) (lf 8120770601))) (node (node (lf 114908697059465) (lf 3375485) (lf 882798990016790570) (lf 114908697059465)) (node (lf 31339638579237) (lf 9371657643955939688476) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 9372026963314640552008) (lf 7583965257) (lf 7583965257)) (node (lf 136905641205973) (lf 7231871349203642138632) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120407194820747) (lf 927836092177694764) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 88520081686540) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658288700) (lf 9076545758776975998988) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 9371729710346070769708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 765702099425329185) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 891790796242960398) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 9463472261) (lf 3195179) (lf 6125057707475405668378) (lf 9463472261)) (node (lf 3288670245) (lf 7527028265980833103888) (lf 3288670245) (lf 3288670245)) (node (lf 1468220762757857351) (lf 8043708252224643252268) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761889) (lf 1157518573862993958) (lf 761889) (lf 761889))) (node (node (lf 112711552868493) (lf 3375457) (lf 1107975676205875236) (lf 112711552868493)) (node (lf 11879702695) (lf 7895963151853741735960) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 8855337975369133785142) (lf 112713566560397) (lf 112713566560397)) (node (lf 138553767592108) (lf 141300801159242) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 98966516727940) (lf 918823943845543952) (lf 1107978975009751082) (lf 98966516727940)) (node (lf 12416639143) (lf 8855419025868775440412) (lf 12416639143) (lf 12416639143)) (node (lf 16242131156) (lf 9150666042126304673878) (lf 16242131156) (lf 16242131156)) (node (lf 136905775308983) (lf 9002893888271801679880) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615939724) (lf 918836589504331834) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 8855256902879259574312) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1157518572252381198) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 9002902897670079692812) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989885655154697) (lf 3309875) (lf 747682208726433818) (lf 1188989885655154697)) (node (lf 828759099802173576) (lf 7600896307069098344464) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416071) (lf 7600896323561772761134) (lf 5436416071) (lf 5436416071)) (node (lf 1777825) (lf 141298653085738) (lf 1777825) (lf 1777825))) (node (node (lf 1216014783430656015) (lf 3342697) (lf 765703199473877030) (lf 1216014783430656015)) (node (lf 3288703017) (lf 9371729699350954491928) (lf 3288703017) (lf 3288703017)) (node (lf 52232104501263) (lf 9371846811632964010042) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974481) (lf 6124958618387998687240) (lf 1974481) (lf 1974481))) (node (node (lf 10330573028833030774792) (lf 783715955829489692) (lf 7453376426261984362564) (lf 10330573028833030774792)) (node (lf 12416639157) (lf 6863008537417445982238) (lf 12416639157) (lf 12416639157)) (node (lf 2007253) (lf 725156514947497992) (lf 2007253) (lf 2007253)) (node (lf 136905775554777) (lf 639588116256112652) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1318945) (lf 981896879892283468) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 7822338313941447966760) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 738675003700289562) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 9002704740385986658318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652559497) (lf 3227973) (lf 9002893898167406329882) (lf 900812294652559497)) (node (lf 837764100167843978) (lf 6346382606463792283672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936859236700815496) (lf 9372062977818008420398) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547845) (lf 107762944606258) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837191354318991) (lf 3277175) (lf 9076680881059448520742) (lf 927837191354318991)) (node (lf 32439284441139) (lf 9371873814539030609944) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 8855365006862502707272) (lf 122609439662223) (lf 122609439662223)) (node (lf 64329148440629) (lf 9002704737087451774984) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 50031738724379) (lf 963859941058854942) (lf 1098989367941038154) (lf 50031738724379)) (node (lf 32439015923739) (lf 8043735266125826129950) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384967) (lf 1157533965012746248) (lf 14564384967) (lf 14564384967)) (node (lf 69827243630683) (lf 6272631652368769122316) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 160532187643941) (lf 1144046257687216240) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564833) (lf 9150566937645734903848) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 909815645750247450) (lf 16980353229) (lf 16980353229)) (node (lf 3522835) (lf 7453232281387094294542) (lf 3522835) (lf 3522835)))) (node (node (node (lf 42334217707533) (lf 3391821) (lf 7305658340891777351716) (lf 42334217707533)) (node (lf 12684992683) (lf 7379409281792660979736) (lf 12684992683) (lf 12684992683)) (node (lf 113263389532298) (lf 9371864822732938641460) (lf 113263389532298) (lf 113263389532298)) (node (lf 197920146653224) (lf 891820489163980868) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 1107978974740758570) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 8043537106642709839900) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948559) (lf 8043708269816829296716) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513076) (lf 747672313121783816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 981871590655615114) (lf 918829992434565166) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094074925) (lf 7527055300772736909352) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 891801246301208588) (lf 8120901717) (lf 8120901717)) (node (lf 16980353213) (lf 7305676342096147333132) (lf 16980353213) (lf 16980353213))) (node (node (lf 161631833538599) (lf 5829873768000938803216) (lf 161631833538599) (lf 161631833538599)) (node (lf 178125984563269) (lf 7822230229749414133804) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 90168610930724) (lf 17114587355) (lf 17114587355)) (node (lf 3473695) (lf 78073513263118) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1155205) (lf 3375405) (lf 7305649328194964455450) (lf 1155205)) (node (lf 89462576903014139050622984) (lf 9371702673355143708688) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118211393167559) (lf 9371909854331165917228) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 141298384650278) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7526974222789667537028) (lf 3490145) (lf 9002893903664964468772) (lf 7526974222789667537028)) (node (lf 105015105904783) (lf 7379472332187444281368) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432133) (lf 9371864823832450269238) (lf 14027432133) (lf 14027432133)) (node (lf 17114734799) (lf 5239505895649074839560) (lf 17114734799) (lf 17114734799))) (node (node (lf 116560313417860) (lf 734173610880778264) (lf 1107993268392067122) (lf 116560313417860)) (node (lf 1107989974287311014) (lf 9372026939125384740892) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327672045637) (lf 9150666044325327929434) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310192311) (lf 9002902895471056437256) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 981886984287633466) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 8043618178033072422952) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770185242) (lf 1157532865903755278) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3252619) (lf 9076707888363561631756) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432581) (lf 3473717) (lf 7453250302382673575962) (lf 84122371432581)) (node (lf 58827026571307) (lf 7527172381168909221904) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933166948361) (lf 9297996778346138517550) (lf 48933166948361) (lf 48933166948361)) (node (lf 942187) (lf 891806195512819754) (lf 942187) (lf 942187))) (node (node (lf 96216999387275) (lf 3408241) (lf 9002776811174164250662) (lf 96216999387275)) (node (lf 7583703081) (lf 7822230218754297856024) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 8855364999165921312826) (lf 14027448523) (lf 14027448523)) (node (lf 7986913395) (lf 7305550239107557474312) (lf 7986913395) (lf 7986913395))) (node (node (lf 1777817) (lf 918823944650850332) (lf 9002920942854914785348) (lf 1777817)) (node (lf 12416622761) (lf 9371765731446508404766) (lf 12416622761) (lf 12416622761)) (node (lf 16443482325) (lf 738665108095639560) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315055288) (lf 639588121087950860) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270353) (lf 981897979403911246) (lf 270353) (lf 270353)) (node (lf 516153) (lf 9371864816135868874792) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 765696601867165722) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 6272631653468280750094) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11476770955) (lf 3162439) (lf 9002902905366661087258) (lf 11476770955)) (node (lf 33538124898341) (lf 7526974227183351070744) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 7600896326860307644468) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 141300532297778) (lf 1892551) (lf 1892551))) (node (node (lf 44531361898509) (lf 3424633) (lf 9076689888258703278118) (lf 44531361898509)) (node (lf 63225878454323) (lf 6346391615862070296604) (lf 63225878454323) (lf 63225878454323)) (node (lf 1712209) (lf 9371900862525073948744) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 6272631650169745866760) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107389979) (lf 927833893154439208) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 9298140884738121613342) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577650887) (lf 725157614727577612) (lf 16577650887) (lf 16577650887)) (node (lf 67627146502203) (lf 7453223273088327909388) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 125905692598437) (lf 5829855753602429288464) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548449) (lf 9298275998224501112872) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 1107974029354909722) (lf 6376087639) (lf 6376087639)) (node (lf 3473689) (lf 765690005334343694) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1207006484530069517) (lf 3457359) (lf 747687706284572708) (lf 1207006484530069517)) (node (lf 12684992677) (lf 8855148807692109463576) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 9298086853637220974644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630370142498668586) (lf 1157559257807093828) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 417819) (lf 3441023) (lf 9002893906963499352106) (lf 417819)) (node (lf 12416622757) (lf 7600842270470639566876) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040562678857908) (lf 7453250292487068925960) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 8855220874082240544808) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 1107962482805096460) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 765688910654554124) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8486322024707362447522) (lf 7600761199080276983824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 7527109346167288709164) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 1157532867380150308) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 9076680867865308987406) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1613957) (lf 3522861) (lf 738675009471676442) (lf 1613957)) (node (lf 97318121824393) (lf 7600833256674315042832) (lf 97318121824393) (lf 97318121824393)) (node (lf 126457663258823) (lf 7379508373079091216430) (lf 126457663258823) (lf 126457663258823)) (node (lf 2105567) (lf 909818394999078950) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980976582788) (lf 3195235) (lf 9002902910864219226148) (lf 7527046286980976582788)) (node (lf 12819226791) (lf 9371720692151699734552) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 9372026953419035902006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114456239) (lf 6272523563778688778248) (lf 17114456239) (lf 17114456239))) (node (node (lf 14429905055) (lf 810737553325326360) (lf 1107994367903711282) (lf 14429905055)) (node (lf 3825655833) (lf 8043537107742221467678) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 9372081016405773746266) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957968232630) (lf 9076707886164538376200) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14966579355) (lf 1144016570873266234) (lf 14966579355) (lf 14966579355)) (node (lf 8523341871) (lf 7527172394363048755240) (lf 8523341871) (lf 8523341871)) (node (lf 121510733373595) (lf 1157536164438687758) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 1107962482335334412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 3408193) (lf 882790193923768346) (lf 92919001391241)) (node (lf 1342130966965370923) (lf 9371846788543219826704) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119310502125765) (lf 7822320302841473335342) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876131) (lf 1157536166317735978) (lf 1876131) (lf 1876131))) (node (node (lf 113811198713999) (lf 3506545) (lf 891803990382493734) (lf 113811198713999)) (node (lf 11879702673) (lf 7600896311467144855576) (lf 11879702673) (lf 11879702673)) (node (lf 14027448463) (lf 9298140900131284402234) (lf 14027448463) (lf 14027448463)) (node (lf 7986896947) (lf 639585922064695304) (lf 7986896947) (lf 7986896947))) (node (node (lf 14563877001) (lf 756694358199435294) (lf 1107993268660912196) (lf 14563877001)) (node (lf 16711622825) (lf 9297996769550045495326) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907527) (lf 765700456466169864) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979451) (lf 693631311784656908) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 1117009266760155220) (lf 1319057) (lf 1319057)) (node (lf 466977) (lf 9371873823335123632168) (lf 466977) (lf 466977)) (node (lf 8389369885) (lf 88521021210650) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 7453223274187839537166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13624270987) (lf 3293511) (lf 9076707896060143026202) (lf 13624270987)) (node (lf 11068316686594672508940) (lf 8855139800492854706200) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486237360290627659) (lf 7527172400960118521908) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503777959) (lf 141300800766002) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 909818392381833254) (lf 82209907429036952849055752)) (node (lf 7717969971) (lf 7600770212876601507868) (lf 7717969971) (lf 7717969971)) (node (lf 5436465169) (lf 9150566955237920948296) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781667380) (lf 7453223270889304653832) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 102814874558603) (lf 1116985077504344104) (lf 102814874558603) (lf 102814874558603)) (node (lf 104466222637210) (lf 9372080983420424912926) (lf 104466222637210) (lf 104466222637210)) (node (lf 16577716439) (lf 1157515273583230988) (lf 16577716439) (lf 16577716439)) (node (lf 2072701) (lf 7231871351402665394188) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 6862873421732043227152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 2105529) (lf 7379481350381815316524) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 84671053381658) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 9002776797980024717326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112709673787531) (lf 3539285) (lf 7453250307880231714852) (lf 112709673787531)) (node (lf 26941189316623) (lf 6346436649659320827928) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 9150548929844295155764) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517037) (lf 909835981346619425) (lf 16980517037) (lf 16980517037))) (node (node (lf 14295474329) (lf 734170311808974864) (lf 9002902914162754109482) (lf 14295474329)) (node (lf 16443154597) (lf 9371765730346996776988) (lf 16443154597) (lf 16443154597)) (node (lf 8855378520966094717072) (lf 9298140911126400680014) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 882780298319118344) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958028) (lf 963869287243235380) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 7527082322370501181480) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 1157509776159227918) (lf 14564384921) (lf 14564384921)) (node (lf 17114783935) (lf 1098955282677383180) (lf 17114783935) (lf 17114783935))) (node (node (lf 1384489) (lf 7379409277394614468624) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 7600959372857044434988) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9371950412022486253726) (lf 1157533966891794468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326245) (lf 9076689875064563744782) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1335429) (lf 3326247) (lf 9076897040647423164430) (lf 1335429)) (node (lf 3288670247) (lf 9297870661063897497616) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 8043699245025388494892) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 141298251022372) (lf 761945) (lf 761945))) (node (node (lf 112709673787525) (lf 3359067) (lf 891802890870865956) (lf 112709673787525)) (node (lf 97318524510375) (lf 7527028270378879615000) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 8855274924974350483510) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573095084) (lf 1157559258209747018) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14295474309) (lf 819744752043212816) (lf 909820591405088810) (lf 14295474309)) (node (lf 65424633258023) (lf 7527172387765978988572) (lf 65424633258023) (lf 65424633258023)) (node (lf 133055538446548) (lf 9372062995410194464846) (lf 133055538446548) (lf 133055538446548)) (node (lf 13798705064518622036022) (lf 74774978379784) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 121506572230797) (lf 981884785264377910) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 7379517376979811090472) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 1157516373229092878) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 9002893890470824935436) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 7453232287984164061210) (lf 40134926016521)) (node (lf 828759099802173604) (lf 9150395787665754980368) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 48933166964805) (lf 7896026214343152943150) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810593) (lf 93461844148257) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 3178857) (lf 909817292870205476) (lf 43433863667727)) (node (lf 3288719401) (lf 7527055291976643887128) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534087) (lf 8855337977568157040698) (lf 52232104534087) (lf 52232104534087)) (node (lf 139653413453998) (lf 630578722809937928) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 14362787998) (lf 963859940656201752) (lf 1108019656671526962) (lf 14362787998)) (node (lf 3825541145) (lf 8043564129339985739806) (lf 3825541145) (lf 3825541145)) (node (lf 1810645) (lf 88520082333708) (lf 1810645) (lf 1810645)) (node (lf 8121147509) (lf 6051171644292049518604) (lf 8121147509) (lf 8121147509))) (node (node (lf 14966579343) (lf 1117002669690388552) (lf 14966579343) (lf 14966579343)) (node (lf 17114325179) (lf 8855337967672552390696) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 1107974028549603342) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 7231817309306648477710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 900803498022609028) (lf 3547567) (lf 84670583029786) (lf 900803498022609028)) (node (lf 6862972516324592599178) (lf 9372080975723843518480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502109321) (lf 9371909855430677545006) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 93466675986465) (lf 2007269) (lf 2007269))) (node (node (lf 783713206245908618) (lf 3309941) (lf 7305793449980110340134) (lf 783713206245908618)) (node (lf 11879653521) (lf 7822320290746845429784) (lf 11879653521) (lf 11879653521)) (node (lf 122609439694991) (lf 9372062984415078187066) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007157) (lf 7231817306008113594376) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 900809546275553310) (lf 1098987168917782598) (lf 50029859676187)) (node (lf 34638576050203) (lf 7600977379558972555294) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384967) (lf 882794046778015752) (lf 14564384967) (lf 14564384967)) (node (lf 68727731871803) (lf 9076491715581447454732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29140078370853) (lf 1117012565295038554) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 9150548923247225389096) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 891801247240732698) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 747675606824828942) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3244363) (lf 6272640672762163413028) (lf 1155085)) (node (lf 103915460059301) (lf 6420178589958019465240) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455051) (lf 7600977391653600460852) (lf 113813212455051) (lf 113813212455051)) (node (lf 197920146980936) (lf 10805526578) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 97316510998665) (lf 3391869) (lf 891806189405749290) (lf 97316510998665)) (node (lf 33538661834789) (lf 7379454319987958022172) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 9298276015816687157320) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 7305658325498614562824) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 963864889196724268) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124085) (lf 7895981175048344272936) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 76974471397388) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227422780) (lf 747674512145039372) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1324087980348211239) (lf 8043465042451602014224) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1613893) (lf 7379508371979579588652) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 765702107411333156) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 909805195020877838) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1122437) (lf 3244331) (lf 6272631660065350516762) (lf 1122437)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 31338833158153) (lf 31338833158153)) (node (lf 179225630408775) (lf 9371873825534146887724) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 91262820859937) (lf 729169) (lf 729169))) (node (node (lf 112711552835717) (lf 3408225) (lf 90168141168676) (lf 112711552835717)) (node (lf 11879702671) (lf 9371702677753190219800) (lf 11879702671) (lf 11879702671)) (node (lf 14832738507) (lf 9150485880549023481910) (lf 14832738507) (lf 14832738507)) (node (lf 17114734823) (lf 1157560360539963508) (lf 17114734823) (lf 17114734823))) (node (node (lf 116558702772356) (lf 927831143100301328) (lf 891820483057057842) (lf 116558702772356)) (node (lf 16577405111) (lf 9150566931048665137180) (lf 16577405111) (lf 16577405111)) (node (lf 16242131158) (lf 9372026971011221946454) (lf 16242131158) (lf 16242131158)) (node (lf 140204310421719) (lf 9076680864566774104072) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302559) (lf 927843788759089210) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9150404808059149271080) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978123) (lf 88520215904270) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105593) (lf 9076689873965052117004) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188989886728896521) (lf 3326259) (lf 765696602404110362) (lf 1188989886728896521)) (node (lf 828759099802157192) (lf 8043618164838932889616) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5973286983) (lf 8043618181331607306286) (lf 5973286983) (lf 5973286983)) (node (lf 2105553) (lf 882798990016725025) (lf 2105553) (lf 2105553))) (node (node (lf 9961593105864873607183) (lf 3359083) (lf 7231889380094826070054) (lf 9961593105864873607183)) (node (lf 3288702993) (lf 7379508360984463310872) (lf 3288702993) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 8043699252721969889338) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974449) (lf 6272532570977943535624) (lf 1974449) (lf 1974449))) (node (node (lf 10330573028833030774792) (lf 819744752848519196) (lf 9002902928456405270596) (lf 10330573028833030774792)) (node (lf 12416639145) (lf 7379517371482252951582) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 1157502079175065608) (lf 14564368581) (lf 14564368581)) (node (lf 1153058410315284696) (lf 7305550241306580729868) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 270367) (lf 1080976071694614604) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 7896125290236420390952) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 738678859909857306) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 9076491716680959082510) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793767399556) (lf 3260741) (lf 9076680874462378754074) (lf 7379454317793767399556)) (node (lf 837765199679471754) (lf 6420169582758764707864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 972888033719779464) (lf 9372080992216517935150) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547813) (lf 108856349179937) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310794) (lf 3309943) (lf 882796794617561126) (lf 927837191354310794)) (node (lf 3691421747) (lf 9372026936926361485336) (lf 3691421747) (lf 3691421747)) (node (lf 13893165199) (lf 9150512912042392404040) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867093) (lf 9076491713382424199176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676955) (lf 837761900606865448) (lf 1107996567195795530) (lf 3959676955)) (node (lf 67623924949035) (lf 8043744273325080887326) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577667287) (lf 909815644542287880) (lf 16577667287) (lf 16577667287)) (node (lf 69827243630651) (lf 738667308058443788) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 160532187676709) (lf 1144050655733727352) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 9150666016837537234984) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 1157536165243994138) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 9002758783581515202574) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42334217805837) (lf 3440973) (lf 7453232293481722200100) (lf 42334217805837)) (node (lf 11611234445) (lf 7526983234382605828120) (lf 11611234445) (lf 11611234445)) (node (lf 119860459298954) (lf 7822347327737772490804) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255266891) (lf 891820487016497220) (lf 8255266891) (lf 8255266891))) (node (node (lf 7674638256168252850316) (lf 3539325) (lf 93466676052010) (lf 7674638256168252850316)) (node (lf 64325524299813) (lf 7379472334386467536924) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448465) (lf 9298140910026889052236) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618382004) (lf 765686706799460360) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 981886983952629915) (lf 927837191689322542) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 7600842277067709333544) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 1157533965281181708) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204125884) (lf 7453250294686092181516) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 100617059377319) (lf 6198808649475800924176) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521434181) (lf 9371756731943835041836) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 141298250432548) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 7305793436785970806798) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 11074117765) (lf 3391789) (lf 7453223280784909303834) (lf 11074117765)) (node (lf 97318121824421) (lf 6420241635954756255760) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486189767) (lf 9372026947921477763116) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 882796790993436705) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 9076680879959936892964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 7527046284777389129752) (lf 12819226795) (lf 12819226795)) (node (lf 14832738501) (lf 9150566945342316298294) (lf 14832738501) (lf 14832738501)) (node (lf 17114734767) (lf 5682227753418909384712) (lf 17114734767) (lf 17114734767))) (node (node (lf 12282224793) (lf 756694357796782104) (lf 107760327360562) (lf 12282224793)) (node (lf 1515577) (lf 9372062967922403770396) (lf 1515577) (lf 1515577)) (node (lf 1531274456747122756) (lf 9372026973210245202010) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 135805189939383) (lf 9076689871766028861448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613844549646) (lf 1080966176089964602) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 8855274917277769089064) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 891801246435426318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 909804098730672140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454789) (lf 3359031) (lf 9002776804577094483994) (lf 92918464454789)) (node (lf 10994736881380318609451) (lf 7600959357463881646096) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 4899512329) (lf 9371783754641110941742) (lf 4899512329) (lf 4899512329)) (node (lf 23757471850) (lf 891806193365336106) (lf 23757471850) (lf 23757471850))) (node (node (lf 113809185431691) (lf 3441009) (lf 9076563787469136674854) (lf 113809185431691)) (node (lf 7583703057) (lf 9371756720948718764056) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 9150512904345811009594) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255348851) (lf 7453124191697502322696) (lf 8255348851) (lf 8255348851))) (node (node (lf 12416393353) (lf 927831143905607708) (lf 909834885056249924) (lf 12416393353)) (node (lf 12416622745) (lf 7379535385880762466334) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 747672307484598280) (lf 16443416773) (lf 16443416773)) (node (lf 1153058410180837560) (lf 6051225687487578062860) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1319071) (lf 1117005968225271886) (lf 1319071) (lf 1319071)) (node (lf 516129) (lf 7896134297435675148328) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 765700457674129434) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 738668407570071566) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624254603) (lf 3211591) (lf 9076689881661633511450) (lf 13624254603)) (node (lf 24741897609229) (lf 7600761203478323494936) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 7822257255745224917044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 111055640870945) (lf 1892519) (lf 1892519))) (node (node (lf 44531361898505) (lf 3449251) (lf 891803993872318502) (lf 44531361898505)) (node (lf 7717953587) (lf 6641539521041959993372) (lf 7717953587) (lf 7717953587)) (node (lf 5436465229) (lf 8855401035659521736776) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681428) (lf 738665109035188232) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 87421711769739) (lf 963862690173468712) (lf 87421711769739) (lf 87421711769739)) (node (lf 105015911211163) (lf 9371927861033094037534) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761479) (lf 693631310643806220) (lf 1761479) (lf 1761479)) (node (lf 114248139091603013227069498) (lf 738667312890281996) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 125906229502117) (lf 6346364587667236257808) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105533) (lf 9372062974519473537064) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 1157560354500165658) (lf 6376087631) (lf 6376087631)) (node (lf 3490073) (lf 7231889366900686536718) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1207006484530167821) (lf 3391829) (lf 765702099962249252) (lf 1207006484530167821)) (node (lf 11611185293) (lf 9150296712871999160344) (lf 11611185293) (lf 11611185293)) (node (lf 51132458688581) (lf 9371873829932193398836) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517093) (lf 1107993268392067105) (lf 16980517093) (lf 16980517093))) (node (node (lf 18388238362) (lf 3473791) (lf 9076680883258471776298) (lf 18388238362)) (node (lf 16443187381) (lf 9150395794262824747036) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 9372081008709192351820) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 9002776794681489833992) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799962124) (lf 837768497676632116) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107741) (lf 9150368779262130241576) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 1157560353560641548) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893577273406) (lf 882782497342373900) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1035923583082487970) (lf 6346391609265000529936) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 112713432342661) (lf 7600896322462261133356) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 891802890870751265) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 882783600478027790) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 13221798021) (lf 3359023) (lf 6272640667264605274138) (lf 13221798021)) (node (lf 101716168335497) (lf 7379481334988652527632) (lf 101716168335497) (lf 101716168335497)) (node (lf 126458200129735) (lf 7527082325669036064814) (lf 126458200129735) (lf 126458200129735)) (node (lf 1826977) (lf 1157536166049300518) (lf 1826977) (lf 1826977))) (node (node (lf 1171471) (lf 3228003) (lf 9076689887159191650340) (lf 1171471)) (node (lf 11745419407) (lf 6641611576436974796824) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 9298276005921082507318) (lf 1695823) (lf 1695823)) (node (lf 139654084739278) (lf 630578717978099720) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 12215107736) (lf 819744752580083736) (lf 108859839004722) (lf 12215107736)) (node (lf 8120639543) (lf 6862963501421172195358) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 9298276037806919712880) (lf 16443449557) (lf 16443449557)) (node (lf 9150697582724241866934) (lf 909801899707416584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 105014032031887) (lf 918844286085726280) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 7600959370658021179432) (lf 8523341855) (lf 8523341855)) (node (lf 14967070923) (lf 1098956382188871694) (lf 14967070923) (lf 14967070923)) (node (lf 3482023) (lf 6051225688587089690638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3440961) (lf 891797393312727066) (lf 110511187435657)) (node (lf 102816082665643) (lf 8043708236831480463376) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 8855337970971087274030) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 1098971775351734305) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3539313) (lf 909818389160411174) (lf 96217938911371)) (node (lf 16174686383) (lf 8043618169236979400728) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 9371927876426256826426) (lf 122609439695047) (lf 122609439695047)) (node (lf 8255332403) (lf 6051225685288554807304) (lf 8255332403) (lf 8255332403))) (node (node (lf 14564139161) (lf 783715955963707422) (lf 9002920943954426413126) (lf 14564139161)) (node (lf 16711622809) (lf 9371783745845017919518) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822150) (lf 74770146402312) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727732068443) (lf 7231817308207136849932) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1351843) (lf 1135023665269669972) (lf 1351843) (lf 1351843)) (node (lf 1056825) (lf 7896161319033439420456) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 84671052791834) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 9002749776382260445198) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11476885643) (lf 3342663) (lf 909811795312066586) (lf 11476885643)) (node (lf 11068316686594672459788) (lf 9150287705672744402968) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246156383649867) (lf 7600959377255090946100) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8121098313) (lf 134151224066098) (lf 8121098313) (lf 8121098313))) (node (node (lf 79724190736521) (lf 3244411) (lf 9076897053841562697766) (lf 79724190736521)) (node (lf 7718002739) (lf 8043492070646436053020) (lf 7718002739) (lf 7718002739)) (node (lf 5436448841) (lf 9298140907827865796680) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028083) (lf 738665113867026440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 120407060603019) (lf 1144006675268616232) (lf 120407060603019) (lf 120407060603019)) (node (lf 855787295844155546) (lf 7379472340983537303592) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577650887) (lf 747686058225090572) (lf 16577650887) (lf 16577650887)) (node (lf 68727732084829) (lf 7305658327697637818380) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8412526037914533249156) (lf 7379382255796850196496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1450145) (lf 7527055302971760164908) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 141297579933722) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 9076563774274997141518) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95118293049483) (lf 3359063) (lf 9002776810074652622884) (lf 95118293049483)) (node (lf 34637770743847) (lf 6420223625954293252120) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458444) (lf 9371909858729212428340) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16174915757) (lf 909835987185123398) (lf 16174915757) (lf 16174915757))) (node (node (lf 12147957893) (lf 734172510832263184) (lf 9076689890457726533674) (lf 12147957893)) (node (lf 1098981675520925860) (lf 7379535384781250838556) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698602709) (lf 9371927887421373104206) (lf 14698602709) (lf 14698602709)) (node (lf 66528440148023) (lf 891787497708077064) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537361549) (lf 981883685752750132) (lf 10537361549) (lf 10537361549)) (node (lf 16980091067) (lf 7600869298665473605672) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 738668406630522894) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708849987774) (lf 1107962482066341900) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 26940786663461) (lf 7526983229984559317008) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284611965060) (lf 7822320301741961707564) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778333) (lf 909817295487451172) (lf 778333) (lf 778333)) (node (lf 3162407) (lf 891790799732785166) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1335435) (lf 3424553) (lf 1098956382592204814) (lf 1335435)) (node (lf 31338833174537) (lf 6641584550441164013584) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834058006599) (lf 9371864818334892130348) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 765703198936973345) (lf 761937) (lf 761937))) (node (node (lf 95118293082253) (lf 3539291) (lf 909817289648783396) (lf 95118293082253)) (node (lf 97318524510351) (lf 7600815246673852039192) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849541) (lf 9150422830154240180278) (lf 121509793849541) (lf 121509793849541)) (node (lf 131956697825452) (lf 1157560357721391178) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14295670941) (lf 837759150552727568) (lf 9076897056040585953322) (lf 14295670941)) (node (lf 65425170161703) (lf 8043699236229295472668) (lf 65425170161703) (lf 65425170161703)) (node (lf 14631485652) (lf 9372081009808703979598) (lf 14631485652) (lf 14631485652)) (node (lf 140204444672215) (lf 7305793433487435923464) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861581) (lf 1144014371850010678) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 7527091329569755938856) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 765690004797399054) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 882782500966400012) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 9002758790178584969242) (lf 40134926082057)) (node (lf 792726454291169416) (lf 7379517363785671557136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899528773) (lf 9150404811357684154414) (lf 4899528773) (lf 4899528773)) (node (lf 1777873) (lf 93469293297706) (lf 1777873) (lf 1777873))) (node (node (lf 1215997190170869775) (lf 3211625) (lf 1098968477220110372) (lf 1215997190170869775)) (node (lf 3288719377) (lf 7600842268271616311320) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 9150485882748046737466) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 5682236760618164142088) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 981874339165716504) (lf 134148606820402) (lf 1253401)) (node (lf 8120639529) (lf 6862999530218191224862) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 88521021857818) (lf 16443416773) (lf 16443416773)) (node (lf 8121147481) (lf 6124958620587021942796) (lf 8121147481) (lf 8121147481))) (node (node (lf 14966841503) (lf 1135017068199903304) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 9371846801737359360040) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 1157560353694859278) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7305604285601620901902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 900812294115631236) (lf 3178821) (lf 7305793443383040573466) (lf 900812294115631236)) (node (lf 837765199746654370) (lf 5829873772398985314328) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 972891882211819716) (lf 9150666020136072118318) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1876165) (lf 141298653675562) (lf 1876165) (lf 1876165))) (node (node (lf 927828394321764490) (lf 3211639) (lf 7453367402570055188518) (lf 927828394321764490)) (node (lf 16174686377) (lf 8043681219631762702360) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 9372080998813587701818) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159669) (lf 7305604282303086018568) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3959660571) (lf 918823944785068062) (lf 1107994368172539974) (lf 3959660571)) (node (lf 67624193450027) (lf 8043699237328807100446) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577667287) (lf 1157532865501102088) (lf 16577667287) (lf 16577667287)) (node (lf 69827243696219) (lf 693631316616495116) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1315079681447624741) (lf 1135026963804553306) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564857) (lf 9371909852132142661672) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 1157533966220705818) (lf 16980353237) (lf 16980353237)) (node (lf 3391763) (lf 7231871352502177021966) (lf 3391763) (lf 3391763)))) (node (node (node (lf 24740957921293) (lf 3293515) (lf 747687701452734500) (lf 24740957921293)) (node (lf 95119232770189) (lf 6641539518842936737816) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 7822338320538517733428) (lf 120410282221707) (lf 120410282221707)) (node (lf 197920146980904) (lf 17247977522) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 114910844559497) (lf 3416479) (lf 909820588183666730) (lf 114910844559497)) (node (lf 64325524299827) (lf 7527028272577902870556) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 9372062992111659581512) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 7453232278088559411208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073868939) (lf 837765199141748782) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 6715398561528040243240) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 882794047046451212) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498824769596) (lf 765688905822715916) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 161631296618535) (lf 9150269686876188377104) (lf 161631296618535) (lf 161631296618535)) (node (lf 46734412161093) (lf 7527082324569524437036) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 90163309215777) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 1098956382189010958) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 11074084997) (lf 3309867) (lf 738675004639838234) (lf 11074084997)) (node (lf 3825541157) (lf 8043537100045640073232) (lf 3825541157) (lf 3825541157)) (node (lf 179226167279687) (lf 8043735273822407524396) (lf 179226167279687) (lf 179226167279687)) (node (lf 729121) (lf 91270270042150) (lf 729121) (lf 729121))) (node (node (lf 112711552966797) (lf 3440993) (lf 7305793448880598712356) (lf 112711552966797)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 9371846809433940754486) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175128783) (lf 141303619731572) (lf 16175128783) (lf 16175128783))) (node (node (lf 116560313417880) (lf 1116982327450206224) (lf 909834881834975282) (lf 116560313417880)) (node (lf 12819292327) (lf 9298140883638609985564) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 9372062999808240975958) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 882780301943144456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960966121102983182) (lf 954865386523361338) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228341791) (lf 9371765736944066543656) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195851) (lf 141296774037518) (lf 67626341195851) (lf 67626341195851)) (node (lf 2105585) (lf 891789700221157388) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188989886728962057) (lf 3391797) (lf 7231889373497756303386) (lf 1188989886728962057)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 8855274920576303972398) (lf 4899528713) (lf 4899528713)) (node (lf 1712289) (lf 1157532867782803498) (lf 1712289) (lf 1712289))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 7305676356389798494246) (lf 1216014783430770703)) (node (lf 7583703085) (lf 7527082313574408159256) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 9371864826031473524794) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174948529) (lf 639585917232857096) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253513) (lf 837759151358033948) (lf 9076689904751377694788) (lf 1253513)) (node (lf 12416639129) (lf 8043600158137004769310) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 725164211529007112) (lf 16443449557) (lf 16443449557)) (node (lf 1153058410315284664) (lf 7453124193896525578252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270365) (lf 1135019267223158860) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 8043699242826365239336) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 747686059164614682) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 693632416128122894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597722763) (lf 3293509) (lf 882790197547794458) (lf 9597722763)) (node (lf 1417261) (lf 6862891440528599253016) (lf 1417261) (lf 1417261)) (node (lf 972891882211819656) (lf 9371765743541136310324) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15369543845) (lf 108862456250418) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3342711) (lf 7453376409769309945894) (lf 1187857)) (node (lf 63225610018867) (lf 9372062965723380514840) (lf 63225610018867) (lf 63225610018867)) (node (lf 14966972559) (lf 9371873840927309676616) (lf 14966972559) (lf 14966972559)) (node (lf 68727597867061) (lf 693629117593239560) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107160603) (lf 900812295390167080) (lf 1108019656939978868) (lf 6107160603)) (node (lf 67623924949019) (lf 8855419026968287068190) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967038151) (lf 1157559253780561928) (lf 14967038151) (lf 14967038151)) (node (lf 69827243499579) (lf 7231862344203410636812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413531813) (lf 1144052854756982908) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 9298239969427482083368) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 1098966830100152346) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 9076545759876487626766) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1206988891270283277) (lf 3457357) (lf 9002758795676143108132) (lf 1206988891270283277)) (node (lf 11879686309) (lf 7600770210677578252312) (lf 11879686309) (lf 11879686309)) (node (lf 119860593516682) (lf 8043708256622689763380) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255266859) (lf 1157533969039278148) (lf 8255266859) (lf 8255266859))) (node (node (lf 7674638256168252850312) (lf 3359103) (lf 7305793452179133595690) (lf 7674638256168252850312)) (node (lf 11363716799950966136882) (lf 6862972507520915324956) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 9371927886321861476428) (lf 14027432137) (lf 14027432137)) (node (lf 9150688575524852891828) (lf 7231889363602151653384) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 981886983818403978) (lf 954858789453594670) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107765) (lf 7822203205952626606120) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 1157559254048997388) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 9002776796880513089548) (lf 2089087) (lf 2089087))) (node (node (lf 127005875364007) (lf 6420169578360718196752) (lf 127005875364007) (lf 127005875364007)) (node (lf 178126521466949) (lf 9297978762848117375020) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 882795691481792545) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 7453367389375915655182) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221601413) (lf 3457325) (lf 9002749782979330211866) (lf 13221601413)) (node (lf 101716168335525) (lf 7379472327789397770256) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575865450695) (lf 9372062976718496792620) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827033) (lf 1157532867514368038) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582794) (lf 3539297) (lf 882795695105933348) (lf 7527046286980976582794)) (node (lf 11745452175) (lf 7600833261072361553944) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 9371927874227233570870) (lf 121509793800333) (lf 121509793800333)) (node (lf 16174932143) (lf 6051162634893771505672) (lf 16174932143) (lf 16174932143))) (node (node (lf 14429708441) (lf 774708756306296856) (lf 909835981346619442) (lf 14429708441)) (node (lf 3825655861) (lf 9372080982320913285148) (lf 3825655861) (lf 3825655861)) (node (lf 1531287651155116117) (lf 9298276025712291807322) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9372063017957968363734) (lf 891787501197901832) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10671579279) (lf 1116994973108994106) (lf 10671579279) (lf 10671579279)) (node (lf 8523341879) (lf 9150422822457658785832) (lf 8523341879) (lf 8523341879)) (node (lf 14832853195) (lf 1157533965415399438) (lf 14832853195) (lf 14832853195)) (node (lf 3350935) (lf 9076897039547911536652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3350935) (lf 9076563780872066908186) (lf 110510650499205)) (node (lf 1342130966160048171) (lf 7822320286348798918672) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 99135164195684672269221896) (lf 7527172397661583638574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 1157533967294447658) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3457393) (lf 765703204305715238) (lf 96217938927759)) (node (lf 11879702701) (lf 7379517368183718068248) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 9150548933142830039098) (lf 14027448519) (lf 14027448519)) (node (lf 7852679219) (lf 9002650693891923230728) (lf 7852679219) (lf 7852679219))) (node (node (lf 14563877001) (lf 954852741669879836) (lf 9076897070334237114436) (lf 14563877001)) (node (lf 16711622837) (lf 7600896314765679738910) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1157516372826439688) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 6125012663782550487052) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319069) (lf 1135020366734786638) (lf 1319069) (lf 1319069)) (node (lf 499745) (lf 8855364989270316662824) (lf 499745) (lf 499745)) (node (lf 8389369933) (lf 1157518573057687578) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 7231862345302922264590) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10403045515) (lf 3227975) (lf 891797396802551834) (lf 10403045515)) (node (lf 33538124898317) (lf 7895909108658213191704) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829174317131) (lf 8855274923874838855732) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781959) (lf 111061479538738) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 9002920926362240368678) (lf 82209907429036952849072140)) (node (lf 3959873587) (lf 6862900449926877265948) (lf 3959873587) (lf 3959873587)) (node (lf 5436465225) (lf 9150548940839411433544) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681396) (lf 7231862342004387381256) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 102815008792731) (lf 981877088682983464) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 9372026940224896368670) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2023639) (lf 725164211797442572) (lf 2023639) (lf 2023639)) (node (lf 114248065300118170422165562) (lf 6272640659568023879692) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6641602578041397330052) (lf 6420151563962208682000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1515697) (lf 9372080988917983051816) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 84670582890522) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 7305676343195658960910) (lf 3522841) (lf 3522841)))) (node (node (node (lf 86321394720907) (lf 3424597) (lf 7231889378995314442276) (lf 86321394720907)) (node (lf 6936768500368374268044) (lf 9297870665461944008728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 8043735278220454035508) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175112397) (lf 1157560357318737988) (lf 16175112397) (lf 16175112397))) (node (node (lf 10537345157) (lf 3506559) (lf 882798993640816682) (lf 10537345157)) (node (lf 12685058213) (lf 6863008536317934354460) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 9150539936938691559502) (lf 14027399313) (lf 14027399313)) (node (lf 66528440377431) (lf 9076563770976462258184) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10478164998020239958042) (lf 900818892459933748) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107381) (lf 9371729708147047514152) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 725164211931660302) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893308837950) (lf 891789696731332620) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1035927981128999074) (lf 6641539514444890226704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377247941) (lf 7822257251347178405932) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 891802896977936420) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 7453376396575170412558) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1122313) (lf 3457327) (lf 747682203894595610) (lf 1122313)) (node (lf 97318121808009) (lf 7600842263873569800208) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200178887) (lf 7600869301964008489006) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810649) (lf 1157559255793827878) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3260771) (lf 891802894360690724) (lf 25840603766799)) (node (lf 12819226767) (lf 6715398552731947221016) (lf 12819226767) (lf 12819226767)) (node (lf 44535523139655) (lf 9372062982216054931510) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654084739246) (lf 7305541231908302716936) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14362591384) (lf 837759151089598488) (lf 1098989367538040882) (lf 14362591384)) (node (lf 3825639465) (lf 8043555122140730982430) (lf 3825639465) (lf 3825639465)) (node (lf 1777877) (lf 9372063014101892137072) (lf 1777877) (lf 1777877)) (node (lf 9372063017957162926262) (lf 1098953084057321480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 122606218076303) (lf 927851485340483656) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 7822320299542938452008) (lf 12819325111) (lf 12819325111)) (node (lf 14967070875) (lf 1098966829294845966) (lf 14967070875) (lf 14967070875)) (node (lf 3514795) (lf 6125012664882062114830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3473729) (lf 909811792090644506) (lf 110512261177481)) (node (lf 96218878664843) (lf 9371873810140984098832) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 9150485876150976970798) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892515) (lf 1157559256062263338) (lf 1892515) (lf 1892515))) (node (node (lf 113810124955787) (lf 3178869) (lf 1098969576328544294) (lf 113810124955787)) (node (lf 11879686313) (lf 9371783742546483036184) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 9150666026733141884986) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 6125012661583527231496) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 810737553727979550) (lf 9076707920249398837318) (lf 1269787)) (node (lf 1531963) (lf 7600959365160463040542) (lf 1531963) (lf 1531963)) (node (lf 1540282755513507910) (lf 88519813251080) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 68727732068411) (lf 7305604284502109274124) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1368227) (lf 1117010366271782998) (lf 1368227) (lf 1368227)) (node (lf 401441) (lf 8043735271623384268840) (lf 401441) (lf 401441)) (node (lf 14832853197) (lf 141297579343898) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 9076536752677232869390) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624369291) (lf 3457353) (lf 9076897047244492931098) (lf 13624369291)) (node (lf 97318390292645) (lf 9297861658262689251352) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188956235) (lf 7822320306140008218676) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8121098281) (lf 141303619682354) (lf 8121098281) (lf 8121098281))) (node (node (lf 114908697059469) (lf 3277179) (lf 1098969576731738150) (lf 114908697059469)) (node (lf 11289920815357227335731) (lf 9150296715071022415900) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 7583965261) (lf 9371927884122838220872) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 6272640657369000624136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073885339) (lf 837764099630121004) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366643761306) (lf 7527046293573482151976) (lf 103366643761306) (lf 103366643761306)) (node (lf 1777753) (lf 765688905285771276) (lf 1777753) (lf 1777753)) (node (lf 68727732084797) (lf 7453232280287582666764) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8412526040113556504708) (lf 7526956208386795044880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2105521) (lf 7600842279266732589100) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 747687708901818404) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 765690010166181902) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112710479093899) (lf 3408215) (lf 9076563786369625047076) (lf 112710479093899)) (node (lf 25841409253391) (lf 6641584554839210524696) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493409292) (lf 9372026952319524274228) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15369609389) (lf 1157559257941311558) (lf 15369609389) (lf 15369609389))) (node (node (lf 14295441541) (lf 734173610343907344) (lf 891806192895574058) (lf 14295441541)) (node (lf 1499191) (lf 7600896313666168111132) (lf 1499191) (lf 1499191)) (node (lf 16309215445) (lf 9150666037728258162766) (lf 16309215445) (lf 16309215445)) (node (lf 69826975031351) (lf 909801896485994504) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861595) (lf 1144013272338382900) (lf 12684861595) (lf 12684861595)) (node (lf 12685058221) (lf 7822230227550390878248) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 738678859104550926) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 76974001635340) (lf 2105473) (lf 2105473))) (node (node (lf 22542605918217) (lf 7600770206279531741200) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649892996) (lf 9371846803936382615596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 778329) (lf 1157559255659610148) (lf 778329) (lf 778329)) (node (lf 3211559) (lf 9002920913168100835342) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 10872766596) (lf 3162411) (lf 1107963581846962190) (lf 10872766596)) (node (lf 2751782921) (lf 7379454313390888255504) (lf 2751782921) (lf 2751782921)) (node (lf 1468220762757857351) (lf 7822347323339725979692) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056861) (lf 765703206922960934) (lf 1056861) (lf 1056861))) (node (node (lf 112710479126669) (lf 3318163) (lf 1098968476816916516) (lf 112710479126669)) (node (lf 11879702699) (lf 7822176175558769311768) (lf 11879702699) (lf 11879702699)) (node (lf 13758980293) (lf 9371783759039157452854) (lf 13758980293) (lf 13758980293)) (node (lf 138554572898476) (lf 111058862293025) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14295670917) (lf 900809545336029200) (lf 1098971775754993706) (lf 14295670917)) (node (lf 11437512784544570728498) (lf 8043708243428550230044) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16242098388) (lf 9372026969911710318676) (lf 16242098388) (lf 16242098388)) (node (lf 140204444672183) (lf 7453367386077380771848) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345229) (lf 900822190994817082) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 7822239234749645635624) (lf 16980091037) (lf 16980091037)) (node (lf 9150562459341049888920) (lf 765700456868823054) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105599) (lf 7453376395475658784780) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188972293469110281) (lf 3277107) (lf 9076545766473557393434) (lf 1188972293469110281)) (node (lf 828755251310133384) (lf 9371765723749927010320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 40136939708425) (lf 9371765740242601426990) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105561) (lf 93467145814058) (lf 2105561) (lf 2105561))) (node (node (lf 1216014782356914191) (lf 3309929) (lf 1107975676474867748) (lf 1216014782356914191)) (node (lf 7583703087) (lf 7822203197156533583896) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 9298059835337991585850) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200477232) (lf 6051171642093026263048) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1261056277933719577) (lf 1080953530968047640) (lf 135248118464562) (lf 1261056277933719577)) (node (lf 8120639513) (lf 8043591150937750011934) (lf 8120639513) (lf 8120639513)) (node (lf 1745093) (lf 141303619682337) (lf 1745093) (lf 1745093)) (node (lf 113643749955258445950812216) (lf 6272532573176966791180) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 1144024267454660680) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 7600977385056530694184) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 141296774627342) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 7453178238191565750286) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812294652502148) (lf 3195205) (lf 7453367395972985421850) (lf 900812294652502148)) (node (lf 783720904639398026) (lf 6198808653873847435288) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7969930299079227113608) (lf 9372026949020989390894) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876133) (lf 107756703334433) (lf 1876133) (lf 1876133))) (node (node (lf 927837190414786698) (lf 3252619) (lf 9002893904764476096550) (lf 927837190414786698)) (node (lf 16174686353) (lf 9371846792941266337816) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 9371864833728054919240) (lf 14966972615) (lf 14966972615)) (node (lf 68727329415253) (lf 7453178234893030866952) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6107144219) (lf 927831144039825438) (lf 9076897073632771997770) (lf 6107144219)) (node (lf 67624193450011) (lf 8043708244528061857822) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777879) (lf 891801246032773128) (lf 1777879) (lf 1777879)) (node (lf 69827243696187) (lf 6125057699778824273932) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 160531650773029) (lf 1117024659922944112) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564849) (lf 8855419032465845207080) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 909811792090505242) (lf 14832803997) (lf 14832803997)) (node (lf 3424531) (lf 7305658328797149446158) (lf 3424531) (lf 3424531)))) (node (node (node (lf 42333143965709) (lf 3342667) (lf 7231871364596804927524) (lf 42333143965709)) (node (lf 11611234469) (lf 6862900447727854010392) (lf 11611234469) (lf 11611234469)) (node (lf 119860593524939) (lf 8043699249423435006004) (lf 119860593524939) (lf 119860593524939)) (node (lf 197919609782312) (lf 891820483057057825) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 1098971775351799850) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 7600815248872875294748) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 9372081006510169096264) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513108) (lf 9002758780282980319240) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 837756402579759242) (lf 900815593925050414) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124061) (lf 7379481348182792060968) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 1157532865769537548) (lf 5973385289) (lf 5973385289)) (node (lf 16980549853) (lf 7231889365801174908940) (lf 16980549853) (lf 16980549853))) (node (node (lf 161631833489447) (lf 9297843639466133225488) (lf 161631833489447) (lf 161631833489447)) (node (lf 1459212463857270853) (lf 7600869300864496861228) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 90170758414372) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 1107963581577969678) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 13221568645) (lf 3326251) (lf 7231862351899992031258) (lf 13221568645)) (node (lf 2751766537) (lf 9297915697060171284496) (lf 2751766537) (lf 2751766537)) (node (lf 179226167328839) (lf 9371900847131911159852) (lf 179226167328839) (lf 179226167328839)) (node (lf 663585) (lf 91268122558502) (lf 663585) (lf 663585))) (node (node (lf 6346382602072256233604) (lf 3473761) (lf 7453367401470543560740) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 6641602569237720039448) (lf 11745452199) (lf 11745452199)) (node (lf 13758980237) (lf 9298077847537477845046) (lf 13758980237) (lf 13758980237)) (node (lf 16175128751) (lf 141303753949302) (lf 16175128751) (lf 16175128751))) (node (node (lf 116560313385092) (lf 734172511369134104) (lf 1098986069003108402) (lf 116560313385092)) (node (lf 16577388711) (lf 9371927859933582409756) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610181) (lf 9372081014206750490710) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 7453376393276635529224) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613844549658) (lf 963872585778118714) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 7379535391378320605224) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 882794047180668942) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 9002920912068589207564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083657228297) (lf 3424565) (lf 7305676349792728727578) (lf 9740205152083657228297)) (node (lf 32438747504683) (lf 9371783738148436525072) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120437257) (lf 9150422825756193669166) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445732885817342951584) (lf 891806189405683745) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 87420906365067) (lf 3375473) (lf 7453250308979743342630) (lf 87420906365067)) (node (lf 3288670225) (lf 7600869289869380583448) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 8043708259921224646714) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 7231763262812585050120) (lf 1990771) (lf 1990771))) (node (node (lf 1515673) (lf 900809546141335580) (lf 891820486546735172) (lf 1515673)) (node (lf 16711622839) (lf 9150404802561591132190) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 1157509775756574728) (lf 14832804037) (lf 14832804037)) (node (lf 9445854497302812229816) (lf 9002650696090946486284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270361) (lf 1144026466477916236) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 9150503887250951602216) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1157516374034399258) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 6125057700878335901710) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10403029131) (lf 3342661) (lf 7453376403172240179226) (lf 10403029131)) (node (lf 26941055131685) (lf 7379400274593406222360) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211803272) (lf 7527109350565335220276) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023655) (lf 108860308766770) (lf 2023655) (lf 2023655))) (node (node (lf 9346855575561) (lf 3408249) (lf 9002902911963730853926) (lf 9346855575561)) (node (lf 3959857203) (lf 9372080980121890029592) (lf 3959857203) (lf 3959857203)) (node (lf 8191291231262545068174) (lf 9150539933640156676168) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305913909) (lf 6125057697579801018376) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 918826693899681832) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924883483) (lf 9150566932148176764958) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827031) (lf 1157560353292206088) (lf 1827031) (lf 1827031)) (node (lf 67627683373115) (lf 7305649320498383061004) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 95119098552453) (lf 5756068777307456864272) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548465) (lf 9372026945722454507560) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 1157559254988521498) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 747675611656667150) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1207006483456327693) (lf 3490125) (lf 9076545771971115532324) (lf 1207006483456327693)) (node (lf 103915460010125) (lf 8043492068447412797464) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 9150512901047276126260) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1157536168062566468) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7453367404769078444074) (lf 7674638256168252833928)) (node (lf 11363716799950966136868) (lf 7379481341585722294300) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 9372026965513663807564) (lf 16174948557) (lf 16174948557)) (node (lf 9298262528114529304756) (lf 7305676339897124077576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 981886983952621706) (lf 981880387217866798) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094009373) (lf 7895990182247599030312) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 1107974028415385612) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893577470014) (lf 9076563773175485513740) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 819750800968704162) (lf 7379400270195359711248) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117111747322053) (lf 9371765739143089799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 882795697723179044) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 9002893891570336563214) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1351813) (lf 3506477) (lf 9076536759274302636058) (lf 1351813)) (node (lf 92919941079177) (lf 7527046280379342618640) (lf 92919941079177) (lf 92919941079177)) (node (lf 117661570236615) (lf 9372080991117006307372) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 1157533967026012198) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980775231620) (lf 3162467) (lf 7453376408669798318116) (lf 7527046286980775231620)) (node (lf 105015105872015) (lf 7822194189957278826520) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 9150666024534118629430) (lf 13758931085) (lf 13758931085)) (node (lf 15503843503) (lf 6124949611188743929864) (lf 15503843503) (lf 15503843503))) (node (node (lf 14429905049) (lf 783715955561054232) (lf 1098987168514752562) (lf 14429905049)) (node (lf 3825655849) (lf 7379454321087469649950) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230532) (lf 9372063002007264231514) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9372063017957968363702) (lf 9002920909869565952008) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12819095707) (lf 1135009371618508858) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 9371783751342576058408) (lf 4228243487) (lf 4228243487)) (node (lf 14832853147) (lf 909815644944941070) (lf 14832853147) (lf 14832853147)) (node (lf 3416479) (lf 1098955283080577036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261111941) (lf 3375425) (lf 765696607235948570) (lf 110512261111941)) (node (lf 1342130966965354539) (lf 9150485859658302554128) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455614661) (lf 7600959373956556062766) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990885) (lf 909820588183601185) (lf 1990885) (lf 1990885))) (node (node (lf 113810124972175) (lf 3482023) (lf 882796790993535014) (lf 113810124972175)) (node (lf 11879702697) (lf 9371765728147973521432) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255365235) (lf 9076437670186895654920) (lf 8255365235) (lf 8255365235))) (node (node (lf 12416393353) (lf 981874339434151964) (lf 1098986069406154820) (lf 12416393353)) (node (lf 12416524441) (lf 8043618172535514284062) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 765686706262515720) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827377979483) (lf 6272586616372495335436) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 1144027565989544014) (lf 1319065) (lf 1319065)) (node (lf 466993) (lf 9150512894450206359592) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 84665751052314) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 7305649321597894688782) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11476787339) (lf 3260743) (lf 9002920919765170602010) (lf 11476787339)) (node (lf 26941055082509) (lf 8043483061248158040088) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 9150422829054728552500) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 111059332055090) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 9076707902657212792870) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 7379409283991684235292) (lf 63225878470707) (lf 63225878470707)) (node (lf 7583965263) (lf 8855419050058031251528) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272185396) (lf 7305649318299359805448) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 120407194837147) (lf 1080956280485314600) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466222637226) (lf 9372062969021915398174) (lf 104466222637226) (lf 104466222637226)) (node (lf 14967038151) (lf 738678858970333196) (lf 14967038151) (lf 14967038151)) (node (lf 114248139087094465260372026) (lf 747674507313201164) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 8412526040113757855906) (lf 6641512492847125954576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1515681) (lf 6641611587432091074604) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 88521021800474) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 7453250295785603809294) (lf 3375389) (lf 3375389)))) (node (node (node (lf 95117487743115) (lf 3490133) (lf 7305676355290286866468) (lf 95117487743115)) (node (lf 1433647) (lf 9371657641756916432920) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9371900851529957670964) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517069) (lf 141300398506052) (lf 16980517069) (lf 16980517069))) (node (node (lf 12147990681) (lf 3539327) (lf 7453376411968333201450) (lf 12147990681)) (node (lf 16443220149) (lf 9150404801462079504412) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 9298113889528636407886) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 765686711631298568) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 927840490224205876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 7379508369780556333096) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 693632416597884942) (lf 16711885015) (lf 16711885015)) (node (lf 17114783967) (lf 909804095509250060) (lf 17114783967) (lf 17114783967))) (node (node (lf 1035927981531652258) (lf 6862900443329807499280) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 891802894830452772) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 9002902898769591320590) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 22541666230281) (lf 3522863) (lf 7231871359099246788634) (lf 22541666230281)) (node (lf 101716168319113) (lf 6862999522521609830416) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 7822230230848925761582) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 1157560355305472038) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3309923) (lf 9002920925262728740900) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 6862972505321892069400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 9372080996614564446262) (lf 44535523139599) (lf 44535523139599)) (node (lf 131956832059566) (lf 7453115184498247565320) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 117659959279768) (lf 900809545872900120) (lf 1107996566926999602) (lf 117659959279768)) (node (lf 3825639449) (lf 6862972508620426952734) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 9372081028500401651824) (lf 14832804037) (lf 14832804037)) (node (lf 9372058511608756486326) (lf 1107960283312078856) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 122608365592731) (lf 981894680869027912) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 7896107275837910876200) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 1098956383061966862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 6272586617472006963214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3506497) (lf 1098962979258777626) (lf 110512261243017)) (node (lf 102815948431499) (lf 9372026932528314974224) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502125705) (lf 9371873826633658515502) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990819) (lf 1107978974740693025) (lf 1990819) (lf 1990819))) (node (node (lf 113811198697611) (lf 3195253) (lf 1107976775717503014) (lf 113811198697611)) (node (lf 11879686289) (lf 7527172385566955733016) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007283) (lf 6272586614173472079880) (lf 2007283) (lf 2007283))) (node (node (lf 2080612379) (lf 819744752982736926) (lf 909835984567877702) (lf 2080612379)) (node (lf 67624059232299) (lf 8043681222930297585694) (lf 67624059232299) (lf 67624059232299)) (node (lf 1540295950055702615) (lf 74775448141832) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 68727732002907) (lf 7453178237092054122508) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1400995) (lf 1135024764781297750) (lf 1400995) (lf 1400995)) (node (lf 1056817) (lf 9371900844932887904296) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 882794047985975322) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 738668412401909774) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624500363) (lf 3162443) (lf 1098962979661971482) (lf 13624500363)) (node (lf 97318390292621) (lf 6198817661073102192664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486246157188972619) (lf 9150485879449511854132) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7583899689) (lf 135250735710258) (lf 7583899689) (lf 7583899689))) (node (node (lf 97316511015049) (lf 3309947) (lf 1107976775986495526) (lf 97316511015049)) (node (lf 1482805) (lf 9297870667660967264284) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 9298239987019668127816) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 747672308289945608) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008776331) (lf 900814494413422636) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466155389082) (lf 7600833269868454576168) (lf 104466155389082) (lf 104466155389082)) (node (lf 5973401685) (lf 76969169657868) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227619420) (lf 9002758782482003574796) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 7822203208151649861676) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 1157516374705487908) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 882783596854001678) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552835723) (lf 3424599) (lf 765702104794087460) (lf 112711552835723)) (node (lf 11142112670088899674126) (lf 6715371531134182948888) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 114912724082885) (lf 9372062981116543303732) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980222125) (lf 1157560357452955718) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295670937) (lf 756694357259911184) (lf 9002920928561263624234) (lf 14295670937)) (node (lf 31339772796967) (lf 8043618171436002656284) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309248213) (lf 9372026966613175435342) (lf 16309248213) (lf 16309248213)) (node (lf 13798732086666477846614) (lf 1098953083654127624) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14832345243) (lf 837769597188259894) (lf 14832345243) (lf 14832345243)) (node (lf 12685058205) (lf 7896017203845363302440) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 738668412871671822) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 7305793435686459179020) (lf 1056895) (lf 1056895))) (node (node (lf 2751782949) (lf 7822131135164449013776) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276696404100) (lf 7600977387255553949740) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778321) (lf 1107975676944629796) (lf 778321) (lf 778321)) (node (lf 3260711) (lf 9076707889463073259534) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p39375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19040fb91c315f100de3c3878b193a1e2464f878d193219745c683d9144e1a0c9068c4d0d9a196c6468037007e2adc8d9821724ce2be69308c86956f1e1c3c58c9d0f12327c62686cd130a0424003807b15f249a2513c7870f1a32643c58c9d0cb6323432e8b8d0f12327c31586270c420f7c1ec83d30c8a191c22782fb003a00f401b803f189a289c55b86cd064206c415984e30ae204ac3e781090f3232543de818900c603623eac79f0fa949ae3c5878907ba0f6432086e90cb249960e68222a4c33a3471e834b1cb9309e1f48bef8c662114598c8d7112d2be63c38985184e2be402d80071cfa1e1c315862716612be66138e7d0f0e2614315862707be2be491f8057000e2cc600580191a9a39c4223842719192be66e78d6d0f0e18841e983df03122be431583dd1662046c0a0812d190e03bc9328a2700ae0194061823b17dd309e6b68787130a18ac31083df07ba0f4c9358dcf03122be4930800700ae368491f80eb1662289c0a08065013a321c5f7823b184d49869358d6d0f0e18841e983df03122be431583dd0002002c00c80ef24ca289c0338c91093212fc063828d24c149a671e8d6d0f0e0f741e992691bf949ae09e87870f12327c693877d24d62be4938c5b906e605d4937c7df0f3a23a43b2526b8f0e05ec64a80f524d62ada64ac7890f0e327c4c2800702b2056c6438c9524db1d0c746526b8f0e18ac1ef83dd07b2002c00b8d4d01de289c00f822b171949a613a825317dd499e3c3898524c2498c0038e1d0f0e0f741e5805b00aa38f46d0829f04fa309a932cda10f0e18ac1ef83dd1a9a03b40678a26a4c70f4c1e58358a4c3005c70e878707ba0f646fe800b1a9a08840fe8b8ca3871e343c483d3079618dc8e18356a4bf01540b7525d8ca2107292dc19502d149660278006a32711d48c952578c56189c00a8009089d285e23a8253019e285a92ac1e524a700ac3fd87a191ae1e828e7c803239e1032928c5530839493e02a8006a49b1e343c48680a4971e1c2f9862ea49317040ad8188a48f0e840af81a6a48b16b42e89242a46f13b491b5243a43205e2920c7870d393d9e7b3827d1eb148fe1e58619034d05660ac8006a42f184490b8516a477184491d8770a47b18448fb923b91da222291ac1b50b8248d291cc1b506f20e741f0515387aa0f148a9523787de111a91ac5e70c5d1c7627385e724561c743178461246715ec20052319aca359c1f0522f8c32186c1f0522d87de170c24c522b8b7616f4200522990720f028b0c63322c208d238ec4e70e3a18ba913c5a30a092cf659e80a1013e2c8259ecb3d013a30da41bc837078148960e6822aa44706ec0de82208e3b10e426747198e3218ec38e5221809e023a90fc79f112923463cc88d0a43318443ec88e511152d965c6839916c9481e2d3921882e7481c0b9521d91ca204a90cc5d12431486e0da85cb011a062290cc55f0c22144e289921791164856472887291231e744488610a4271854267486f912621ba908c3150dfa0f048fb8837906e23b647788eca41f0bbc1e0882d11ca20e26f7cdf11bde0f826acc34d21c129ce53a86cd14e5355e6ac8d5707c11f6e0bc82ef0fb620be469882ea41b0734905c37d05f548261f7844ea40f1f7c1e0879d107d48167148e2507c138267038e0907c1480e1ce8354a40306ec178821503b547fe22d918fa31e08da3dbc7b711b221823fec6330ffa07928fec7b910a947ee32786408f73231c3dc47758efe176c3ba51f98efe177c3ba51f78efe1dd28fac8e50fb147ce1e088b5116e20f28f8c5270a1147be43491ed91ca22c28f5c8c711b521ee477887aa3d3193c38d51e78c560f7c1ee808901d52e4e3c4878723ce1d043a587511a312e3e3c6878b172a2e3c32d8b92a2f31b048bc51e78f121e1c8f2d1e519761cfe39f8cc4a3cb1d2439a8cb8a3934724205516f910e21623c8c79122dd478e13e8238a3c307948efc1c923bb468c3fd4d09809a46a2407c78d0f1634223cac795101d476e33791d988be463c11c51d58f1a1e248ea51d7a306102a8eac6350d05474e3ca8802a3a3200c20791cf8f2a216a8e6c8d90f6d472e73080f11ba5472642c88871001471e0788dc4a38b005c0034c978f1a1e2c32f8661192d342632f86611a11470e11d8682a383003c0035197a32e18ca8dfc8c710c51fe63ca87f8a37b1e343c491aea37700542448400a373072c8dbd1a3100d46ce3c68789236546d60838006a367099c34151b18c661ff63fe88d9113146be2438680a35b07fc0e451ab884a102a8d4c015000d45e63c5878722f1469e00b8110a34b456441151a391ae1fba8d0c8d70f55467e00c8527022146768c4845ca2bf457c431519b8f161e2429486e6904f22b44135199809a031a624c6fd1891465e44f9195a31a117a8c9c45d232345fc1f4518f901a46364438864a31707fc6f8518990ca18cc3c9889ea30f07fc6fe5185881e460e8b88860a30311741f6917f90be45f646b8844a2f71e2c3c385510e2945e62aa8714a2ef013400351758d6218ca8b9c89922e32364429516f901608da8b6c63322c208e28b5c8c7101545a63c89167913618ca8b2c5530a15458e31991619016457e463889aa2bb07a48adc80922b323643fe51578f1a1e1c147869ca2ab0f741e59153837a06fc14f515183d6088a8a7c4110889) (ReplayFast.packedGroup 6 0xdb20e2c533199902f694c885d085a39b2046c78b0f1214340e280bd06e21b2c3c987e30c4e18ac223878d0f0e0f741ec8d4d1ce239f42138ce1011a19741158ba4811b1e1c4d3878d0f12005c3238007011a1a0c0e687988f270dc436580bd038a11bc286878d0f121e1c3158627001611145668e711cfa1e6421289a7000e1e4c6fe8647011a0734341408d8c5618841e9811103ba02343df921a8f271e1c3c68ce103f2002c2d8850d0efa0fa442687930fee07240e382df1162043c271803914712b36005878b0f1218ac31086430dce272c31f812d0086479c06d8acc93971e343c486430d051e663c687870f32196c94a47998f1a1e1c9488ce08ebf0f741ec922486e302f41b881c50f32002c3af87870f16272c286862b0c422b3624c862107be0f4c93a810a94831844442c7cf11a622323ccc7870f162b34315862707be0f742238ce50ebe03bc520802110b91d7e3c587871396071400892690bff1434085437186e21e2c3c389cb017a07142d8862b0c420f7c2ff8b1306e61d7c3688c7f01f6001c3cc8b57025a221424c807f00f24884026923e8f7f017424c47998f161e1c315862107be0f74686801d0f7e126402e879908c601646bc8d0301d6027c52047bf8f0e1e2c3c68d1d00c601fc03c8179182a29043ee82ad09c603643cdc79b0f7d34363c3878b0f1a34743be862b0c4e188430c844719ca159c27088850932018c0269243099e178468148858f161e1c313862b088e339402e87991b8237142138d2e90e71e7c442475f8f161e1c0e280bd0bfe2c4c1b98371139616c4286877d0c5618843b288e90f3a1f7c0bc817500c612643af80fb0f32001a3f1c64319991e6609e878b0f0e0f7c23280591a2e48fc0a18b568ebf1e2c3c487870c56189c3758e711cfa044400584471a9a109c67245ff8f161e1c4e5862b0c420f7c1e980f5000e01f424c805d03110dc63c58787035a06bc5898acd251e03dc69386d118fd02f60e2850d0f161e1c31583df07ba0064322849707fe0dc405e81af03622b34520803b01dd02f63c383710f1602f42b58acd0032143432283ff0c56189c096844c8a2723bc3f140bd8f161e1c1b889cb0f1a34740e2848700320f8c2d8877d0c56186428980bd0ebe184205ec1c507c600642438371092e18841ef83d30bfe02f40c48798817b1e2c3c389cb0c56186405e8d170f562d5c2f08d03249e133a3d5c161000d02f63c58787139618ac30c85d30bae340c5ab84cf017a001a3ccc78b0f0e188430c87990b46345a3ccc50d0f161e1c3be92070bae34345ab811502151d7e26b84e31a06290426780b3000d144e2d8851286e3143432281c5092e121c1f1846f0b621e2c3c4877d0d9615a428b887310ea1e5c3cc888b11ce1d943af83b506e60dc43d58ccd8d7e1b9a3d5c77d1cfa3a0c6b6866b199a116c3c7c85f0f1e1eac0394ccd893a128c30841c58a1a4a9495387890f1a1a1c93e8c950f0e18ac313861907ba0f641e9924d0c72191c22281c50d9639f473883e50cba2e94115800b1a8a09d40038053009a3a0c6d084cf094a33326a2c7890f1a1a1c1358d6d08ea3a0c363c05f000d07163158627088a09343c5878707ba0f641e983cb254633947368e711bde197c36386d1085a07146a287ef00161e3c44b80070c664aa411f8cc30e8239da954c3dd07a609d471680530cde39ba953d27d192a14343c6878b0f0e18ac3138d1d0d964a9473883e5088a3382952c64524ed4a8e3c587870c56189c1f183e5088a3392458c2ad06e21d94471879711621a9a950c12b1a9205e2462c8d911894a761ef81f7023602ec94e529f87be107408e80bd253b054c91f529b825a048294cc43310b94a5e0298006a52b19845e752938376192c0ed52918cba2e92947c78b0f1203e407b86eaa51b1e243c3878b1a421e3468f862b0c4e113c945c65b19cd1ba637481050dcd4a263c6878b0f0e34745e7866119c149e62999278a50f1f4c0935285861e1c62941caf907d147b61f68af995f207228bdc0eb22bf015c00347c38f3e1f0a678c009000d33be8b98632902747b440947db835a1f6a676c64b05f2005c0ee4cc78c66457c22d4c958f1a1e24676928505be1e243c68687049a1e1c3c58cf119e633bc315862725061b2c943924d0c6a18dc32287230cb6331c222917b1cea325470052878f124a143c6868703a64932941d2850f121e3434387870f1633c4677928303a61a02942c7890f1a1e1c3c58cf119e633bc634927d0d9a4a0c323924ca5071e243c68687049a37f492686451ce2196c32e928187d249fe57c81c6a4fb190c9264d498fb223943e64ced8c861a0245ac79b116932b6656874319d921766a484251a891bc645b885c8dd71bc431b86eaa4f70f741ec82230452003400352798c9249de00c8400a4eb0624939c05d000d49ae3de87990f9e04a2934c07d000d499e206926187d6470e8be885086db0db43b2519b91ca238a64ed163046d326664683ec992b0f9c646c84f0ff2072a626c6bf23352e368ee81e695f31fdc55bc887109900de3c3878b193a1e3464c89850f1218ac313865d0cb62e3464680370c861afc34186810dce49ac513c3ef088900de3c3878d19321e2c64e865b191a19745c68789193e2614315862707ba0f645138683241a31343668037045608a422691b30cb2)) (q (ReplayFast.packedGroup 6 0x4060808b0f1602053c570410182022cec0a18cba8fb7190c62647d98d7e45923cbc7970fb20d341a78e288fb339141a48e648f3f1e7c3f647979b6a376c1a58dbc8ecb012c3c58787198619745cb4101829205045a940fb869e08da046c78d0f0e194434d404b8f1a1e1c315862107be0f741e989c9182a012c588818901f6002c080928f24fa02340038055159a03ac1fac43b0085023660a87870f1a040493e80fb001627243c48d1f000e2b34299808d1a0d04061e98c150c420f7c3c3878d00962c4407d800b0f2e06244e487891a3e001c0ac9249197e49b468940fb8f2e305407d87651ad903ee1fa8c150f0e1e340258b1113921e243c581010fb21bac29980fa8fb31e1c3c6804b16220f4c60a862107be04040c489c907ba0be4003805b04ea272a080c78b0f12040408186ea8ecb0fd43c3878d0c560f741ef8c1501de28fc3cb862107a6012c58881890c4e35340678da100aa1d94565802119c21f6400c8499088e12fc236815701891f663c3878d07be305431083d300962c440c480551392001a3b2c7870f1a012c58889c90ec90fd63c3878d0c560f741ef8c1501de28fc3cb862107a6012c5888189139249f46a68d6d019e36841fa8055179e007c565876581ea001a1facc150f0e1e3493e87971ada0fd43b28ce08f2f1e1c3c6804b16221e2468f878b1a3a1b2c3668d0c8ecb1e1c3c6862b07ba0f7c60a80ef147e18841e9804b162206244e48d4d0042033c5658da101ea493a1fac7870f1a18ac1ee83df182a03bc51f80d107a618840258b1124fa06244e487891a3e1e2c68e86270ebe31f43668d4d1ada033c6d08055000e0064227436d8ad206b4193812b1a9205d2083c2750d0503463c687890d0d012e3c487870f1a347c1b985b9035a30544e4878b1a3a1df41ee83d301a21e5c3ec88e300960db43b2876318fa1b2c683810702ea04f41fa8c1304ea001c3c487870f1a347c310861900be08fc3ed43f58f121e1c3c68d1f0b7203443cb877d0f163474471836d18fa0dcc3b286cb1a0e041c3f28c151392093400382ef07ea2b323f2cc95009603443cb88e30fb21e243c3878d1a3e0dcc2dc81ad182a27243c58d1d0efa18ac1ef83dd07a61a1c1b6876504ea31f43658d07020e1e4c033917b147d012e3c4878d0c8e012c34047db997e168c6a2404b8f1a1e1c3c48d1f0f1634741b980d10f2e238c2dc877d0eca1b2c683804b0fb6003460a89c907de03ee5668006809703443cb88e30f121e1c3c68d1f06e616e43c58d1d0efa012c07d8d06864319341ff42ef8f121e34341404b8fb600340e080d10f2e20b43ec87890f0e1e3468f83730b7206b460a89c90f16347431583df07ba0f4c1e5879302ea04f41778c7d009628fc0758321042e49ec02b80af06aa39b45aa432181fe011a025c78d0f0e0334032804b18250bbe366832105dd012e00681cd01fe012a3edc0d10f2e1f643c487870f1a347c2dc81ad182a1e2c68e862b07be0f740778a3f0fca1b3463e879300ca304c0e69289182a1e1c3c6862b07ba0f7c0778a3f0f12347c2dc81ad01a21e5c3ec879300ce32543ed8d070c4e48223f2c78d0f0e03443cb88e30f12347c1b985b90efa1d923edc7870f1a238c3c48d1f06e616e43c58d1d0efa03ee365876481a706b40bc40d18f0e1e340d6878b1a3a1f340688acb0ae20c9c09340d1982a1e1c3c6862b07be0f740688a3f025a03ba068c7870f161e3468e92071a16158c44587e50f12347c2dc81ad182a1df407d83b1063600dc089812d16aa1774308819301a6034469540fb919e1e1c3c687db18fa1e2c68e92071a16158c912888b10721f943c48d1f06e616e40d68c1513921df41e983cb078231fc09680fb0e4e1bec01b811316aa001c2ee8397071a18446238cbf04820d5409e8dc1031a034c69552258f1a1e1c15782ab179e304c096875ea40f1e1c3c687db18fa20e43c48d1f06e606b460a878b1a3a1df431583df07ba045408b8b55006e0c6c1c983c1025a03bc51f82af05562f3c3af8c129b83222c3f287890f0e1e3468f85b9035a30543c58d1d0efa18ac1ef83dd0df600dc0898b550bba18440c6809b01a203ac51f47db8f0e1e2c3c68d1d0f9a333456587db0f0e1e2c3c68d1d05be05c460a89c90c560f7c1ee83d9025a03bc51f8067192a37043cc822b002e469c0038527159937063158627089e00641f781108fb71e1c3c5878d1a3a0c843c48d1f0d9a0dcc2dc8c1507ba0f643ed812d038234ac115820f179d333619081ad0ae2049a60ac7890f0e1e3468f878b1a3a018c6668acb035e15c41938dc10f0e1e3400889c9182a001a736c141197d37160d792a0838b1e2c3c481c48f9f234c3e74dc1962216e43c98d49024d20ee41d83c09a8b1d0c6894d2f8f1a4902693c7870d3523563e788d30f791e760d788d50f3a4a1a686cd07020a31f243bc79d10ed333603180110f1a1e1c4e487891a3e1df40038c15162206b42dc83730f261f7c3ce88e90eca31fe3c487870f1a347c3c58d1d0d961b3468380ff18f920ce4778832982b1e243c6807d00f61a1a566c78d0f0e18ac31083df07ba0f4c24c846500b201742318d1301d6062491f8cff147e2c445aa809f028635e2458c8930fa5217602c80068fc7149c1ff47bf8f1a1e1c329829b0d391e4e1b9817886e314d4283436d8d9a) (q (ReplayFast.packedGroup 6 0x36846ca41c5838a36425c1c78d0f162e245c5865b170536d63288d0a9b43360c6d28da70f1a1e2c1ec83d307960d5c6c6831106060d2c6418c85006e197432d86f7162935168d881e698870f2c1ec83d306ae0c446124bb5976a2edc32d8b9a97a71e2c3c3879917a530960ca82330c7a001c0b380f50235308e3c58787184a310c37c86f71845310e3c3878b184a00dc37d8c429a5706540654d1fa3a207a25e1c65b1785347674581c51ce9346e8d881e89a2722843194d0d913218ca66fc535081d2f3668d8bcd0cc2337a685c2330c7a18ac31384452382113265fc6b70d76398263fc74d0e86023244dc7470e7a0232432c3031cc9218e237845c901719bc8ff42338466026c68586350f1a1e246738cbf18fd08ce31a878d0f121a0c6868059009a18ac310878d0c6a1e2468583d30d0212641268055046621946e588630c320f2c1ad85a31d122e4c1a782371016231c44d864f1d0a45d40e28e829a1b08cc43286350f1a1e2465f8d9890cb126c685845119ce015431a878d0f121a0c68588630cde18d43c68789049a1a04237845b10ca221c4068797046d08ce31a878d0f123434689868300b201541268d0b10c61e343c386210c320f4c1e586530c9e1a8470d8e8504ee0d6c2d18e89172608cc72c4d139a1631fa687c42507d134368ea824d1a16218c33784510c6a1e343c487870c5618843278ce70d42013402a8277046a1a04406880b08de126444388c710ca226c22e8d0d0b1e3a3c8ba81c51d1934366e99175038a373a685c0570c56017c31a878d0f121e1c30c8651099e1a8411e868299c3027c0508b2290c71e3431a87890d0233842438e3908de193c6738e4100aa36d4722858f0cd6117443188c7113645d40e28e3c9a0f18cc8b9840a9a0b125c3404ce78c5618646734ce18c5618646708053009a339e63f8651099d338631a878d0f1218ac3108ce109321a02670c05918fe18d43c68789197f118c3404c95967a28ca63fc78d0f0e0f741e586a10d363126329829e98830afc0754c25984a3124620423386060d2c0f4915b046504de09b810e889713dc16380ec88931124312844a98fb13b42de862e989b13d40754c47854e1a9a372c6e50b8a1daa60bc3730ec5305632283fc982719142004bd58aea17b4273862e88fb0f9426d847c90e7159c1f284348fdb063c2c888730fd92f3e33f92a4910b159409341798362019c2db81788fa706b41b7806502f10ac635f85290a1104ae193857101a318444428126811b04ac068808d00ae1e243c389cd147d034631586270562113c3e9408d811a0044095804d179d0236046800b0c4218ac15880d1093204ac02c8bcf8f121e1c4e6800681a31e243c683dd07a60342046c7890f1a0f741e9808d01a3034413a860b8c8e1a02046c62b056204ac31084990c1612fc046460b8f0e1e2431582b10c152c568e781e685630ac43c48787139a2c3e00c800685632c3c095809b0f121e1c3c58d2100960f7c31586270c420f4c026805503122c540d6865b0cba339c5ea844d007a0074158803f14862b3c27183270ae249ac06b4b978c8a0ffa587c7890f0e1e2c690804b161e4a2a5aac28d04952c3e09587890f0e27341e983cb08762c3c00d800700aa015c1aa879719892c3e3c487870f16348402583dd07b208ac5874b11a4fe0faa580c27509321a1a3bec01124b11d7e008860580a2001a192c011021d04ae3e987890f0e1e2c690804b0cba2f54025860507ba0f6411587870f1200f452182b1064a00743c58d21007e2b3c2b883270efa06c409547198aa6106a302c7d30c0a1e243c383dd16021e2c690804b07b208a458746058ebe1e243c389cd002e001c588804b0c560f741ef8b0101da290c27181b10c0a1f6c3c58d210efa18641e58b550822343c2b18b97034e054c0af811302c22c5466287191a320d9c56680cf24892e5e3c487870c560f741ef8b0101da290c3ed878b1a42012c5ac8123061e2b3404e8c4b03d62c3a5aac6050cb21d7c3c387890c560f741ef8b0101da290c3ed878b1a42341420e81150ab62d6404f8acd9b421c8c6d2475f8f121e1c4e68017000e2c4431583dd07be2c040768a430c0a2b3c010801f19ce2f545aa8659251a2e5c2088acd03d64a743af4b97a53e1d7e085810907de1d7c0684b558f0e1e2431583dd07be2c040768a431622007c5ea83d904512c4658086050fb635343c487870f16348402583dd07b219743918bd51a9e08a42ad928496031e243c3878b1a42012c3e98b01007a2c3e32e8bd496031f4c19282b1003a1e243c3878b1a42012c3be8a43036219745ea803f159e0c9c2b8812a95c3191c8d946058c561814313844d0fa71e1c3c4878b1a424a2c025460b8c4e111c05e8ce68c0b1e1c3c4804b0f16348432d8ce70cba2f5401e8a43007e0ac400e804b09c61e243c3878b1a422b3c2b88327035e1df4095c12b0fa6224c45c86a6864b00743c487870f16348402583df0c560f74305860509c613745218cf301d600f401d8089010e018c5ea8acf182e2c54192836f1b890ac602587890f0e0ac41598bd5007a290a566c7870f1a1a82565c8b90f83224c3e04129835e04a251fc00b000d1e4e0d683730b7249bc3c949c9835a49c2471c5530239071632481c4919f06ec8e2483991d21f7e44987de905b06fc3f2c6430c81) (ReplayFast.packedGroup 6 0x2e4c8ba43df8c6e19142848e150a1a074621283e6806f18ac3c381c50f1a1a6c30c869d052a133c025915707960f6418882770f16074473f8e811ca20c0c01b81e9100620d445085a1056239f439191750e92324a0e8c62b0f0e07143c6869b0c321a7414a84cf00960f7c31b81d10a6a32221efc2ef0c561e1c0e2878d0d36186434e8295099e017c02585a1047605b40df81d10a6a1414081800683a307143c3878d0d36126c20787990f75012e0e29179038a455c0df83d907960c440258e1f03a236bc708878b0f121e1c1e983cb06b238841a686bf1c3a1c8c6618c8519821bf439b8cb50a0232da0e8c1c50c8236bc7088e170f161e1c315862707a60f2c1ac8e210c8a0d342228e15084a320465486f91949012e56691cb03a207148ab87870f1a1a74315869b0c320a54267805f037e498c12483cb07b20c441ef923f0c4e18841ee83d30f3214d43f7818904ca1224111804a8fdf498c3c587890fde00dc37b8c85165e326c57b87390282376a3f7d2630f161e1c18186fd0df636f45898cc302822d5a244c637091246ec27f846a83a307448e547bb838a1e1c3c6869d04ee2164443880103ca07fc5708e0083a307140df862b0f0e1e3434d86190d3a0a54267864122ae017c931824907960f6418886270f3214d43dd864d03a2012a3ddc62b0c4e0f741ec82230c8a012e222804a8f3307143c3878d0d3a09dc34d849b1a3e103c1818859110e20040f281ff15c237aa3b2c8870f75012e3cc804a838b194c0e246979c6a109471641c5973e0712119c00b04410716329869704660f741e581c501360a7c3c687870c9e1a846738e411c3e398461d827d1d1e0d2c5c442338ca21bcc1e583d906220f7434b81c501360a7c1198ce718761d943cb8c8b0b4211ac0b7816d1a1604545e1804b144e2e0c5d080490fde1be470b8d35085a203a3b2c697038a026c3798c3b07960f6418883dd053e1e2c3b28d0b144e2e0c5c787ef0df22f3432f8ca4901f1e2c3c48ce30e6e33623f7ce4504fa388234bc653038a08cc1e983cb0fde1a5c328880f1c2e38446da8b71094a386c5e58e2106b236bc4668bcc901f07143f786510c9e1a5c119880f1cfe3a3c7308d0b16e24754252823b1d0a2f345e58dd3119b0d345c7865f1199203e0e2809b07961fbc32783d90622194434b82330c7a1e2c3c483df07a636d40258b7117061be41818e651ca2129472c846917960d6491f8249179a479c51b865f101e2e525a0c7230e05220643888b7110128de5a0809f146d2dc63c68bb516e2198432e8cc896e31e343c58cfd0cbe332a3ccccd50f311fbe3288cbd0fde2dc43278e1e96e31fbc119863d0496498c0e2809b0f1a1e1c315861907b20f2c32786a11cfe3a3c188849b099e32fc5e885a10a6a103c685885300962e0c46c81e111322f1c5b84c23840e079a3f7c7ef1a22308c37983d907960c42611c553184534463f78cbc9797168423647ef8ca208cc31e824b038a026c3c687870c5618641e983cb0d42126c2678bcb1c2e0d643f78cdf19151fbe11986f30c7a0f2c70883d90622091c126885111ae1fbc6858b83059634425e8c3d30796322c1ac4bcb8de60f2c1ec831124c61684685804b17431e343c587891706078418186f917a22f2c5d087371cc9232645688c89a232b840e58dde91bb22b446e4cd7800e03f408e4cd58dfa2e0a669c207162932f66858a278f16289a5dac78d0f162ed261dc3d307960d5a466c78b119a2e3a5e4c1f90ff92dc63c58b7096e7458c8f14a27944e30ec5b9865b16cd2dc65b88ba19792196c5d04b9f846618f493d47998f161e645cf4bc387be18ac1ee808701d5203e39c8bd08f331e2c3cc880f1785071632981c4973f1e6466a865d173d328e0e58b318c662cc43f741c58ca2071264bc00b089d320e8e481e8988b45644234c3d97de0fb25e9c58f232d2f1e3a48632970319ac2c7845e91b745a446d41c58c9e07125b8c78d0f16335c6888661178d2b368e38e50944f1e343c58b70919b197465241c5879607145c082330c7a0f4c14a824b06b20f2c1ec8311046618f41ef862b07ba065408d80071906030a0e2c64f1b4e363435d8d8307b20f2c1888da506062f4c3c687870c5618640e284cf1b321a8433582771a3507166ca82330c7618ac3138c8b0b4214d42358509038a079c0fc8a27170507164018835119a200444388591b4a10343818425038a2b325e9cd8d01e235e23ccc78d0f312f36025878d0f162f3439c8b8f197a19846514bcd8f1a1e2c3c48bcc978345bc20747999782203c669404b8f161e1c025879917a6197c6724c3b8cba197c61e4b71988a2dc43308c3a991718ec644c5a10a15310e0ca8122909b221c212884d07d12e2631a878d0f121e1c6198c310e6e30ac23086809703194c3278b891b12310c5c04c258e821d2c0464b8187a60f2c1ad864f1c820f741ec86531c124814188879706062e025c4cc251711227644e86329907004401880ee97071e343c58b83192e322432e8c8a984b194c32783d907a60f2c1ab8311184a194c1e5864f07b20c441e983570f2e2e046a08daf01e238425c0c653046618f43c6878b1906321432e927b1701353e01e80c49a8319443278653046618f4003927b1a162e3c0ff82071a9e0c0c6f5800d1a81353e700800d1a9d2e2632986510c9e)))) (q (q (ReplayFast.packedGroup 6 0x376e6ed81e49b9f19148de470f884a1c3a6b6d1c308151c3e387840a9a5f07146974d4d838207e48c3820f1c3a353464081c503e609dc6b684bd1d0535b624d81bd0f1a1e242378687049a4a7c6b68b89001238f43378235101a463422f8e8d0b1e49646e7529f88de11d4738864524994a761978730876f06c444588890f361f3c06b83b702514a6600080eb01d20b0c023529583120dfc08752918b8e0de40c4528f8b76168a946c85d034d4a2e00d83fca5130eac0d352878af615cc20a52858e46199293fc24d248149f61d2927b865a0c4293ac0cb018a49c615c80eea4df00340ee526d883e106a935c7b310cd2f2613e8bc8a4d3028406b52638606079a924c535248f143428345038a1a140a6cac24d1b294916078901ea4870df415a83e0a483005c0ec523f8ca2106291bc7230cd133b60dd8ceca45b1c8c36a4bc997920764912c24d22c1487e8b38633237e45bc45e521b9fbe109c7565219825a043a908c2fd03cd48361268236a40f129422d5205849a0762900c12d008547fe41b8772a3cf0cc411451d585e2076a8e5c41f0a6a106a70fce1f10cd472631a8418813303c484140958132000404a51c7896a386a8e2c32f0e5d47062a98506a377107c0fc9280917b129445e47918f221fca45ec8bd081546ce8b38633237e2adc22e91918b1246428d4c5350819464628491858a1a0fb23f6c5d70fd9460e2918508a2f713cc2bd8444a2f315d42835175802a0ff28b9d1a31c2145a62938506a2bf14942835157a2fa0fa273fc41f083139b631984a5178139868b7840c9ca310c490c418382d206d40c1862e9c6b0fa40388e298f66213a70fc7950469386e21b84189c2f00641fd4e1183fa071a700c7230cc537ae3f583c09bbf162422f4ddba2b608d2182c27d03d10c0618283011081374e00c83fc9b9721c44454dc599de10326e0c2e7039536f60968db58016011a6d7c311065a04726d3c41f0a1a0ffa6d2d16704fa45ac11a4da1884a103246cc8d90ee53666216840c9b2b07e40ec4d9188663b126c6c21703a9362639186d69b0712948c2845a9af3107c2064d4180aa34d60ca80c29a5719344604d2789e203b2688c585021d342e17a81dc99fb194c144821303e5125624a840099cf033c0384cd985be1bb266ac4270819332e6f688409993083c0e34cbf83f207ca65ec29b03e532d613b8b82993707dc0fa827703f208d4649d1b7038d322e13b86a50d3d32168c8845a988f1e540e38c17846a2f2e0fc827703e523be02791a891cb1c8c68688c50e05236644888f491af193420048d38d4a1a6a463c64d00361002460c01b03b922f622d841f08de0ff245bc04f02f605b2456c4a5081d22ae0bd80110221229635388b51115228e1ca92108fdb06ac3f64893835a490a0b9c1ad02e504ae0d7812a86db16cc1b64697806e1a5a443c05d179522163c28c46826f002c09b487389b621ca421c1af110911f62d7847c906b1e0460b4177835a05da0bac1ad02e91dc63bf87708ee71dfc3b9476f8efe1dba393c7830e4d03660d880d881ab06c406a4127835e049a3b0c7810ec11d8e3c087628d4f1e1435347c990861f2240fc843103d206642188188fc3210c3f047eb91261faa415c83510551ece41a87b28f5320d43d447b1910e1ec23d3c8870f4d21c645b887090db22dc436481d916e207240ac8b710291f1e46987c690ff234c43f487591a621d2079c8e501e521a647288688ce323bc338488391de220a44fc8ad11811ebe46387ae912b236445247a391b21e8a447c8d71179223646b88a28ce322ac3384633913e18ca308c8950c21222e447861091132234308483f9116184241ec8890c210f0641f83c08f8b20f41e040f38f8a03ca3e3c7c701e51f263e480f299031e340e28d26831b06ac0c6418f8356063a0c8c1ab0321035e0d880d6832706ac0c946e58f121b92620c1b9188131360dc8c4c8643006c1904c3b8af648da5e8c1b524912f360d99246978f13b49164bc3866248325dac017240103be0dc80ee81d306e407440e78372039a076c1b901d903ae0dc80ea831306d40c44245837e0912121c1bf04852e86337845c83df06f40f741f3837a07ca399c78b0e6507d60de81f483ef06f40fb41f1837a07c2398c78b0e611cbe3c5872e8e5b1e2c396472b8f161caa0ecc1bb03b1076e0dd81da83ab06ec0ea41d78376075a0eec1bb03b9069e0d981a6849306fc124424b837e092a123c1bf048d1dee3c3877a8ed71e243b5485980a22162225c1b908952e7e1c1921a972b017c2364b8f806e38d25c4c65322ad2016469880497071a9424d869e90830f04308921f10812dc61e0884310812d5e0ca80c496ab1944265841c965f07fc0f34b1380aa34aa57bc50d07d52b360df915e946f1afc320481b91de206a513d1710fe1233659881c6912f225c31948a1837e015c5aa48998b12465a42cc1bf04d60922429d1c30819211601980c29007460c22f47ef837e0a340fb47bb884a1e66930840a8e1f470c1f4448982361c3c08e43df832a497a177c00924b100de01b804b838a45e201bc1c50f0e1e3434e829522ae00dc70b8e1f009618ac34d8619099e017c24d85a108d611bc1ef82ef1c410f7e207840b0a6a10942858e150c6e46f2177c1bf038a214442988d711b2211444c83df0c820bbc35f823b1c3a) (q (ReplayFast.packedGroup 6 0x1c39d81c50f1a1e1c31086190c16013c2d1869b08220fcc31b850a87e71e343c4868300fe1a021f8c1c50f1a1e1c8aa84cb0d35090639d9257255d05960468d2f0c56189c0b281bf048221641f8823d000e325c32283f324990fc639d878d0f1218ac31086870d060fc424c4241837e1cec697878d0f1218ac3138621048208ec343868307e2113c67884988f2f345439c8cb68a071acc44d4165811a39040b28e3d0d6e190c926846f0f0e07143c6869b09361cec71c866b198d059635b873b1c7219ac69781c50f1a1e1c31586190e46059434d849b0f2e0a6c26784110e7638e4335878d0f12459c44e8cc7237e227c237845f0d02162439b86370a061b4a3cbc49b07ba0f2c14f84cb0c664b245c741658e4634bc0e2878d0f0e0f741e5889d0c663434464916f112a1c0433482fd03f21a6c24d8165053e132c2058b8e82cb07140fa408d90c61e5c359873b1a5e1e343c587890f0e02340b28e6f1d0a38e43918ce319ca1ce439a8ca50c6608ec55b92c30d0d059604688630f2e1acc33581651c5a39d457087231a1a22543348b89231638520b2c08d10c61e5c39d878b0f0e188430c81651c82182c39189a319ca203c3be85a282cb19ac3cb86b30d8634bc3c6878b0f121e1c1ec83d315c205943918ce319ca18cc39c8ab7194a08ec34382fb08de317c36883e682cb1e343c48633156e0fa423784750d0e09ac6b9408d8f2e1acc04681c5045a19b420c849b241a0592305c73b0f1a1e2431586210932182c580416590c61e5c39d878b0f121e1c31086191d0a1c8c4d18ce319ca1ce44078ca50b4605943be88cf1601218e04681c50f1a1e24322886308361a0c4e58497020e19140e283dd07a609d432084fd0641272e322878d0f120f741e986872516305400a827490c71914697878d0f12218c341823b1395218e3228d2f038a1e343c481bf0c821a0c11d8ca10a02106a3cbc08d0e761f6c7418e8b0cd61adc3cb8ca71c7a344c8b388970ff246fc8be8c2518fe39c43228863249931fe3c6878907d211bc6a692c50d0d3096697878d0f1216244e5823b0d0e1a0c23786370c8a14246128e70939731fc3c48787139532863c487871942337439c8cda994f37f45708e3c939732a439b8ca691371adc68e47978cda18cc689918d0f2a226a046c0370f2e023435b89cb0fb638f24e5c66d0e7634bc13b86331a2646343ca889b1d0634144e54c258a1a0f9a44dc66d1a5e09dc3c68789046a08e41268c7f10c61a1a046c0370e7634bc13b8e851c8219ac5c9920d113602348ec4b93838a1e343c38b928f2f00dc39d81c50f1a1e1c35987971d0a3904335920d1727126c34d4797806e1e2c3c4878707a60f2c3918ce319ca1ce41ab8ca48e7739746e787970e762e4c640473b8d2e19b439d4b939cba00dc1e983cb06ae1e5c313862b1b9e11143c48787172630946548735194d2e4e24d8e5d1ace3994740840b10a2468c8be92c317261e343c486870d0209343238dc11c051e5e72e80371ad6373c39d8b931ace189c31584451cca1ad444b917d0f2e1c8c74786c11ad62e4c72e8dcf1ace00dc313862b088a1cec73286b5112e45f43cb87231d1e18cc8b78e81038a1e2c3c391a90e291e5e1e983cb06ae1e2c65287971bdf01742d092c308d535ae5c986b31b9e397469782770f1a1e246b586470d021a0c237824d230d35ae5c986b31ace373c72e8d2f04ee1e343c491610d0e11bc24792a3112e45f41f48d6b1bde094c8c352a38d2e309a8b0cb930d66373c72e80370d8634bc1ee83d304ea4a7c24d9161171e1a5c9515161849a09dc8b04e77884a341a6f8c1f90089359e6e78e5d006e2e4c69782770f1a1e247168d670d0e09346f88e770d6645826f8c037258e38b26b3d2cb1b9e37c472e80371c5a2e4c697827708de123c6b382531cee00dc71686b30cda461a965cdcf1cba00dc7168d2f04ee07143c687890c8e4aec34086830d5e11bc1269187258f19b473b46ff8e461bfa73ec2e71945323664683e89cbb07143c68787097a1a6a5c9cc81097a320424d8dcf258e2e4c73880371cfa38f4212866d1cba341a964d16f08154b1612681c69cbb1aec72e4b9399022e4c25e8036972712f43c4878d0c861a0423083d307964b141ab8b93139611bc357824d1b9e34bc13b9186a58f3a3435f92c58f121e343218681091e272c0e283dd07a64aec32081bf04e94b0e23783e896831ac45a052c18a1a470295fc00b15994af61358051048d4aee0dd86470c81324e6498236a55f18ac31392af16014ae628692b797de0faa8cad1951019472e8e58668a41b18cc8c68d130f2a1e343c48cc708be11bc63f920d0d0d4ad638088c911394ace29a870290cb38844328e8ea563156c20e52af801a113a956c66f198d4aae5c681c6a553343444a8668a54f046406451d7a3ae116a951ce451c7a1acc68352a18f52216a918c1bd1a1134161268234820f19143c687891a0a041a479c8b511e5041e3c6878907ba0f4c0dd81068f7b085c0f9474581ae0c9c2b887bd0f9e04a239dce81084a39da046c73b0e8a02326fcc5351cc12c063c687890c5618841ee83d3160137be1ee83d907a60f2c6f784251bf135ae1ee83d907a60f2c6b5842524614a7e029848f08d146f643888f2a30f00dc8b3863322d62adc11a8e2d0d2e0fa270ec2531199) (ReplayFast.packedGroup 6 0xfac0e4850d26470b7c0864ad7800206e40d98ad6958b06dc0d98a69000206d40b48ac502863552990c1b3036e2b8e17e811a95af09dc04e80c31aa108ce1eb83db002e08ca4f7c01d07ae06e40da83db036e27bc527801f15c62b5c57781eb002e0882577c1b70366046a56bc1b503662b5c0dc89ef0002030c577809d1aa1351e21984251a8d4c7e19681f4a63b0cc419481f4a63718dc1be83810d1132f6219872307d632f43345319802609cc0ee53178082011c27a8c409c6b11d471a53158652191c0ed5313808e01042ba84f507c1235609488d501ad4c46238847311114c3e19582b703d608a2986c57b0ae6106a985c6590b46179c984c54d08394c1e138826d06bd1b961c086e4997b2adc4534bcf8ca632f2375cbcf0dd54c162628468a60715dc39553018f4200aa97fc30d03ed0f76329800d042e0f2c3de8cfd03b60a641ee8036a5fb13d407652b18c9a076a281c7b90a050f7600683dd06660cb495881da87bb010462683dca5f7113c20d52f9875e17dc0d352f789d603ba97acd8d06524b0a305c1f30c6a0762132c2650c154bce34a8267048d341613386470d09182e12382491a0a182a978c5e90ef54bbe1d2839d0c414bb62f992eb87521dea974c5e507c215d42b9832091af006c32688d708d64a2c2bd85e70b76139c1f051d98bca4762973c47507d14b9613386470d114b862f892888c17004c132860b25ae4b840ee52e384ee091a970c375056e0d7a96fc7a3108e0faa96ec1dd066207623dad1a10f694b6e006821f03b54b6621983e8a5af0994009860b0662077296ac0cf00554b4e006821725954b46329829b03ed4b3e957802aa59b170c1f052cb83b20df40ed52c78ab60482962c05f08d14b0e1e58217256318d40fa4d8d801a3632957c7a9109d4a8e21383e8a4af0cdc08d524d8cb207da72cce590cd1490e2f385ed0a1548ee02b828d0ca647168e288a0a473092c1bb8246a46b0a0c16281f2a44b0a3c123520d8ca61a8a8eec59507c147662ba8c7ca33719640f9919b049547160f9919b848e0e741959160a30f0a3c329918b230e0e845e6824703ee07cc1849160a30f0a3c329918b1c8a092c1d39186a31717d42fb86a2a30f016c0d35175893603340635173903620428b0c2bd06ee0d7a8aac1b9036e003410b80409d1f06e40d98e8d851a030a745c65525613a2623783ec9d0b107c0244e8386ae059a740d1730ff539d600c810a9ce3006c1c086770dca235a737c6830d0a0e04732c5c90ed539762128667081639668b788a69c8b0a3c32981f69c8317b41f04e3d80e200ac3d187ac9c7345648b8840d0df6079a3dfc0ef01d20ae43df4e2d8d3602e434e4e218e12471270fc5770e6138562aa86c10a0d380e19c873282ef16e48cd91f5243a1d8c0bb834f04b10ab615686a68e2317bc1d487110ef51d7e0df875e9bfb121c2344aeb95d6019c0358a1495d72bac03489ee9b9f0b1c0774d73840e19a40b281e69ad715d42c181209acf061400881089a9335240934d4d8be22f32697c5850e65347614792bc9a2b125c8ba4d0580a2091c1cf824899cb16f42e1850899bb025c04882bf01d9336e029848d08d100de01b9242830700dc0c14c7d806e31f25eac03717a91c7601b871c995300dc91a462f806e48e21f0c0370c5d0d7e01b83e086bb0d741e1835e994f00dc12381f303ee098419583e0994b19b48b64ca188de30ce24d84688dab02f436a49cb93962d42618cc3118661cdc61548cd83f223323c8c7910395325e55b88c291b7236c3aa4af995f20faa647c49b0815320632e81c8963b178c1cd923a96370e6c3b94b05960a2d140a08caa82932b4458e814916351f763cd87dc98ff07e43344c258e6e323a5c9c20703c92e3e00d81d88c0b06fc3024b8b8936465a5c4c34f04712d5e1a5916c961b01545ab4b018d6e18ca570c55b0621272e65c81411619226e07e812090cb19ac2c786b32339218e0ff87fc81270144049480f966207223edc475198d1efe02b82468f1b223444b478b956e0faa3c4c04f02f6025a3c3c0110e7718e4003469780ba1684235462b8e6e2cea313c05f0491188602f824a8c3314a4283460b84ca004c0ec43dd801a085c02343cb801a0f2a1ecc1bf0c810f4e3eb8513031d02f64478896809714cc1ff4037817a012c01b40bd8e7602f474483d30e7602f435987db1d050f4e39d80bd1c7219b48b3916b0e7602f471c866d1a5e09dc72c81c5869608e205ec0bd009707140258107883e1c6205fc1ff03c902f60258037017e191c32280bd0c160024640804b083e1cec697862b0c320f741ec84cf0172041c1118044817f02fc0838c808797085c0ec41078e7618ac30c87bf099d02fe01b804b1a5e09dc3c6878907ba0f4c1e5829f19024934341849b017e11bc12682410d2e041c24b82750036001a281c85508150fce3588632811b09ac24c404b80960232120c66f04810fc60ff81c723ba07920b2d1d31151023604681650fb63a320b2c08d1d1e059469782770f1a1e2435883f11c8a19bc8b3916b046a0934343846f1726331a1f8c08d15c2380c74787230f160f741ec83cb171238844328223062207fc5c54165811a1cec744408d82ca0234336864507c6140c69782770f1a1e2491286828483387c22d408d82ca0234313862b088a08b4697824107e2))) (q (ReplayFast.packedGroup 6 0x20de0dc81b5147633ec6578b070e7201940338cf9181219fc6744797837206dc68687fd22e207e40fe840b1d0a34b23aec6c10aaa142a385c1b3036a05ac6eb80c91b6606fc327932b1b9a1acc12282671b5618846e4866b049a39f46dc40c9856206cc0da816b0192375c314861b07ae0f4431183c90ed637343858dd10ef61cbc39187971a2d1c2e37981b3036a05ac6e683d10c461dac0648dd718ae349431483d70e16237c9af82a50e6633cc0d981a9036e2cdc55d8cb9197632dc1cd85e30eba47dc193883691bf06cc0da816b1b9a1acc33681b90eda36e41a58b370eae28ac04e88df26b235d48c68caf098a117c6e4470b836606d40b58cf3185503261e8862305621dac06443458c9e4caa064c1b3036a05ac6eb861b079206dc064935f0ef6193c6dc834b068a1c2c95d43459b7237341eb81b907a236ac17d82e7143d032662b81b3036a05ac6eb861b07920d143bd8abd159e35d436080c8959f349431483d70e6633cc0d981a9036a06dc58f8a9f15da175c04f85ad18521a4457a4abd8c9e06cc0da816b1b9a0f5c1e88abd257636ac0648d75013a36e417d834b05ce2c92064c1b3036a05ac3278dcd0d6619b40dc80c90d22225c8d18db90696312255ec1b3036e1c2a1a2cb39036606d40b58dcd1a4a18a41eb8c4b0e660a940d981a9036e2af41a2833f0e862b3c5ac8d210bae02746438190957b0a940d981a9036e2cec55e8cc51986175c04e839703221d74643c3271bd52ce60d981b502d6373431483d70eda1d342ea873718622ce41cc809d03221fac47a91f70de61cbc6434cc18d8215442854c4b98621d0c6254ca5898a11b2643c7231981315e15881b3036a05ac6eb81b3036a05ac6dc834b1b9a1acc13b8ca498ab033c696470b8e161c3408f4c499b9a36e431483d707a24aec6d582fb0e660b9c62b8c8118a930be37c8d1e985b0f6c1e48c4896530acc3534af5985a30bc2b888a58566138c45241739ba20f5c0d981b5079236b418883031652321c16e817315e94d86029848f08d505ce2eb85ad07360dac0b9535fa6c206cc0da816b26be375a9b0c1b3036a05ac6eb81b907a2188c51682b10ed5290e2928a2f8d7e1422516ca2d0e861cdc5174a2d945a1d34521535f837228ac679c34b1b7133ae0d981b9018532b635c91668bff2adc2ff83ec8b2716ac3a18592995732ac675874d19e532ae65687370e7232aa9aeca2515694d6e2528b5384fa0902315c62b0e861ce45a9462b8c562cda9acc277037206cc24d80c9014235d258dc5e316354d5e2b58126a69722c42b7934a8dc718a40d98323063e2c6459386e31c054d3631483d7036623dc47587710de61cbc36186dd26994d5631483d70e0a1cc29a9c1b3036a0e241c78b2d269e04029a8c62907ae1cc29a7c62907ae1c1c398534d8ec22d429a5c02102512b6e0a58adaa693222443f853e969f1f540934b0b961605045a75347828216e45a85345836606d40db8a6f0282295a9a1c1b3036a1d3439c89caa6834c341f0533f84a6071a97dd32f25f537162128dc49a67083c0ff8d32a67b055c99dc5c103114ce615f80eea66f121c2355335852a092a999d25d23b248fa998c30f25a14cbe20d84e708391e463188790a65b310427584f70d414cae35e87e4a4c30e1415a827488134984204532988d61394236532789021a5a992c8950fe14c8613986472632125c3428e710d114ba632692cf8a4e49da943c43b0835496e2868110a36b000492d518f8bee1dea6b7c5bd064213b49744291801a2b32142c291050a0d7a24ac015092935a630a8617089e105a6b2c43907fd356e1f484550815355e360859b0aa20f8494385069aa314742a385049a9300248bb4d299bfa179c2354b2b837206d4009809095c30f5c0d983c9036e046c570811c9643194c147869e962f06e40db800900852b8e31481b90c5a06dc0208049001e111225fc1b9036612fc0624ad78b4235d2562c41f00852ad60fe9280944b370c2138d2c93df109c06948e3836606dc47148238c9e0f4e3608640846738c42138d3883c72e84337918e82e70f4c0ba40d3802206e40d980d313f2078c9908b2b02e62ad458b81eb164200040618d51014200646b2823322e206cc0db882281a72b5c0d981b7001634a44f78ae301a62b14411c11d0a6a10242a98d6881a7002c69489ef2642078c00b8173000600040dc8d5b144246d451a85b30ad635840dc8a2507920f6c1eb83d11aae35bc41188210f46468c01581cb06460dbc6a480d29ab7002c69480191aca005c0da81b705be04342868d5b259e0faa6adc3c907b60f5c1e88d5a9adf0b7435c830f1add2b5e1eb81b907a20f6c1e481b715ae07e40248d29002e356e1078d5695af45c400c8d6504670f5c1e883db0792005c1198d56956b06e40db81f9003e01246944173836e078c9908ab5061e05ca562c001037206cc24d809f018a35420b9c1b7036a293c0d98a6915c606e44ed81e326422ad456b8aa103d62a041578d61158a348c1e48d6f0d72047429a92f1158e154c1cd8d69081a215c41382dd01e20dac18e817295c700040d981b5067a05040b38d54846706d40db87f1108e4c920f1c0191aca0f5c0dc81b307a20f6c1e481b71ab608cc0248d29002e355c0fe8a07162e2b5c9938ae303c54c9e0da81b710021fec55b91a3264b) (q (ReplayFast.packedGroup 6 0x216495e936104d62b540a3839f02ba0d6256dc2770d45123624683e095ab0f3c1bb8379028f014c31c8469028e0252567c4bd253d2b2e15d829e882b014c31a84bd0aa210542348cdb08da13b4565425f84be0a1c1234acb8c9e355a564c66f179105e6150817891471dfc45144a7894e0912452c1b111490aae0d58b1c8307013c0c140d9855603621eed15507b92af68cd924c91af235c2344abb8d6248b255cc6b11b1104ae3c1812a94831afc8af45658566159251ec32b262927262438d288f7f4ce43df43478f022722113c6df068d012e32480190095089611383d504491e260088788945b48ec9684a2b80ae3a3a514c1b3230d287e02b8e8c93970a3c90648ed8cde116a41ac5b9106905de3238176897f016425f48eb8cb21072474c64726310ebe1d7918e919b196420d486f8b02380a431c33b1a5d20de2bb8e208fff13dc6e747df8c8a34523e9c3a325e11e6e326928a8ee310943b1ce390cd11d2e2c485350a151cfe21983ea8dc710940f3880122b245bc55b8d0d081611541f3462b89d603aa301c05f08d517ee0de86590c81159627180d515962ca2253c24700ae04b494d8d4d02350ec632b830f03ed0d1e1c083350ed6187439943438b7e1daa13fc2b5053d09661bd876a82f309fc8b9825882ef004c13981d882930adc1d281eb053d051e27580ed19e203aa06cc06904b1032606480d902a203640648147029105ce0948517242a1f320a4c0c901b206cc0da814d15a90406520812881b306d406c8aff019206cc56d40d9819206cc3ff9345028205e42b2817707620d1c9a981730ae2036439f9347106a239c3e7812901921ffc0a081b3037228049a281790aca05dc1c58b23071217ec59640d981921ffc9a2814102f215940bb935302e615c40d981b5071e04041c58b2307122cb41a181b914020d9c0d486930e96138c06c81490cfe2d1403385b70c0622e43e0886f1122035423d84a70d322d1a301c1b9036628042fec4e316510366271806504b2205c3e080d90bf7007400f930f163115960dc81b301921ffc0a08a01036a1e143c0874b16a219dc33c8b45012a019c6914179837206cc06487ff0282280415282b316461d2c34981b9036603243ff814114020acc3a581b50556052433d8b450cf24d1c39f83670c5620d447487df02f105de0d980c90ffe05041b39345035206d41e8862302ee17f430185650ad615c45a58b4902e64d54371810116e24d349a186dd0ed505de0d980c90ffe05049a281b502ee0c64193831f165a05cc593934f020217ec39f9347268620d447088ed0ec6176c5a5870926a11d8e3b886f326a117ee1e886230dbe1daa0bbc1b9036603243ff814114020d9c9a28629035206d431687c516e248a41e088b511d647d4458934b167e05dc3cd85fb108216dc2d98b0502522d2400e92088bf703243ff8141036606e450083670bf61a9c3a587d30e7e1d8c31586910d2633845a347d3837206cc06487ff028228040da86790fa605223cdc1a90ffe0d9c91481770f8a22d43cd81b9036603240a08a01036a0354032806702922c1433d8b290e9505de0dc81b301921ffc0a08a0106ce06d426f84e3160a1d2c33b867b0e7e052403281768fff03240d9813f166d1e5e41f886908f51d2e0d981b5161205045a64173819205cc65b473f819206cc0da89ca87a7099c1224173836606d4585416b836606dc08e40c9836606d40b580c902e636b2064c1b3036a05ac6eb83d31ba21adc0648db30e7e09dc31082451b920934133866b1b56194c46681f28e7f06cc0da816b019236cc450861b07920f4c3bd88591aaa375c1eb81b90c5a0f6c0db828f0ca64834310824504961a742678dc904ce000433c867b03e630c4655822b08ea0fd46df4173836606d40b581731aea06cc0da816b019236cc385c057266905ce30d83c907a61dec0d981b502d603246d988591aaa375c316809b0e1637240b9874b0e7e19446e184cf094a20da3a5cdc90136077c42c8d550c360f5c0dc862d07b609dc12282670ca236ac1118ae31b86133c0ff8d2d094a033c505473f9b92162c2c6809b1a4a18a430d83d7037206a431681b70ca21cc46e184cf094a1cfc3a68c2919662ae4514868f0ae22294658473f837206a40db8c3f147a2b24681868f0ae2229467f4173836606d40b58dd70e16372433583d31ba21adc30d83c90ef603246d9873f0e96287c6e881df1bae1adc30d83c90ef60f5c1e886230d7e1dac6dc8311060607a43ff882702e61d343a18c9e8e97026c0ef88591aaa0f5c0dc83db036e09dc122824b04ce000434e82230cf24c5c62a8a2c8e7f06cc0da816b1bae1c2c6e4866b07a6374435b861b07921dec39f827717161a8a39fc1b3036a05ac6eb870b1b9219ac0648db310b235541e9861b07921dec39f8dab04ce191c124800103ba07640fc81e51002463422f845d093611bc23a869b0d1239c46df473f836606d40b58dd70e16372433583d31ba21adc431470b836606d40b583d31ba2375c35b861b07921dec0648db3172a017c310862708d6126c13b82670cfe12f46d58dc30f2e1c2c8f287410e963462385c7510e921cfa1e9c1b3036a05ac0648db30e160a3c6d6864f04ee06fc6eb83d31b9219ac9958dcd0d661b0450fd2bb10c636aa46fd15905aa07a21e9c05f0c4e11ac33e81bf07a5) (ReplayFast.packedGroup 6 0x80c2868507002218d498e8d151b130bec1bf810a9aaf0cd43994d4d97de1cfa591cb23200219b47eb4d2f841e2be2694c1b50372023a690c7a70fed347e65b8896961307e40e44b0586fa0dd4313414782f20b7c58281471a3e3edc7e38ff503fe07243f891a322b2225c3378b091fa9347e68f81470c6e1434283853505be34840ff8d25884a0724513840c9a470ccc0854d218c6e143428385351f722cfc7df4d1f828e18dc28685070a6a3f247e78b3f8cd6371259dc1870215051e31b850d0a0e14d416f8b3b028e3f1c7fd81ff03921fc48d19159112e02fc3368277257a3f520a3c6370a1a141c29a8b3b05be4a7c24d8147081e21448d191ac828f4a7c24d8fcf084a101c8b88d0d0cda051c7e04b3b9f6e3efc6e2866d028e3ec2582c17905be2c147db8fc716763fd40ff81c92346225c3358ffa96773f1c16f8ffb03fe07248d188970cda051c7ea4b0582f20b7c59f8b3b163e2c12662c0510b692cee7dc842516760faa0bcc179198a143431b8635064a34542834d1999de3352246c39d06bd120e241848c998b05e466282029a2f10f40214cb98c6e18d42a1930d0a0d080e31c80110e7649643af80531972080a68ac12d025e045c0fa81f7056e08aa101c633156e0fac2128202997332e40788fa70cde3e7a681c58f233933fe23693291c8133ee184925703e933e6354869a99e70ea43514cf1843607d2674c6370a11338631b850699b706dc66d4cc58022154c6624cdb836a0422662c6370c6a141c475932f0a16148c98685e719520f840db81089987213c1f641f185fa07c265dc5550e3532e67f1866f1fa132de8d1917d111e07241f586610dad32ce14781f2995f18dc8e04b0996124af2655c5351132142a64fc42707d51b4e2a4841a87cf1c8436b43718b76170c235417982f218dc1b892c10a1a0044088817b04073e940788fe082f30f9c1b8820302f218dc31a86d3193e36746554c9f82f2080c1f383710da632bc6598553193d32ce31b86351b0232aa658c57d0e5532be31b86351b4632ae928855322ca12d426385070b764d0264fc6350836107c1f58847112a07fc91b4b4b8cde117a576c3eb22fe117a567c30316811b4e7e38ff51fee3fe40ff8723197a3ac42da80511faa19bc44e8d131a1a30f444f87f9112a11bc36981c7250a1d6412686a50d0d0f9e5768371040605e41f347878bd21a6a1f3c3e716961e1c5678ff68f0f18d43c384bd24a11e1e02985b50f0d321e2a38c578a3a141a5a5cacf1ff11e1e75881fd19790f9e0298d8104623f1a1b8c20302f20f9c5a58aed0a1a18dc1b8850d18ae321c3c38051064a04b4759866f1d55321e21381fd081a21443d0802d024a0c9262bc50d0c6e18cc8b7918d081a109c1f285090b121e1c000845d24323aca62ac7a911512bb62868aed189618dc28385090bca151c8ee4c4b80a612c42418468986321442064b59824a00b25a8c5470a0d2d2e2868011022205ec5a4cf9d160f03c47e143e787ce2c1c0ff842507d6211c44a8770967f4a7c24d87ba9673109491b4b07a0062c7c1738fe695c7109c93345b58c7233c22adc1fd1c22079420ac24d25c50f9e7e68fcb084a0fac425889f164e2ae2101c1790c6e3eec1018fb725823edc5678fb9167218cc55b8553169508c625e8469266611b2101cfaf1f7a18dc21287230406143492380110a6a043c2068851111a04b433482071d4d080e7de8723084a3ebc1018fb907d618dc31a8847156e45c444a8633081a102c331866f0a6a126c3528fb10d3621643e9850a840710942288b0710a245f4446888f07ce19a433186d30406137435385b523de11ea0bcc41502f22d645718b51169230c4118855b16462cfa624c57d0a0d2cfe31a8633156e2cfa61fc5bb07c108c67eb81ff0aa22d2c423884f156e45643fc8633017e08c40e34c319fea3fdc7ea866f03fe344c3fc81c905ce3f825a4d2bd04ee2d2413b8c3096933fdc0ff8b491fc130c62a88b4b1857311405f4b519f923f1c2a88b4b156e2d447e74b598c6e3ee47db8551248e2d62614c52307c12d662a88b3b16952d463358632969718d459fd26d07d52c960788f9a82f3105431b81791f963ff47dd81ff084a2cfc13b92bd164a3f6259bcb3715e92cfe3fe81e510022cb68b78ab71ab505e620a8b2d167e2d2c5718178969b07245a3c6cf0cd12c460ff86e385ce07220bccb4d15ea19bc0ff8425168e2c7c3718b1105d60e440bc4b4d9fae07fc2128b4716220fac1188bee969718dc7dc8fb1164b19bc6e28535248e2c9259fcb2d257a09dc59f8ae3168d2d2605f82e723bd2d1e21280bf168b31141f54b3f9f72109459d8ae307d52cee55b8633167319ac7df4b378a1a141c29a8dc4965b2b8c5824b2985fa0b72593c2e71f852c963378af4964719ac3378fdc961309dc05f4b059f923f3c3358af5884a4ada20acaf5082a4a7c9b084bd0b4203c47d244159b1610547f04af5828e2c1457a8fd91612401258ec66d16170d2c11b4af58c6e2c2c94f9361093612c42608b1d05ce2c7c2868aed0b2a2bd258fc1ff084a2be258ecfd11fd219b473b4b19a352141a585cfb11f7e2c26336863322de2c1e94f849b23552c167e1848f0d2e2bfe0788f9c95eb0f842a2850695db06dc0da810c95c7143470a414780a6097c0a34ad5884e07f457c4147891e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c1d0816898630334037484b85620aae0de884b215630c41558e070c7e000c31c8527185310048ec850890970aac6188575190206f470381bb0c7e000c31c884b0a1a14242f291d907c217042df810b02220ccc17d837d0d11212e0de81bb20c642a485882ab083e30c42ba8c8105ce1ad470383eb109e212c3fc889f03961b6465b854f185132de3ac824d18620aac0de8e070c7e18e428491d90d1130c60de8c812152381c31f85070a16148c28e83e10b3a25ee078901a927b18fc28345ab8bd2142a214c5e707c10aae0de863f000618e431e8cb7083242b415583ff215610942838535186206f485481bb20c642c4173863d196e1064856863900060aac1ff90ab084a25d49cd91a322fa07240e58d0f03f2093423792cc855706f431e8cb7083242b49cd8c81215206ec83190b105ce381c00186390a1a39c44ba9397085610a415584251aae42aa155c1bd215206ec83182e712ee1ad400285ef0be217944be893d08da25ec8578457112e223c36c8ab90e6e16ac155539b837a06ec83182251dba10b4107894ca72f25d44bb840512f132de31c8003037a32dc3f190aa9ce3000c0de81bb01fe010c02382c31ce132de9cd81bd272e42b424d90b1084a32dc428840a996f06f40dd906321520b9c35a863f248e32da9cdc1bd272e42b424d8c810376418c85890a905ce1ad470380030c7214d42f68d57215610944ba840710a2468c8be888d196e07240e58d0f169a07e4126846f1dba4b3602383330d120e0417d4d5787fe0ff42b992cc99034e6c0de86250376418c85890a905ce18f49d08419215a4e7c23784ef092242ac2128d0f12ea26844278d570ff232044d1539f837a18f49d08419215a4e7c85790a90376418c17386b5000618e41fe90ab084a266c4ce8455194609343548684a74306f49cf90af0376418c85482e70d6a000c31c84e509d20ff434290ab049a072c65187f10fee45c455b84b5215a10946ad539f800a12049cec4b108d14e6e27684f30c3e18e43428681070a1daa9ccc1670bd605b29cbc63d0e314e560de8006a7270d2c766529385f24a4a9c8c17b04054e3e02e805f2015041e03181069147176c4514e8f8ca23a3a452c78511490aae3bf82aaa71b06fc8fd4d6f9ade231a37fc6b10dfd1e4e3c0879281f719b407d4263802e098a10fc017043d4d9e0de82ee971319b45c4425f80a2097a1fac00f07e928b602d9366945728ac51647c180ba017c80d40d58f8203529c5c18b02cd4e260bd8166a70f167c23646c7837e1b1a9c2c28706bd4e0e0df932aa703311439f537f8866083c96a537d999201a4015537b802e002c76b537983fe4aaa9bbc26719d91fbe51587ee84cb014413247ef80ae1fba9bac1bd10b94dce212915f194345bc55b8ca0a6e31d641268688a6df41dc15a8eeea6db10940ff8b148ea71dfc3c08752a6d74dac89f866f21f94dae336866b21ed4da68e98414a6cf09a41a88248a6cb11bc3445363858603b29afc32b06214d6602380430586088a9aac26b091e1a129a9c1f903cd4d4613392249e7f3cfc3358f4483c711d412981e2a69f1d64344534d89161664301534b9cde07729a3c34f23c533663908cd884c7098c68542b5a2aa0ad255ec28f15794d168fb92d383261e7e3cf88f69bb70be467681db049a07e46ed47bd8b1e117215ad2d30f7a085c1e581f503b60ad41d2931d06bd4d0e1a59028a68343a435b90eaa66b3fa43598fe4806f4c7401b53338dde1b9c19a8e1ea6330d241a6907ea62b422435b908aa61f3f9c35b8fe8a5e3430435b90bea5c74104960c6b7208520e61848cf08fc31aec86c44c98fc221e225bc4c9096e0f8241ac839106910560ff8414a54f190c8284e8f96aa132c14d92d1179e4b0474792a6a5832d54265829b25a22f3c953803d08314a2e1d2829ea4af0d3487e52098c8a4822401c4a5100622b291dc535115948b63228647211d483632190c6a413190c82451f58f0a1e0c33251ef9f9619247e251e58c8e190c84f51df852a4af28eec8750a2947163d887f6a383191c322900ea377190c3229090a35738a40394cdf8936337a8c7d18f112d46a60208c4d008d466e14783b0a31f45f46874e7d884e39f2619c46f1866102a8c3c42510b6213c650c40b1942343a8b9d0f5209a0d24889515f83fe1fdc4008415838e105405f4e8f85863902746c217179d087e10f82f103a93a1606680428fdf18d414691c50fdd39f66b692a29ce30cc41114e4183e607dc195822a9c731ae435d90a69c43081c8324dd7851a4af25a6c20f169937463228ed49b9f109c2054dcd8866372610792809b87010c8dd804082f30ae41af414789361e62083c179028e041c008855319720b7c1f186370c6a233447585070a164cbc97d841f0a1a148c07f85e707c206e46be80411b0307e457c4d278bce4a3a657c41f0a6a2332083c1470c6e4b040bc814705be18d46938caf03fe041c57c4caf85be36047e58caf196e3f2444b8dbf8cd63f3a693c179028e0b7c31b86351f5e3eec6be8caf1f7236fc75385b5197201446ab8fb10cde225c4478ab91f7a154438a85070a16107499785bb249532be94f93610b2a32bc25d851d1a4d36fe10384330e7e211c3d18895005636ce2b286669b3b05ec0854d2780a6120c1f084af08d1080e0478d27012d051e0bc8637028e) (ReplayFast.packedGroup 6 0x1a0acc00901620e9c41b822d035e06a40d893bf0082274c195814913aa08bc4ec81550c5e4be40d382c50bea1a82058c1af025a06ac0ac80b1009e0024488800682b306bc0d5812d05da003451e81b113a2056453082bf03520e0c1af83a902f22444058924f26590566176800d035606bc0968911016220dc11681d502b2299c1de89dc83ab0934176800d106e28f40d881ab035e04b44e88911016206a40ea837f02f2298c117815914cd0bb6058817d05d90ef62c9814885db02c409681ab035e002c4888159106e02c409681ab035e08b417683b914c2002c0d889d1122206a4533822f14c605e419583bd14d231342c9c0b324bd0ef620f804687730e0c13a42ed836206ac0d7812d13a220dc15f82b914c2298c1178a67001602c40d581af025a24440ac4179874a05e2108c2bf04e902ce0ad8006816304b405881ab035e244451f40b1842220dc0d781a9036206ac02680b3025a274406f80b114c608bc5338379091a4eea059c211009a20dc0d781b1035602cc4e889f307062e7c17689fa8167084402c804d000220dc11681af0356037c05983b907062e7c13a8bd1031228f432385cd0c5e0ef45368a6b14de29d4533874327810ef601c80f703b50ee60d581af025a29821dac64d03b1084609682108767250400342ed845a06c40d5933b031203dc07c8a010b9a27d44ff8a0305da480c4fb42ed8da2183430483b9076a18040d887430ec223844738883105e21d4176851706920f946a98e350b2508460d781b1035627441088383010a277c30f8188842306c40d581af13a220dc116860f077a0ee41d986010352007453089e314ce08bc5318149074a0ae414f8a5f03be279c1af837f14ca070c10888051b1a36a447888b3069e1dcc1568a770d2629c24f3c1ab035e298441b832925ea29940e18da9069237924f1c837045a48ba4efc085188127761178a62906f20dc09693b900b6014402b93c313ba06ac0d781b113a20b1c00089df2532187c278818907060e1c34349df835606bc0d889d1058e00f46269317079e06242e585cd0d0d27769e188372772015c028805b00be000409681af03620e9c0d386130c2e17ac2fa929503124a441e7838701d6279c02189e313be27643a18bc71d0e114c4ee53c3906e4ee402b805100b604b40d781ad036206ac52289cf074e4be40d382c70c2e17d407582b90d414f062298e86a77f01041958a72a77b05549ddd2910016043a9dcc837037e28fa9dbc2b9048d0b1e27b82c6843b097410e81d8a76b0e9c9af4a7387060d7c15e8a72a4d70554917c379240529ce15f804094bb1174935806e9233196415a483792322974711800b025a043c08485230a5238ec1738de10376233c9da8837074e29cc0c48d4900ea01ec0d38041043e08749174a7380160e0c32381dc906f042408781af036206ac4e8811d00ea20dc2e3838714e54ed60d781ab02b2054c1678a669233297471181af0356002c0788db1025a24640848a6502a628fa52ec1af035a06ac00e93b3025a4ed4082890f148a20c40af8161149a295c72186e50e8629729dad3b3025a002c194810b1c860dfc005810b035e06ac70a93b5037a4b3448853b582f605fc0d781ab000e05640a98bd114ce29bc15887430ed629d29d9ce2315bf03c46d84add80a628fa569c12d021129ce0d681ab14e603e45698adf0d9a2b72539c1af035629cc53245218a4228ba418ca3f1a6d0c6e0ff84250e1e3974205879909ba214442d91a3111a474c0e4866903ce07941b4831b0d9e0b2c1768831116a2212246c32909194ec63558e6e85330a6497f53af8f4e2adc01683eb024a4eb6286810ea757002c0969316a7530c3c0fa45c78212043c2e38188a3c307f48f0538585264e12958c653246a1a72455c01b25610dc61b888aaa74f16f423085a2a74b000412353a380be091a9d0c5bd0b454e6e327869ea72f00249ca50b38b9a0622738c5cd257a0622121c05b0485207e40f88f6858f0b1c0754e07874a0aec1af4c298d0a1a041c285c50ed525ee31d846b0a12142c2e188ab8ae633fa155d3970555212e2dd85730bca0f82203c0f121510aae0de90a905561ae470a90b2855706f442590a90556165c4bd42ab837a18e4001863f1c0e24f42cf90ab0a6a0aac3f887f7234645c455b84070aa642b2203c1bd000a10946878897080e11bc24d845508d242ba155c1bd1c0e212c49e85e50376418c1558003039207e41078edd025a4c4a3c3c4eb0831167e61483fe85570aac00182df0b3e39c42968d108b3f167c45581bd05be212c7038003000a1e1c63e846909ce0f84654837102211e1e455884b0b42167c45581bd0f0e42ac85a90a905be212c1558e070c7e18e480d835d069a261c29486ef131a16fc1f283e1090226222cfc8ab037a42d442590a90c7a18542f285e72736167c20e901b06ba42b41a6898f130e10144c548aba7420aac29481bd216a42bc3358787215642a435d82df10961624155863f0c721bbc2df88ab0b454e86425863f0bca4e5c28348aba2ce22ac8df8f55273f11d422e539b8c7a212c2f285e7083a185c3c382ab088e14a416f800324311e1e0de82df10960aac703863f000618e431e804b0a661bb437784010b0231f433b85e70f0d4e5e29482aaa59b0e9c1884e71855618fc31c82df0a5a1bb265bc35d1903)) (q (ReplayFast.packedGroup 6 0x47429a80010fc618a4316844d13c208cc6d18d8f0d7237124fcc6290c5a11346c982331a8e39a43f1c64d0fc527de4718e7a93eb238c71841d3985a06cc0db811d0002022c0dd81b5036e336c08581d309fa19024f3c66f0469073612681b3036e389472a8d8b0cde047429a81cd04ee08d4404917111c622b472641cd9b16022c24491551a7a00043898e4d0cb207340f947138c52186c3168403085a133c22682328913022c1eb81b3079206dc08d811d0622122438992ba93c71c8c6b949e19a8e10b46a149df87ae06e41ed81b703f208a45628b1493bb456c18249d988ca0d6a4eac16901920f441e48354939f06cc0da8af1013a2b621adc61b07a2188c1e4835a88cb06cc0da83d107923a0a1adc35b0b460322045c08b07b60f4413a81b9036a273c048804f08c9273e1ed83d1002209d248ad19504690fc613e83f091db06cc0da81b70bff047427d810a88cb186c31185a30305022e1ed83d104ea022c1eb81b507a206dc66d810b0a520bea11fc1b5036e17fc66d408d88ca08fc046880b80161b1a2fdc05f097f002c9ca423f88ca0234133824d08de06cc0db823f08c201fc33e84bf01e2202c4768de70bf6140408e45fb8bf6351c6e448ed9bce093421988ed2501202e2328267011a08fc230807f08de202c25fc24d122a221c6aa84bf1aea339c3d7884911c628941f444bf837206cc25f8a1f139d274e28691ec939f36b4696935d1b5524564438d2c8bff0b7c0e585ff0fed023623283e30c5a188c046480b81e234f211fc465019208fc40548ed841e081c6ee480b836606d40b480c907a20f241ac446587b60f4403f8275002e1192364c02513c11196311862d07c601fc24c83db07a209d40dd8464846706e40d98232839b073466d44658792001c939846506aa0322168c27d03c901fe139807e84672cf41198a1b014627e2119c1b90366325203fc07f011608cc237848f139d08ce1f1862d0c46114424c808b00fe4e541194241837206cc14d80c2830718a430d81b307a218b41e480c903060d6a119c6230c5a0f8c2288499011619ec33f867d04d609cc126846f0792090413f823309360b446ee8de316a635f2168c24d07ae0f441ed83c913a60b4470489151a710b46337880b11da0cf442f80c9234645f42c481cb07da465c28682df0d5e1b2416886ef1cb508ce1f186290c5a1a7c3288445162e2754119866f13ba08dc19e80c90b122e8442f917d13b127764068ab713b3351c1f449d59bba378c6be935b1be90906311862d07c6114424c807f037206cc062846f0c5a188c1f18451093209cc135808b00fe093424d84cb19d609dc1208de313a608ce1eb83d107b60f2469c8e0904662ad24e9c24d13a1273e1268dfb13a24e544e749d1837206dc6e149cf9a9637ec70c891588662ad2295c52b0a5e0f82487c73f192e2ae209dc0170276043a479c33911cf0af411448e18afa3442459c42524cd20de23a9180905f016406547618e62387c624462b8af215fc2834613888a11340078c128c1b15d48a74601858603ba2c9c34f095b0d2c80643bd8ae617141f042ed874e04820d4c3810ed5057e8f4877a82b3139424c85c90d05037e20284ac817723cc3b94079825a01e2058c64703b101e605880bb035a06bc0d58a450232295406f83a7121e06c44e7800700f2292415f807701d618ac626861709e2294c20b8a4f034e2944202805d02c239e42298a5680f306bc0d680b1121e06ac52288370176037c00381b1139e08b40ac84f500f203ac1e782b9149608bc526815f240501e60d681af036202c44e7890f0356291405d80df000e0e9c177807900a6069c52885eb0bea295c52984531b8e03c47294159835e06b4058890f0356291441b80bb0232295406f80070362273c1168a4f008e0b0c0a48a4b045e29345e686170bd617d40758a5714a6105c03c8053080a29442298e7881bf06b40d781b1139e00240198035058e291c527865f14b102ee0d681af0162243c0d889cf035629140578a3e816302c41d3815901760dfc0d4832906be0bb406f859302a605e415f8837045a49ac1de81af11c1164e0d3861303110bb600583bd01620dfc0d781b1106e08b493583a703520ca41af882f14e6180205dc3bd016220dc0d781b10b261d840de82ed06f2183405d860d05da0de4473460d85da0de41e785930ec206f41de815901620e9c41b822d035e06c445981490c0203ac01986170c1a24460a981a691670ef40ac91a9000228fa3b0c3bd02b202c445987611166164c1de80b1106e06bc0d8837911ce23e405dc601017628fa473c593077a02c441b81af016a02bc470c00b0c1922ce2c983bd02b220dc11681af03620bb41e78379070e4a2c30082c701d62016278868685db02c44028593077a05641d38837035e06a49de860f06be054c00581d505da0ae4417c2b7008120161de815901620f541e6832b0ec2002c8d44761832a183e00585c68c1b0754176c2ed000d18064ea89d3045e27622c9c3bd02b202c41d38837045a06a41c18593001629ca2dac6350d01164e1ea8275001a28f21dec113016105660588113001206bc0d8815901b6013447c800682b302c41d381a902b2021403a80e3010e0ef41af83870b6a1a221dec837045a02c40ac926b00ea021400481af03aa001c8a982ed922a08bc48b41d5923a) (q (ReplayFast.packedGroup 6 0x1a4eec12d0016152451f83e10f0f18f421e87871a2d27668cb85350b121412033c0670a0d266e8e881e48b3f266c320406780ce167a01bc067006d05e6033817893ab019c9c249d180ce355a295c0670a550ef603383bc9397019c703437180ce0dc24bdc06719fd23b6033897a9097019c425448d80ce1232471c06714e5235e0338abc84cb019c13244b780ce12da241c067090508c6033823090bf019c98347e380ce4c4a142c06705091e4603391d88e3b019c6b7471380ce4582370c06711ad18b60338ca68c53019c63e462380ce2f5230dc0670e3917fe033924a87c3019c1f0435f80ce0d7a244c0670c6a10742f3932f0a0e32e461f44598c6a0c3c0fa871b06721b842be8732885311fc214800108d110a621b847f23920ff220bc059194902260449338882709b416283b487eb01540ce927487b703ac62093b68793019c007843b0aa6105c20d86350c760f241ff916519ca139428c842887af153c2ce850a87a3072c8e28ce6879318d420983fc86b719345c743558c8a121c6fe800107f908ce02c9304839b002c08541b988ea2e820dbc6950d0906d609f806c8367126c443416b883e0c82069c7f71c2102c613380b0819307f492981e6811b07f40e4407f8d7e141a033c06707a20f2403f8233019101fe06988e31c9a05ac69e806700fe017c1e883c90b4227cc1ac8e49049609242138277011a11a424d8aef05fa320c1478e0c8307107c647416b80ce202c03f4143a39e07a203fc0d300ce01fc3af8d6080ff034c0a1807f1b15050e0a180d31caa162406988e31c9a060c42a88ad0a6a05aa0c1c0d311c6393425291bf08b211d44f98e488287238c0d980d3030638340dc8067143e362c4fb8db91caa186c3168e4d099e12940a180cf1a7a002c4f989fb0399060e069806713ee36e472a861b036618b40db81df15c2393403f8d8b099e12940a180cf1a7a046c08e82fd0a6a12220a1c1b9036606d44f889fd028628ea03fc067037206cc02b82950185019e069807f00ce060c6b0406780fe03241e883c900ce0d540d981b50fc5019e03385ff07ae01fc064833d01a638946f38d3d0cde094c11b8241900e468c66440678bfe0f6c120835b01a6186c0dc81b30c5a06dc08d800f07ea047402084cf0a6a05247128d8b1c9a19bc0338d828bff09040698e5487b7188c316824100c612641eb835b00fe032406981b9036606d41e883c91c4a0d5472a8e491bce362c0b48a1708ea094c00089d11a790f5e120807f0192034c31481b9036606d41e8862d0c460f242ff83d722aa0d5472a81831a7a39246b0816900aa126423a8d8b019e113c2198a3087af06e40db83db001a0f5c02043db80fe06cc0da89d503760004120807f0192034c30d81b907a218b41ed83c91c4a0d5472a81831c1a2b8469e924f1ac2133c7268d8b053e129413e80cf143917fe120835b003619340ec81bb00fe032406981b307a20f240db811b06aa493c0a48d8b07ae455469e871311c639321ebc0d307ae0f6c7068ae104522764726446590ae23245a0424180fe03240d981b507a20f241aa89f902d108fe1298790839f02740508b42811727748f1407f8b12034c0d981b71c4a01fc2d08e550cde073c6c5811d0a6a034c47188031c9901fe1e883c906aa034c712808b00fe3584069808b11c639346dc8629036606d43168e63069e27cc724823f1a7a111c2138b33027e2bea11fc0d307ae06cc1e481b7023604742aa8e5f06221adc8aa8de704a602568b180fa811719b4731407f81a6022c6f389f301a6392404a835b00fe014c59540958026034c4718e4d0b1206cc0db8d2900a6013408e8e551b1614d4401408b80c6034c4718e4d1c4a1624314862d0482119469e808b002a392422389ee811707044f98e49011611bc11f408b837206d404a809100a6022a232c1b3036a06dc00485fe8483034c0dc81b5049a0254237848f092e39547248ba110be45f41f4841f084e2c5c69e423393ee0d620e7c05508c907360dc81b70085034e06988ed13e9034e00089e1048227d4316862913e6238c22281cd0b42002c119801701a60f5c0dc83db045603c456b8d2d1b56033c1078a06839b238c4f981cd001608ca0e6c9e10ca6238c30d862d099e05ac2aa81b3036e046c31489f3088a188c0698063093227fc4e581cf196607324e5c08b0e22272a4ffc1b9036a2bac5818a3100ca2fda4fac3d101920f241ac81b3036a05a402d89f493f718a4316844493f30f441e4805d00be0d524fbc1b3036a016c0b449f587a20f241ab80c893e706d40db85271ce927b62938e1493d3121c60a49e187ae06cc1e481b702d6046c2aa831087ef0fdc28449df80b6091a4ecc1b9036606dc006811b023a010417e853513bd273e2b8879d864e1e743934489801606e40db8041008607e420f8b1480cf06e40d9848900ce273c03589f30146284a4e7c1b9036606d44f680a313d1019e0d981b500d2027c0338ad08913122403389ce891306e40da8a1900d627c21adc48906b6195c04586c125750d6e0e6835b00aa27623f1c05502d108ce4f08d471cd1074e32992ba839b022c467808b0912074c8aa8233039a365c6a5871313ed08ce244808b22aa361c69c871313e9073633784890116074c0e6800122aa186c31688e3099e27e431491550c5a238c22681b70366) (ReplayFast.packedGroup 6 0x15c0d081950182092c56dd23906b11d5e3ab82390eda2b6a578c65124a12ad6197833b14ce2ad255ec58109ce0f8255acab505820cbc19d8af107c22bec2aa8120923f2af448f88f8962f18f43bb869a9607065408d4a6794ce048257dc6250e552bc619d832f0aee0482577c02112992bb631c868495d7083c710491f8046247a570c55707c12b5e0ff8ee1084a3b8a568ced7084a3b52565c34d06923bda562c951129a10144a94abd803e00944834ab580060cd419d8529021d29d65368ef9084a3bea536c42d0866442a533c5f1023529665dd85af175516ae16281bd03760cdc11144f9837a4d7a0d2c1a5099a06942f385f50bda16ac27c81bd000a048c08e8a67065a09f4188839d02de2962533c1bd000a047452b832d06220e744b2816f06920d2c83045ab837a16ac532c123023a0e7493d41a5834a068c2a781a5000a295c06545ab800a05bc53342bb800a06fc1ae839f13f1069627c81bd000a06fc31e8a65034a17942f885ef0b561a6c15d829f073e05bc53683b90aae414a536c5572289299e27c9127077241022d5c63d034a17bc35141a58c7e18f40d285ab0d45299653381a5037e06f453280050c7a14d42f285f10bde1a6c15d829f073e05bc52c84a51006251c4db898b0e9a053c8304a5989f2401c1dc8faa834b06fc0de863d14b217dc0d28a6b95961a6a533c63f0c7a1a8c528c5ef0b551b8e31f8a6c89f306fc31c863f143a43cc87484f90d76442227cc1bb037e41f427c841f14ca0b0431f86390c66344c8b78ab70ff20fac1f4850d08de141c52a85350aea0f8420684f321f61a1421e824d19923bd227cc6e309f218fc52881bf0c7a1b8c20d90fb09f2126c160863f000618e453383e109ca0ff487985070a1a1eea533ca710dc706fc37190fb0a8606fc3718a6b21f51b8e27c8a750a6a126c0df90e9037641f4532840f10a2468c5338fdb1006162415886e3220929d60dd81bf20fa07fc1554a6789f2126c0df82ab0a6a103c42d91d30bda43a44cd81e704ee0bf4533819514c1299e16080050186046c27585f982620f822cfc2c10c7a106c2a484b689f306fc31e841921f643a453284f9094a167c29a8803081e16248b786330d6a0ac4882459f837e18f420c90fb09f212944ce8a590b3e06fc94d842d1de9167e0dd81bf20fa0aac00181bd074e044c188832b12a2011c0fe8ef489f300140df8fdb09f2031431e841921f618fc31c8a590bf213c455e80e101ba43cc77a8f6f084e11d42cf45f98a6a2ad413b81bf055618f420c90fb037641f42fc840d10b6474c05f45f9837e18f420c90fb0bf20b0453383e089f306fc7ed8a75037e18f420c90fb156a02d413b8abd21e6109435481bf055606ec83e84f908de30ac1f44abd800618e424883fc956b18f4002869f018e13dc53aca750bf20b0453bc54707c129d62fc82c114e70f84538c63f18ad17e631e8a7114e617e43514a738c7e17bc28545f994e218f434d82bb0a9e06f40df85f90756068c14f4a718c7a17a42f285eb14ae1a8a537c52b07fd299e0018639037e18944e88a6694db15ec8bc4a6b858218f420d923f0bda29a625a83e094cf10948794a65837e19bc531c66b22112986078903494b306f431e811d0246295c1968cf30621295e0de811d24fa048a52ac63f0a0e17942844a538c7e18f42a6841d14a3179c2854a4f865e0c422b2c27d0ac9292632e89a092af255c4ac865b12990bb617681a6948b0dec1ab49c58aaa0eba4ddc1bb0b2626b60dd81bf21164c6480c43b98b1e0d3c4c8433394921a22160c639037606fc19985cb0b9a1a0434482c1030e0ee249bc1bb037e0ddc13a4935863e04a2255c4d308a612aa498c237100e468c6e043338666000c2918110925f00140df8375196d21ae3c98f7d06923d123c9c34f06963ce22d2c5cb0d110cce31f8ce50c720ccc3448a45000606ec1c085cd0ece348c17d437d807e488a199c3330ece1692199c37d148a000c0dd81bf24160f541998b3b04e9169652285a50c7e162428445a58f2616942e585bd126d16961be8a450c721b0c52785a5000600142008a49030e0244085893512622944435892e8f270df452286390d86293c2d28003000a05c40858793138a26ec2de922b135a29240488a51134a21ae2b383e508fa145c43a886a94a3187c30e803b089d292631c81bb037e29223c9c793149f0df40df8063037609d416083d505f61d9c31c86810c7e3392526d1dd1111292634082c104e9291e00e8128948b16ec31f9182906b20d40ba478780061e1a51dc003021d28961038d30943f15f40864a1d8032149c0334a19851e28ac51486530496091c0f992ff19f61c4a3d5c1bd0d820c3c2aa8e150242048c28580fd0f55285e2f38d6894271964475932f1407179c1f04077800204b49d580770081183e000812d021201ec1c1860e9403065408e49ff884e129457649fd84a637024fdc253039527e60b4837906ad27de096811c93eb0c0c0f491a505b927ce10c821b06bd27c62838d270a1527be35f89dd8a4a019a298c3cd0662171a076c5f5016e13ac0d383c3078a0f1c1d380ed01d64a6c29880530aa6133a298c4eb01da03ac4ee88cf0a61277627580eb01da04b400584cf13de212c0858547195114c6096800b13ba061c084810b0a620bea4f7c37108d6021c08549e19302)))) (q (q (ReplayFast.packedGroup 6 0x355e18189e299771aec35a9142992318dc31a8cba971b07fc39dcb8d03910d1e6a58643068e1cec6918d6f1e9e0b9c7c4473b8c6e18d495d873a915716248c0473b8e760d1c16982d50c8622ac17384251ade36b4319866b1f2d22ae39d834705a60b542128d6f0f1736b4319866b1ea51cee1a38cf90c8618e4691873b05ce1df47a8473b99f218e43be8f8e868f352c67c8643068e32443c590f71156016c00b873a8f1732441a382cb19f20b5432186390f160b9c87f805b147e3c5c2138dad0fee20042ad8d5721a91e2e31b863525761e2a6d6c63722de2adc6d1cda308191e2e67c8639213e41e402d8a3f1db2109c6d5878b20d536ae02d8d5699230d1c1698d4b19f20b543218d231156324467c8637084a428c3368da98c66371455b8da38a6a365e92383ea9923190c67c834705a60b3c1738253193a30963369148915744ec1739096868f0b4c16a8475068e22ac612866f0cf930966a58c251a46463c83b4c258c6e18d433592bb20fd2fb629a885291570d1c16a8475059e352c321863705ce22ac29a8c2504a62fb2612c85321f12fb623a86370cde078c11b8589101a142455b9184915711d428585070b1214340f19181110719ac88347d78c6e18d495d909d1f7e1c3e252870e868f016c16a847505a6352c31b83470cfa19ac467909d0fae1c3c29a84a50a0e0f9c7df47d790a6427233ec63723650d1e02d8639000e0b5416982cb1a96190c07882e705c622ac6cb84750c6e0d1c28485918b1246721a3c05b08ea18dc286852302060fb48c088490b121ebc8df850b02da05a4039845b0aaa0d4408c83af0b5a174c3b581750fae220c2c88c250cfa0d1c5f64c25984a32426cbc05b0cd611d46a586390c6e37346cb8b3b10a6129429a850707ce4012455c05b08ea0934124824706a222ac3359143052a1c3c2529004915718e423a88ab231e365e51f8f10915711d4219918f07d22adc8af88ab219d364e1298c9c9a8f016c124824706a60d446a34d8f879e0f5417d4d8d801604b4085810f02fa054c17d8d8b8652046a6c3c42703fa4a0a6b0cd61024d360e219820f250535f624d846f0e1d229640087fb22de1e9c55b888d08161034015802d07d20fac33486670bb215c42d788a4986734348c79171186535ce10787a123464df26abca2d11551e2e6118d7310021b3c3c54d238c6e18d495d4cfb9a1a1ff43d19171085a33ec20542d58c8a348c67c82d50c8618e48988d57245a0b9c6b48f07147e016c6bad0ef0cda44ca6b4c20f085a07243f891710f462254206802d0056199c3348563064e049c2fe8d61916a1f426abcd4b2251348e67c82d50c8648b432291311aaa0b9c44b8d0d2346223c4628d6899f318dc2d08d230a150b5632282d50cd619bc6b086430c72191c84a913721ea0b9c02d8a3f1e1a083c21681c90fe245c43d1840d081600b429a84a5024a28047f947ef8c6645bc31b91970e96103a1f3c6391aad0b563218d550c8e18e431b88971a26343444791d3118a1fbc8dd82d520ce0f9c67c8c23212637442aa8a3f13ee058428543e78c6e18d417e83030596424c2aa8e150e3614341f342d58c8e358420188971a26474c68688c50fde46ec44686390c6a1164849872319f20bf416a81f503ee07e413b866922da10b45688d1120e933e632391bb0e4634344628633231a18dc31a8b410e0214d43b6850b0a0e16242ce85970a3a117c1f0849b19f11fbe44791a31ac2190c31c8d6905960b9c59790c70efa3e0c8d187a11aea3c24107842d267e00ac87880cf0fde3fba6bacf830c7228fc653805b03f24cfc8784d69839607240fc81ff041e35bc6b48f09194e431a6b7c011009e1cea6b4c6391ad23b847ac8a3f04a6016c8554d698c6e18d422c81f505fa329c7858ab924922d02653c63503e618e4005812d194d358632186390c6a19146a5912b0c8e1ad484682e71ac2225c8d181c903f207fc10790c31e0a07cc005812d05de329e9278041235203946534d618cd644ba6abc055032a335a22cc6370aaa116470a4d558d761ad489b4d5380aa28fa6a5c5530911351e141835e9a871ad45984d3d817a1b5a69cc6bb0d7244e2698c5550aa644f2429c42510a6343a696d295021534a6059810a9a4f18cc2168e609a4718dc2d0805d1a2f0dc42844d1180b628fa67fc1e519f702840154cf381c20312244c6370912142a675c2b925f933a61ba839d06b106a61a181a9070e044206fc4d501bd33963bf83630e9a47fa66dce7106b9207e8fb881f050132de1c985e10325329e15c80ea994b0d641ae839f048d325e1d6877a8f273cdc3c98f44992b3f3c25290d891ab147c46a9276991f1a04930868491ab147c674471399d20fe2256c39d0e250efe1bd835e877712b480543b7876e0eec1df88d498fb0d741ac839f2579186635f861898af159c1f29216989b1b7439948438f9e210a620c38d032130fe0089176985b154c282472f8dba1cba615c5eb034d2f562e89348979b46d49274bc78b862e8627683e0811313c40444b8f89ba1a9a06fc5d901bd2d4e1d1877a9687070c907486f90de1cc435e86430ddd2cf61ba839f06bd2cee23a870e91570a3c12586531c8a0e7431643b5803619640f981f511560ed401bc3a5006d235e02d88d696670b7c9d64b2b9bfa191499b861b13d11806275860095f7) (q (ReplayFast.packedGroup 6 0x109456a8d691d91117641484591a961fcc07286370c6a03c435a845d2022405c21287231b5a229c46188cb0cd21b5c0fc850d03ea141c17e92b288bb1ad46a587f301ca190c31c863701e2117420f89ff001628fc09687bb008e010c286851d0a4607e48f681c908de1fd444f86d90eb234bc2a783e109ee1a1c5e1860e9a5f04b428589f7015e17ac17649ff884a364222ecd4b1052077c3f983e301ca190c31b80f115aa11244ff845d07ce3b1256ac3e3001604b43dd850d0a3a2be40fc87d693ff20a43f986430c6e27fc35a84590fe6039431b80f11ad236b476588c311962aec56a8d1f8a1a2ae256ac5070a6a371437f87351d992b3e37d850693ff002c09687bb008e14346c048298fe60f8c07280f11a9627fc8049011084a36b440088c3159e143428e882903ce308c0fc8b291d7520a607880e50c86405435a82fd05960c0c36b8829202d2b3e3f980f11a9603948088643084a36b446590150c6e141c70a8535159e405a4ffc6430fe603c4072863713fe10946d687f7114e2b5428387bb0a6a1034428917d07d6347c0ff936d1a530b2c0e44d1fa04a32565a68ebc95ab1fcc4ff80f10c8603942128dad10021fdc6a583e30a1a147456a902505ce35a40e48ebd192307e4594c00b025a1f5a56acb1f05962cba4ffc0f10c8603946a5905120421ad417381ff068e072482987f10fea38548ac889f0a1a079c36b88bf85fa20a63908c9085ab07f416a46fb9a2a043c085931d0df51fce07280f1238203c432180e524121ad417392091a96191482287f31ad23b0a3f9cd4b038218dc005812d0f76143428e87d703f207243f887f522b2227c55c86d720961c8422c8c912422407a3ebc047008213d422247bb825a002c2848507021e042c2a7837f0b820bec19887e28f17362408746fb86fe0bea22ecd4b20421164829434783fe0b56181873a825710cc6ab40e588ba0d1c6a58cf905aa18e431b812b147e04b4005805b01ca1e2c2a785550f7614248c187e303f214348f286fb0d6a2ae439188bf113e225444e8669084a4daa3ddc63909f634a23c5c6371ade142a072c34705aa0f8c6a5812b0c720bbc096800b147e015432181c11b1a147407281f903921fcc8b5850d15f2016c22e8cf9084a3e1c87b936b227e1d061298b0a81cb011c02091a901ca1112095c45d068e33e416a8643025614d42aa87410f163c5c35a8d231db210946d687f71052232c0e581c9049a07e40ff87bb1dc91e2e3a0812b0aaa14d422e834719f20b5432184270f1636b446188cb0cfa18cc8f286fb15761bfc39a864721451eee31a81f505fa0c245a082dd1a8e452c1a591008f170b543a08427068e36b43fb875b841e07223a0c12b08ba0d1c67c82d50c8634c46a58cf91e1e44ec31b863507ce4aec84b43e78e463442095c45d068e352c67c82d50c6e141c286812b1e1e191c2198d2f212d04ae3218cf908ba19f431b850b0b3a165c283851d07c2143416a8d1f02563c6c3368ef1084a016c6d687990c8e1aa43fb880109363b6459084151dc904ae3218cf908ba19f431b85070a1a0d1c16a842707d636b43cc8847100220a44619171081a04ac1f3878b0e82452486c86d70e42324417e8c228e83190c67c845d0cfa18dc283850d068e1d6c36b86d90e421d045948c908f17435c56a86fb8c8e42821f3c64319f2117433e86370a0e14341a386fa8257176431b85070a1a0b5421383eb108e1e8c3218cf908ba19f4285859d0b2e14741f084d107ce0d1c31c84590efa04ac37dc6fb1572452237dc6fb0eb735a48f246fb8dae1b6437d874105b904ae8a3914b1ffe3e4436b86d90eb6033c09580288cfb1aec35a914888bb0d1c16a863708ba1e2c33e85551c2a1164285850d0b120f9c6b787bb0fae1aec68f47d785aa190c3eb842713fe36b480286b50c651f5e3218f1d1d721ad425287ee8f77352c67c87bb0cd6129422a8c951d72361c3eb4d6f8c7228fc646c16113ed1e2e35c845d068e0b5432186390efa18e464687ef0cde19ac212840b10a2191c8be83e908ea3dc43c5805b1ad228fc7514c8d8c6e12942128dad118618cc335845507d2211c8b8840d0a6a141c28683e71572401233ec45d05aa190c33e846f08ea274c6468d1f8c6610946d64c8d8cde19ac8848f9904d61e2233ec45d191a0b5432189d31a3e19ac33e4d1f8e1e401a646c45d068e0b54321863900aa28fc46789d30cfa19ac8538d691e3d274e35d86b5229911761a38d4b05aa190c65d8d6f08ba348c4e98f4f03fe07248d188970cd63e324e9c4751a9633e433e866b26d6352c31c805b147e42746c18f1488bb35bc3218d4b19760d1c16a86370c6a4aec6a586390c6a11741268c8d08b2274c7c48f8b1e9e1c8c6888e9d107228fc6a38d8d1ed214343378d1e9a2310cc10781c9194f4c9433449d3849a352c23a89d30cfa19bc83b89df851e277a4e9c4751a96274c6c1867d0cd63c524e9c639147e329c6c681f913a5323631c8f5b20d211d41298d83215a3444771445d9a9611747ad906908ea072c6c18c8d0fee3b8c20f87b1025a002c742807088bb352c31a845d1e9e328c3378f690532016c516828f0c5911766a58cf90c6e18d423a845d1a961fdc0e5867d0cd6427222ec4750f622adc8c6807307da05c428685090a0e162468a845d021a4dac98e8a2d05f5) (ReplayFast.packedGroup 6 0x12bc21448f385f233b469188f30dd9246e0ae810c9207153428f83e0817b1ac405e8ab891f7192435f8a1c82e715ac0b947a5878a0f341ab450389ce13d406241ad8c6e03962128da2805f02ac01780e5005238bc0d781ad0362140c47d9251265e1e9470a85070a0a38fc35f8a171c76240c55e83e10b0604743918a5b13ca055c05b82ec920703943d285051c46165c56f47a58a06107c0178e2b015634dc0d781b10f4923ee281841f005e38ac0558d3701ca06bc0d8863b0a0e1e962868e088a0700a4717802f1c5602ac69b80e5035e06c420d863b0a0e14342198e088157039470c402f805238bc1e480e5005238bc0d881ab1a6e140c70288cd11d600bc24d87a50f7223ec091924d018209dc0558d8491f700a47178d3701ca140c70288cd005e1e9c453841f148238ec6a5830f1c7e1c8c3348019143a07e410780371bc1140e0728a411c7634dc29380e5005238bc70a85071c4638fc31d926d1aad0fde32485250d7e0fe41fb83fe81cb00a42a98e2e80f314d4495402981ca38ac21280291a6e01e4281884722e210343dac5352535140e28191710816140c8b880291a6e246c71b87b51aba039471584a51b0a103429a8d490c7e365a281c903005234dc3da8d5d01ca38ac0d681b10a06361406d8d49120e242c47d8af709ce1b8c6544503836206ac28180a695ef18fc57b8508920700a469b8079123638dc3da8d5d01ca38ac0d884a51b0a036c6a489031c460fa416c84551a1900a60728e2b123638dc0d781b1084e00a43d188470f4221446ad83eb081a143429a85070d5e3432495c50d0a09246e3da8d5d01ca38ac0d781b10356246c69b842700521e943dc892b093613140538d84925706bc0728e2b0362109c01487a3108e014c234846f2545246e3da8d5d00a601e40048831000e388c31f82c101e236c42d0897b0a1520c62a3813502411ed69d98e210f6a155471f47b59c4220c429a87b51b0a03947158e251a6e01e402a81af035a002c25f80071c0a388c181891b01f224aa52ec12d023520c63da8d8500aa388429a80e51c56390c52e85090c7e20c4712c4271c6138860728e2b1c4a14347108db10a0a29747214e259c462b7c0728e2b1c861aec7148e3708ea19ac61e4a5d835a06c42c485a11c6e11d43358a5c8f6b4ecc712850d01ca38ac3da8e291c6d39361b8850a9c5306b40d8869708de01bc71483ec9c4b039471587b51c6e4ecc2d085050a6a221c24d8e249c4303c471147b5835a06c40d58475094a01bc3da80a681cb149c710800f1c9a357472a8d8501ca100423783ff0886107c0d681b100de1eb48b8840d081614d425285051c6e166c31440e58c9a03947114e558c8a3884293800f080211bc03386af0c7e493c42e8e431b6207b471b4e4d9c42149c711800f0c0203c40338db10c7e4962724cce107fd388669b8e490c6e19346f0820f1c4214d48b44e499c9235742938015092e1002724cd37035e06b40d88e49083e00a43d287af00de11bc9674e498a4e00641ff4e31835e06c420692a1005138960d881ab014e47f42074e21835e06c46cc92a1004d386603c929a94d3131c5344829a50e20a420c402f835e06c420f802f03f2081c1078e05076a3782706c5c307c1382696f8028806f18ec31b81f503b607cc01b81d880f733b417c852900f6469a14bc29725fd381e2f285a29bf70e741d3816699bf2c4c66f8c429beb18949094de78bd64a226f2c6550aa2378e2858ddd8a0e374620e932f0bce16ec98683e09b930aa41b483c09b8f0de40ae90b29b87160c2bf86250c3a2e5c24c4db98b6601941b7889290f700ec675448d86ea123229ec83d10f614f26c8cebf085a40ba6c4c64d0569361e1e183cf053d360e2128d81894a102a6b9d2bd26aa1a5494f48298bda20a26b7c6c10a12141c2ca854507c135862fa88869a8f13ac1f04d2f856e08841e2829e9a531ac439192a893cf094c4f34d0386520c441e182fa83db19ac681403783da00da691c0172525345602d82670162092412381dd25ba0adc59e4c858606308a570c6510832107421c8ae0978713b42264b57869619b464e4ad5a5ba275412348d385b20b4c39d48c383fe2306686889722b2468c69481e6917f2ad4185871a914b11d464248538ca2106a414c01907fa0ffc272852a8313043c194878a80fb2e7c2e588cf118201f40c44805890e08ca3f9c425114906261bf81888e4b234c33147018d762d5a36bc41b13ee0474098844e8c03348c072445d85fa4d4a192c207184622fc33442e18d721ad482e42ad818618040654147a5fe0c341d5811a81cb352c3f980e50c8618e431b80f108ba0b7c0a3841f13fe002c51f812d0f76183c08480430a3a148c69780750a9e171c1f0838709ee20120a3c45d05a60b2c41484591a961fcc07286430c6e18d407882ad202a404480b87231b5a229c465866316821c0435285350eda141c28681470d350ab622e82df105211646a587f307c6039432186370c6a03c417382e1254e41746d687f7114e0ab4764800b025a1eec286851d07d61e643eb8847093607e48b88667081a1a9429a929b03d61a7a156c20f1992199c3348725064a141c28683eb0f32211c26b87a3055a358401643258a6a3454206885310a245f46b983eb1e821434192445d9a961fcc07286430c6e03c422e9015254e))) (q (ReplayFast.packedGroup 6 0x496a113c6fd0ee9075e18f8515169e21e20b9c0010085035605a92e0804b00940dd80d502030e0465440d5804a000c47082c107c22ad46268a5481a3049408d406b858a088a012c2270c6a193c19a86df16ea2ddc0b986ab0d1a19dc33c868b0d1e194432983f903ae034403581af064615bc012810105d2095c5f28beb17d203545f34257866a1b7c1758025064615bc0d786df066a0cec08681290f9a1f443e787d510d248543788257180a302c60783e50b5e21cc28b84050d864c0c608425784ae0d8c1e0843517e22fcc26d85af076d10d63bf843517fe136c2d7847d1112018c2ea8dc7181110d61c384d5076e16bc2d3860918050f061c38c01180e2fd426d83b70b52182460642e982020cd436f82eb004a10d4012856f06461b7c19a833b05d2319463b8c6b09b60e642ef877f035e0434094838711621f3c1e0888906ca16a4629860918e90ba6012856f064606bc36f833506760ba43e687d10f9e1f5443492150de204341c3847b04ae0d943038c63189e13541db85a718ce18260ae8cda8c0f1dfc26d85af08fa0edc444806318a217546e38c6c88f731a463983e50b5e21cc28b84050d864c0c63d42e9804a15bc1744101866a1b7c012856f064606bc080847b1842307c60d8c1d01ab1dfc26d80d488f7009421ac1c3086a2b42080c56f035e0402175c0250ade06bc15482a302032f7c5ed8bdd17ae2f8408084db0b5e1f541db406b867601ac15482a3151901ae36f833506760bac5538a9b15522a8c5468aa50ace0c743bf84db07ca16bc2ef886d08f61ccc1ca838f00d62a7454f8a4b065e18ba175c6df066a0cec21a86091a66181c0e18a9305d62a5a303cab10c0e2ab2304c25b08662b42303c4db07ca096c23d82eb03862acc557877f0bbe1ccc031806901de275a175c5af09b6159c5478a99152a0c743bf83990bbe28d4175884088f737b40ff8e1281a32dd431a864f066a19e40eb8b770dbe19dc1fc86530ca21a3c345868d02e60cec31d87590e42034421ac33b1b690ede3bf85df0c2104062b5893481ab177c2d7810081a3034462e8aab183231845f18c5b18b215ac0d7832305460e643bf84d30bbe16bc91e883f0c222104445889110d21f0c1b2887111ea1dcc35b80d514421ffc2258063013611ec255845511b50356151801f24d1034635280d501a20edc1548434876f2fec50a8bfd17b22fe45fb856b003e028426985df0b5e0eda21ac3690386096c21a8ed70cc6229c8b78b18886b06bc18e86c9003e10d42b58a39143628cc51885110efe0e6426985df1081096e76a820720cd03463ff806301a20aa412d40d1835e0c745fd8bfd17f22fdc2b5877f09a6177c2d780d084b70c741b481c304b6205c40a88b10c0e4d5c6684607835e1dfc3e28399187230d461b856b0b5e134c2ef889081ab0c745508a91158e2b0455f82a307320da40e1877f01aa276c3ff844b00c6026c12d8811243a206c9148a250501035626982a3063a06c4050806901aa372221ac31d003e28e450d8a150efe0e641b48b4286030bb408e42e9864604a212bc77f073220ea0b9c64f06761b7c5ba8b7716ce0cd431d86350d4a1a3433b86790d161a3c328865307f2075c0b985770c0e095c5df8b6d16fa2d845dd82a106d2228c5c3832f0ec1095e19d86df0c0e2e7419a872104ae2de45b48a8316ba2ec45d5831f05420da43bf8399108620ea12bc4db0b5e0ba412b8bc516c62dbc5bf8bb30efe0e642ef86d484af16bc26d830104ae10145af8bb916d62dec1b482a1063e2d9212bc3e5211a44b48618e6b0cca22a43fc91d304ad0c062ec85db1771095e2d783e509b61ccc44581c70de207241b48257086a0c0461142e98b5e0f9426d8a7d150a29e45458a7b1512177c15083690efe0e6420288891082423443a82e90a2d181e0d78a85150e2a0c54483e5080a399a0b9c33b0dbe2e7419a87310e564a7418986c30ece0f845c284db02e6287c0d581af0c12297c53f8a87151617c41f28d5d151105ce3bf8607177e2a2c1f28173085a39aa50fc4db0b9e2e7450f85cf15862efc5b68b7d16c20da41508a5910812e762b3856f150d29662d78bbd170e17944518a58970b173c5618ba916f22da45418ba716ba2e145d88567035e1354150836911461dfc4208bab0bca2ef25bbc64f0dbe160433b86510c252dd632783350c6a0b1433c865316e92d9e5b3867717312d9e327833b15021b7c5ce856b035e0cd42d7868d0cf21a2c3478b668dbf1b746584335866a1b7c396433b8b0a0cec3984b75867208a4937822296cf2d6c5cd8ba516ce2ddc54085df09a61dfc1cc86d585420c7c36a4b658efe0e642ed884095872d941ca839116e928d626d8a1f8b5e315a436c3690386332a399c5af0ace222c436847c8db7419c21290688dab0da442046c98daa1b2451a46d58046007c56146739f6a07f475745cd8d6a0b9c36a42278db6089c33986bd10c617341e68387143e1cca2e6c863044e1dac2e285cd02191dd61ca87748ce719cc32046db8ce6361439686db0c81361633983cd0c821b6c395861d0ed52ef66c285a90b5e2ef26c2cbad0b4e2ea26aec5db0efe0e5437e8e732479356e3bf85db0dfa48f2654c3350dbe0bea57bc47f07c12b7e1628e4094b7179c2f580ca91370c3c44d4a178d8237924f2ccf9143a006431f92728853) (q (ReplayFast.packedGroup 6 0x203440387b1156e468c03883e90046071a094c32702511b363668c6b18de1b2c63846cd97aa1b3467a4bd58d9e1b4468046cd8d9a33da41ac2b722a116e62dc8834978f00340ec4bc59a960f625dfc63724852ef62f9877a97771acc35b8f94976718045d986350c6e4aec7a54bb9999e317c3688ce288cb11946d04bb39a962dfa5d8c41f1b792eae17e8a96975322348d18433041e2d3465e41cd825a07325d2c6b70cd6344a5cec1ff04fa1ff25c1c75b144f289c6cc4b7f8c02190c7bc8b8316fe18047bd4b7f96fe0f8c30086370e463dd42128dad114e19a40fc820f16863a6a5c3c20f085a39646cc4b8388b22e0a5bdc1e909362dea5c1c6011eae18045bf864303fe3de47ba842517061fc442381c907d61b3c72c81ac970b1acc3368896970745640f28277112a45c431a842508162e0c3334b7f8c8a18047b94b7d8eda2aaa488c12d02e6011c16180af04460f14198891102112dee13b8b12967f1acc59f4b798a1a499a5bbc3e30a8e2ca25bac00b24312dce2aa8f7a96df19b43358f6a96db1c44976841c96d719b45b94b698cda0c0c1a5808a96cf16a43f64b658a6a35e25b1c019243d2d865208a43169f14d42c488029687321c5944b1b8d72225a58cc50f08460faa577c7f71002156a0dac253019e384413e87f10fee47343d881b501492b5e0fc91a895a300449c84ac78af21b7a1dfc39f077d2b0e2bb8ac189e21b7a55fc5611ab52aee2b78126807300e408d453d8bb210142b0853c9573015406547d3a7361f4a559c32b03d51bbe32186ef0d12143474449f393e607ca51bc64b146d2ac68d88304955f013c9c44aad88664b52555c7230d624ad2554c6590875130e26183e08da710e43694aa789820f82552c337263d2a8e35a86b922812a86336866f22652a7e3fc9368953b32941244a9b8b2a0f8254cc2e70eb52a5e39191cb1681287e2fa82ec8ec710b410388950ec521ae0fe873a8f2721ac3c98f65069a3dc205dc0bb0bf907ae15b81eb0441284e18781228b7716ec9868a1283a310940e89249081906a62df81a8903f0e6440f407d8c9a01f24fac6b913e923962af8a1e8de31ac4472456b87361bc20ebc56b03ad2a2e18e8dc88e0319b438043f58c2e0fd2414ca8b1a550af615e9264887710ec414413b85e204ea1eece8d07b929961cd8a64863f004418f4a95801e3622549c6471a29274e35c89d28e5f15f43974a918afa313248cc00d12312a3e32291ae8827006c2094a8d8ca2471a141c28325611836273860c9453179c9d3421d801a087215ac00d056912b619584ac8e6b132c91f46ff8af62f1a2d8c5bf04b10a6632982988acf28ac51440ab815634da014c0291c5d13d63258dda89c31ac45a08ab90e464a1455d86ff0cd213842d883950ace103c44b85df0e6a236201ec4f5007a4d8a545c01b0c9a304c3728688951315dc1f04a878cde4362542c22b044a0cac9264a8387560e9408d4a7f956a387a3e8c4b90fa2242a53ec32b0445206e096881a94f706f40dd82229147000c022887501c2228a53cc63f0c722872532c5e30325297e2bc811a92af15d427a83e08cc319844ab49158cde2452485c0c5099a1f0a050c9d1093102760508947121602744b546a7a3e61a9a4a0c941120a02744b249cf87c215e407580e905861f8a434c1bd037e21a24acc63d0d45244e48989cf12b1296633081bd0006010c0dd822512ad292e2e984aa949318f434d4a398cba249a43ec57f024114fe4e189b90b4e26f42e8853f0a2a485443e4a35837a06ec1124a338b0a1c1c0904a318afa1ca6394878a944b000c0854a21836206bc47c4a1f8b4e2f5250dc57d021528560988120940706f4966491f83320f8247fc91f11fe2bbc48949db837a06ec5368aeb1299275e262929e9393000c2bd810e93470404084427f8c7a06f40df869d0d3612e41d584e504fe2bb249ac1bd074e49ea480c3a709f1198633089c70cbe268a3a2c01f0e8923f60de81bb058600e411048bf8c7e18f445f48db800606f40dd833700860892451c1bd037e18f427588690d3d224613f86848cc3198452444ab895616a46e5488b8972001431e80c709ee1a7a444c1bd000a06ec0df82b7044233cc14f40a1911224ec05088fc9113028c04f890081a303444894879956a06f40dd806a90eb000c27b84f3008921ce00280c309d6032a436c63909ca13a4340486985720a7a40dc003037a06ec9ac4817837a06ec103820f1f5d20564cc86f71329204631e841b0b021f323eac13102391f4627b869a8f9b0b0431e932f140610723b0c1bd0ec11f160de8a648f8712e41f04785a3622cba3bac7850f06271a3b7c7731636176c4a440219736282c0108a848ecf2b5c56841638bd60e840b181a68ec30e741884733837a194c32047319d5207fc753472b8c3a189424c46f18bc64b4c3b746df8b7a17941f046d58b021112364c5e502451a362bb85068d17096c0ff8ee08cc7398458046098b3a0f82303c5970a46141228bc4870c8a48cc4f444358c8a121c6fe89c9086911f638392ea88f71b042854435a4ee374c273852a87831094619401380a6004c1dbc1bb000d0e06323826486c70be48d34335885a4b245804089852a015c1238089018d0c8e32c81f2863f05ec9104173825a05ca175c00105d319244f74257a34245f403983ed02e2) (ReplayFast.packedGroup 6 0x270420289a68a77102423881a50bce0b042588a72881311c40d282c10bca10242588a7688130694043800508d2102424782c108e22b1c00184fb1a59102631e800508d20db6277869a810f11c40d281eb0c7e000c31c8005037e17a420484fb00ce2fa429d8469010e325c2a28bf0810f00140d28471081206fc0f5863f058217a431c800309f6019c5f4853b08d22714417893b06da40ac7e88141013a24a42788087139d0db60df81eb0c7e11c416085e90c72000c20484fb00ce2fa431e853b000a06942348791083212bc4b38427138a20bc4b6834f067e3e8404e84f1139e2b0c0438ac712e224a41b689168a770b0427d8a290d32188c4b4896d07ca259a204c4710bd2069431f800508f611a4204811d0c56182223dc1a514e22fc2238c3b9034910f60e18d448813131497c43b98c7e001468b850a834b07ac0df835d0c7e0694204843d088e27c4238903b0772438a238c63f0a1215cc1608a68888f0b042f385a2887b1024160911514a6168c29d4409834a126c160863f000618e44f885350bda188c2d185090a1a15cc1f084e509d60ff421e910d0812109c9008efc887b0694160863f13e2188c31c80030bda168c284857307c213941fe850d0a6a126c0f5840f10aa46fc5c088b3207106964ed81eb08e206fc1ae863f0c7a0694223850908f614ec37b843d131626442c784532076262452986ff08311bde0f581bf06ba06f480e83b9055510f631f850b0a1215cc28681eb058206f40dd81bf0c7a12bc529841903fe0f8420f843d256e08943a789548a7718fc8b2911488f718fc0d285090a1a142c29a88b313b511c60df866d0cd643920d2ca7903d606fc1ae82c10b12168c2f485eb0bca185c30a8a5314aa069481e90e5222a0d3c4c5847b131d069628689db03d606fc1ae866b034a27044c7874715ea12ba0d2c1eb0cd614342e7861713b629e40df835d0c7e000c002863d034a1bcc38a8ab515221b54197853d0f0211c41d98987035610142b0853b10fe4c448c0453d837e0d744cb89a5080a12ba238c1eb037e12bc39e8ac0865f262c4db87391369069628681eb037e0d740d28471131626dc39c86fd0dee26d44c089b3065e1cba238c1eb0d6e19ac4ed8ac11c96393c8ce92b708e211cc29e4ac1880a4ada0d2c1bd034a42fa4edca7903d606fc1ae82c117d240e488690e113160ee42d185e50c2e1854529898f221611ee2028445130d11ae01d811c888f07ac0df835d0376403483983b9210907ae160863f08f607ac30a85a30a1215cc28541eb88f629e488982c10c7e2b04569847b14f211ac7be863f000a06ec30b8a530a9e068c4f8811d0196048c062832d01b607ac781844713b52b4e7f4847b2242410c0df835d0c7e2b4c529854f2236142c4f884a50bd6262c0a5894695a711ec53c9113058218fc560c5a30a12142c8b2850d0a6a22cc88d48498c121ebe31f862b0a8e0c0223dc46b1efa4d842cd82c118960f8431f8c8688d711ac53c911288d711ac23781bb211630ac0de90c1000611ec28683ed1932212442782df0f5e1fe40398e1102e22b4c781447b8c7e410c6438063037e43ac0de90c10376422c1608003000a141c2848d2d158228a408a812d018a3c0c0da8fe888d7410c0df835d058218fc0028c8708d6142452a86090b4511ae31f8c87185618e4002850d0a5211ec23a9121185211ac23484e9153511ee4c483ed028a46aa1b8c6c10a120dc423d4c2b837e06ec8758253211517ce2f9870c82c30e9c0b08c2a989f0ebc3514bff8ca606f45ff4c4d80ae233a623c5e9251d20a613388289873131c92e4c37870e42ca61ac6950d0d2a9e3608d6f0b36142254ac467151f12c4553435589d213cc1aa48c78c921494520862307f10e163228a8f266e0e1434244c38c8a30a2259c4b309851e6e3cd88c7152a15ec2264c218d0a1a041c2c3850685303e2a984bb8032149c6708400887310e425d4c0789ee031a595c01500a62caa46ac59511a91826234846b09622a6a21cc519087232e41fc44bb8852303c54d84bb180d0fbe62a802a81df03bc27683ef087218242824c1f8032149c7244c1d9206149c2de85e7244d306e00d8a9281df16f42e1850481070f842bb857d244d00ce16184f1010600cc0774c1982c62e541ae4c118a322a6a257c4af21c6495c81744af982212bc1a7911a982340ec1a590549207149c2824713801e4e52257c34d069243f2208c5430a9a2bdc607854d0a862bdc257841112062a6c3894c0f88522a6c2334c0d802a4a5a605c6490d7e4ccc2df8a42892b147c24a4437886e0fe42728e1a981311041f04af7890a2bda36fc48b09021b7c4bd4c0791aa0f82602c723194d300e24884411803003c60a44c9899205d25ffc6bf0fc92ff63268a1c97f7099c69548ab9c2a155428688ab08f52fe63608a1c8b77195c66085510b76141a345c05d0b4223b212dc68b041e096a386c70d25d52fde13b916c97eb2e4c6458be297e71dec14f86a2897b12f45784a9b8b362a6a5f8c48b09020f825f5d17317d32fa41a7834b20712fa66ac902c97cf43cc6ab90f097cb43847ef827d216d2f8e103866697c33bac756827d1dbd2f7e078900e97bb43845edc0f120592e8620c841d0aae2e82118c00104612f6613e8b9297af084c10a835e97ab094c3fc8c46864f34a465786f08047)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac05d806b058203b4311814109d2155453f866081db01ac2f680a3031e046c0d383c7078a0b043118003037608ac0768042831f01ac16086230146000c0a0862509d613a40218555031e0cac91183c709f1063e94e8660828301ac2f682c107c903fe2a583108177287c08e40a380d618f405d85f525f24a2405180ff09d21a7205dc0bb014701ac25880a3077102ee0d2806b037e0d74160863f0006001422380bb02820ecc4c889650356175c1cb818f1f4e3eb40c88d770b16144c04f89f103d603fc3118fa509a2261c215883c831f02ec0df835d028201ac4a0809f09d603fa0a0c06b088e069424d863f037e27c429a8141206240dc33591650aaa12bc81a8bc11601050603581a50176063c07f84e50592111c033834b068205044b7893b16ce25a20c7c09f00d505061a5827d1f5902ee0d2806b093618fc00181bd037e18f413b8d8722a61a640a081eb095e0b2405d80ff0bda048c17e814902f2320c52b841f0e2a011443189ff00962faa05dc2c900d61a5434c844709d613941598909135225144d789ab031e0e3405d42c980ce06f40df934305550ace0df846f0c72000c03584e707fa2fac27584d1095e1a5434c82770936019c15982c905ae0e240918535081e266c8b881f9008a27fc686899f1286268448389a70ea202ee2eb80ba859324fc4c28983190606ac1c685d70efe1d342d4842311b10ace035827709360bf42128c8283d7131c25a80fe831f019c31f81bb037e0d2c3a687432016273428486e50bc225f20a0c1bf06ba01ac0028003076605044c484e5013e03fa0a0c1bf06ba01ac34c8999073606ac34a8993088e26442d484dd031e0504482418f8d3226640df81bd22a6361c275887b02f203fc4c3897f0bda2afc4c74141837e0d74035869513261a644cc839b034a0acc0df835d00d6111c4c885d7031e1fa445a8b8e81ff0b0431e83e1099e15e42c1841a8147179c2d5409f8c7e490a035c471013e028c03582c901fe07ac29d8a55128e050407c893281ff0b2403580ff037e40dc0dd900b00ce0d7431f8a550bc225dc3728a51065d17861738529206503fe164809f00d611c4033834b1376295407f852912ee0b9c82f42c9837e027c16484af0146019c2f0867706963eb4252905a8cef3e7c25290308bc306fc1a4834d220612947ee42c980d618f4984406b80ce03c403580a3013e019c0df863d0bc20d2c7d682c920b51786051809f037e18f47cf90310593129492884ae80d70b0405185a303d626c404f80670c7e06f40dd81bf0c7a142428582c9135a40dc7d6902904fa25ac8a985e10d3601ac0ff89508bc30b0405185a30c7e142c29ec555192d0b2600180050e9a1d0c4db89b50e221b944f082c912ed07ae4d8809f08e2053c29e894681470014236846908e218f40518ac70b5617a42f584090245028e002848108d1027e2388005013e11a405184810b55028e04f800508da07ac05145ab858218fc31583e083d7001404f846d08d211c431e85ab0d3607ac2778ac68b5718fc2f4862b17e107ae002809f08da379c0f5409f858219dc04f85a3010e17a42d581eb83d6048a2d5c09f0582168c051c5e912b1027e00281bf06ba000c33b83b3131611c416086ff0af2027c2f783e10bc2259405182c10af20f840018639037a06ec31e869f0b5613bc279894b10ea205c1fe84190ece261a2f0c5ef22a61a4c64b83ad13261c1444486d51329027e23881bf06ba262c00280030cee0ecc2f0863d133225641cd915303d61a6c4bf844b11ea1fac04f444b837e0d744c8863f0ee647dc39b86f30df2265c4ca872f0a11027e8a981bf06ba299404f890510f6112c47e8dbc8dff18fc28546d58cba252a33bc53b08e214f631f81150a1511c631e847109f713ec351453b858217ac2d144fb837a06fc31e8a8314d511c697c8461823a1c4408d44098d4607ae0de81bf0c7a361c8a989cb0d3506960788066810f0b0470340678582001431e81a508e2019c13b808703d611a434f86a309de17a41f2c7af07c107ae0438471034a00142f38a291091021e04382c1034a07ac53884b283d7021c23882c100ce09dc0f581a5000a11a406384f114e507ae0028a5a810f069423881eb08c2019c2f2808709f609dc31f8639037618f434f86a309de2b1c553877b07860f1451d82fb0cee1b9a0f5c1a508e20b042f28a77000a4e72043c0050aee182416085e50aee0f8413b863d08c213bc34f406783d600140d2806708d21b7c2a381ea80cf06fc1ae808708e207ac16085e509f6263431f86390006019c29a8965034a06f424d8a290d32188c25889891332261c1f08aa707ca150c2bb90b722164444617899483d711c40d282c10c7e10240f585e7096231241f041eb88e2102440881a5000a11a40f584ed090e1b520f5c087037e0d744c58005034a11a44c78471081220440f5863f130e101481d90e31712203455b850708de14342be83ed221611fc54d4409837e0d74043896508e2069431f8005132a10242f486990d2611a44c985070dfe11ee32d8986881306fc1ae8087131e07ac31f863d0e2a205482090e9171220248ac81bd217e06ec05f9088810f021c204853b000a0694234847b0c2a185c31e841d03d6292439e86770c7a10740df835d0a7a0cba39ec487088914f60df84af0dee1ce429e89be8def) (ReplayFast.packedGroup 6 0x50c064853508d602da043c09f129e001423489510072185400f80670c7e18e40df863d01c20d34818845312aa021c3e685e90d36141c50e917a81c3019c0df80f1206d027e4a7800508d2254401c85cf003e01ac04d806706820d241a5905b08a62554043853b0bd224e44ad8c410f3e1dba01cc0d501be007c03382c1000a00e40ff895101c204a41a4834b013e11a44a785a302be416a094c0e101aa037c0ff80670072254400f82c1000a06fc094834d013e11a44a785a32206057e229895481c3037c06a81ff0072020c035829d003e000c31c81bf0c7a10644a684af084a10b45628beb01c202da04fc2c109da027a094c0d501be07fc041827700ce06fc81b86bb0ffa04a40df903701be03540ff8039003e00143a8866b12aa40c423486e30c5104a606f80d503fe00e4041806b053a007c0018639037e18f420c894d095e10946c88ac517d6038645189d081ab007c03381bb037e4c641dd89ac816f007c03381bf15964e4c75f4039810601ac14581bd0376088c195833702420b0405b83e1037a020c035828b0376088c1958a350aea236c06a8038816f06f4041806b051606ec1118337065628d40fc827701be007c00181bf0f0e0384257804303ca048420f8df91001027e37183e0810718f4041869f00d60b0431f809f016e01ac16084b30c7e2d4403582c10a3a12ca05bc44713e214242b987c2810701ac1608083016e0f840948a7082830dfc512412980d60b0404180b714ed037e00f8067037e0aac1a482c8816f01ac00280ed013e032a05ac1210e52280a041c00509d2301a00fc06b058218fc00f80b701061ddc3bc80b511160f842a58a3302bd02d600f80830ef21ddc0df835d016e01ac160863f000a1a64349828b132602d40af8ab501be28cc1f08a7b1296197c4c384ed08d214ec28540df837e0d740418699131602d44c785d9003e1ddc31f80b70ef2057c4bf806b01360b04001800507660e4c0c987e910e2037c4c385810a060f8205ac1bf06ba020c34c86931326007c3bb806b058200143828995016a03144ab847a816b2714041c1bf06ba02dc4bf801f0de601ac31f8003000a18f44cc871f0e2e1dfc0418395156a2594145829d06be0d8409480b5022a030448281d513161a6c8fc88791296288418c88f7055e2dc2094c1bf06ba26640418965016e18fc00f863d0e2e1c7c2bb897f072a1bcc035809b0582000c00283b31216178c05c91f7131623d43f58cb6816f007c0df835d000600140dd812913321c44383898f132a050408981d5061602dc34989930cba20d44a540b78ac6007c3bb86f300d6026c0df835d0582222c1f080b71316063c3718986831f176420280df1102150205bc1af0f06007c379806b037e0d742628691016e111c4c989051322138c32d88e5130e15ec4c64141837e0d7400f812913321c1c4ca871100d61ddc1608141023a063c44585f8831f01ac0df835d000a1a6434980c5132623f436a4141800a06fc1ae80030766007c09489990e0e2654388898f00d6026c189832d065607544a58141072e2594349865d132505062ee819310861f9a094c01f0de601ac04d81bf06ba18fc00180050c7a1db4094871502320ecc2f18140825301ac0df835d003e1bcc04d8003000a1c244c785db0252068c1d9814187364d12094c76d00d60b0431f80050c7a142c28385a30afa12cc234836d1535020e3b6801f00d60b0400181bb0c7a09dc44586a3099a0f840418ab50b0a28c2041c06b058213341f0801f0c7e18f42a28714803f01ac0df835d0c7e18f400f83af02521a8c262808312fe04644f84083837e0d7400f83af133218f409486a300d6131422389910baa259405b8905054a06c4160918b11160f842ae83990d3a1dfc03381bd0376020c18182ff03c247dc4a588f111ee21e416288d116e2265439382e504460cc44b94083837e0d7400f83af133218f409486a300d6131422389910baa259405b8905054a222c8c5809b0582207c37c8083132904a60df835d003e01ac060898b016a241426c809b000600140948935140624040ea8ab5129626541578744825306fc1ae801f00d603044c583af1332026c160897f025205041f08d6b130e151c4c78227237a037a0a0c1bf06ba007c1d78999072a01ac060898b016a241426c81b10bbe18f434d877f0136001427984ef130e11a44c4853b132216a42558abf0ade263c08a891c8253007c076c1a300d5007e0df835d003e26640768c970bde295a076c1bf06ba007c4cc800500060ecc03582c112ca032c0618873098a133434885ff088e4bac3bd89930aba26441e283c7054e175c0df835d12fe25941cb806b0136019c00180050376064c3f387e90f9e207414082ff03c2252c47e822b148e075200fc005037e0d7403582c10eda03b400f80cb10e613341f08129131e04742c2881482530b0403584cd14ed007e00281bf06ba000c1d9806b013606f4076814112fe29943f387cf0fd60e6c3bf81ab03760e9452b828b062213e408b83cd156a0ca44a581d5132a25cc2b881291516333400f895d125a24140428274828300140df835d00060ecc1cd85e30eda01ac04d82c10c7a1bf437c8a65131e26543f58577156a23d43e883e10bca112a076c005037e0d7400183b30736178c035809b268902ee0de8dae81471aec5b5406b8146)) (q (ReplayFast.packedGroup 6 0x247c051806b0aee15f400f800502de2ad400181bb0169028e035801f0582000c06f81570bd6028a06fc2c100d604742f28a88813b066400f4085837606fc1c18085042101ae022801f0c7e000c31c81bb00d602740ab80df0dce043c6c5878a81bf007c035809d02ae212c08e40d1807a007c07492711571027601e801f010e00140b7809d075e17dc16083e10a9618fc0dd804500d618e43748003117e1e2c0bd817d08da14ac24c8332813b007c04383df007a18f427d4087803e01ac0be81bf02aa0d5c1ce811a80d7007c1608003021202741f0809f010e24bc0cf806a813f007c0029398813b000c28e810a808b007c1608003000a011404e80df01c203441f0877b013e059c07681090dca042a076c63f0c7a15e4089871a813f0b0404e80e101a20f8409882c1013a038406883e1070e1dac29680450582027407080d107c21dec1c3876b0aba18fc31c86ed0a961bcc01e801f0c7e18f438d832906be280408e86ab0d3e21a404f40d18bee17a406840e1807a007c160863d01c203b42f883e10af2065427d40ed81da038400f82c1033228541f040ed81c20274022801f058203fc1e680ed0ed6066428d83e081ff18fc0de863d0622046438a40ed858218fc31c83cd06521bb43b540e1813a037c022801f058218fc31c81bd000a059c1c3876b01da0f8407083bd0dda040419480fe8203297c070c63f0c7a0382076c09d01a2011431f863d0bca038638a80bb0245037e0df8a4481a3007c00281bf02d205bc1c38356813b007c160800501be038404e83e1023a17940b7839d14cd027607080df013a15cc08e409d81c2037c1e383c5008a00f400f8003037a06ec6ce80ed0b0e04040758043044223fc0a083ad0e22027439880d0828300f431e811b02530e943514101803e038401e829d157103b62ba811c81c3065c00f40df803e065c16083c30ed6011416085f9078e007c31f8639000a035437680f902ce05a42f2839d0245035600f800501ee059c0b4848d0d91030600f8199037a00140df835706221b240b74045808a030401282c10b0a0f8401e8b1681830cec022c0450dba06ec0808a3a816f00f400f8005033a0312035c5e5023901160dd8101003e0b0400180050ed60e1c1bd816702da17ac47083e0807b01ac0018045007a06ec4d1886d008a0304035803d0582000c051ca1b07c1011616080450bda00f42bb83e1016e01ac00182c1008a17b401e857707c206ec087810110d90116035803d156a007c1608003000a06ec08e81210332055c5018045265228c41f04045807a2ad4022806b003e04740908a030e0e0664500863d0836133c274827e808b00f41608623008a2af2035c03d0b0a007c16080030c7200140df80d50bda04541f084e909ca13ac035809102ce21b4342837b014501ae01e82c10b0a03542f683e109ca13a431c81bb037e18f40358c8f06761c1434e406b82f6007a022c04500d60de406040d581aa24f2060c01f000a030206ac03d0b0a007c160800501f202dc1f080c18332179c0b440b789ca13a401e863910da1b74614406b803e06fc0cc804502460e741ab403d80d6151c035803d003e18fc31e841b016e28046448df4816f04c4035408393f205ba035c03d003e0b04035819907c213a42758a590cc20cdc01e82c1003e01ac0cc80b680d700f41608083007201141f084e900d61982041c03d0582020c02280b787c213a4330803d103628d2041c2c1010617b41f084e909ca13ac05b40b9878e0f3c1ab40b78c7a007c0df80b706f205741ab82bb07461a7205bc003000a06fc0488aed06ee028e49b83c706ad020e160863f037e18f4091839d0ec20d5c38a837b10da17fa01ec01f058218fc31e862309ce00f42ff83e10e2a06643e28044807b0b04311801f0c7e18f42ae85830af635ac500811d032e020c19584f9007a1bcc38a8691013f1dd4510801f000606ec085878b02ae1b0c051879d1246249c4928921013e23e2051c775137a26e44e389c3121a027e27188e48107007c16086230b0604740cb8d6b0af6157431f8003037a06ec31e808306520c4437987150d22050417d810b0d86055c489853f0f3a28e2043c1bf06ea0d5a041c583139101ae27588da80cf0d2c0514045803e00142f385f502dd00e60df87a4803f020c03580390182126c13b80df003e0b040df8045083e188c091811d05fa160c64184b7095d01160358083007202e424d80d504ee037c00f8003037e167c25780670a6a266c0fc81fd008a02da033c06b010600e405c80c10d320b0431f80050c7a047452b87150b0a242a01cc083003e000c0df863d0072019c20c84af010e0e9404f80e10ab2045c27c8047085a02da070c00500d600e40d180c5010e06fc00f863d00ce106425780d501be047419688fd158a07f46de80b6813f01ac043803903460bf40df801f0c7a019c20c84af0b9e020c13b80df0136250c4ce8143071a064c29a87eb14ae23d4379877723f21bda043c03900d6068c2a7812280cf035406f81ff0072020c03580050376019c0438ab30346353a043c06701060adc0438a670071021e19b837c80cf00e406f801f00d6026c033895101da24e41c6808705fa0c0c65b87eb024623d42f791f912b5021e002806b007203b406280cd010e107c30a80d5010609dc06f801f058206fc31e8ba1095e) (q (ReplayFast.packedGroup 6 0x416408a8535013e1194827416d81da1afc325816d208e006c4ee416d81da02ec0b682171a4505b6076864b0d7e027c8279059022a14d47638cd510a2215c8be88c9207a1ae438187210e7e143417c86ec81db155480980bb0a6a027c827905901da411c0b690570e462e1c763800f207a180450e85270c761bea0b6c0ed208e404c05d8535013e413c35f852505d619240b587131d8d05ae5c38cd9170503b682c81150a6a027c82780ed08ca415a076c0ed03f205b2076d0590a6a404c0768ec7013e413c294800b02d634920b6d0590a6a404c0768ec7013e2dda0b5c2df243103b604f904f170e1c8c82b86bf01d9050600c8188822b02ec17e81150282057e10b815e8283045405d8535013e413c763814120ae36642168851111a05ac82c86c10cae4aea0b5c2fd246e07e40afc65303e9050608a80030176194c51b4115822a411c17e81410176194c04f904f0a6a404c81e905705ce2e0c76380bb001e33c4293812d0f15050e29387ba8283045447d9046822b404c81e8535013e413c1f184250aaa416408a905705ce151c5c18ec71922046691b93250391045681e86010d7e1ccc05d40b98d7e4ccc05c85088203000c32040ed884a2e1c5c192670e420b7c28686430dd9038635c8d18817714d481180e1207a04048238115202603b482b80bb013e413c5a088cb22de149c0b5840c81db040482385352046038481e81152026193404f904f01da27ba08ac09f209e07fc58a841f0032149c30083fe8203038404f904f204614d4212936d162a404c0fc8d2320ae119405d40ed801a006c76390470866334a070d023207a0c0c05dc55520b1027e04f904701da19642a988cd11d64a1c520841f207a415c05d9013076a07e40808d2901c1040632c86d320b619b48188a69092620a205dcec71532083c3f88895246e02ea076c09f208e03b431a80ff8c762872076c09f208e408c2a992871d8e290482b903d0176355c20f8c1e81bb15442a685430c921494605843707c1027e1f180dd013e19642a988cd0912246497d861d0c2a15ec913409f81ba408c2a980ed0caa416430c9057207a04ac04f40f9a702308a076c61920ae106c20f80ed20b238546e88cc081db40f4379830313c6027e04f8ec681d31afc6ee87d881c7148c3f140dda02640f406e86590caa408c2a990590c32415c173834681bb037481e40e1816e416206ed0130aa6037499783e301bf3a3c14c8c39034e1b5a06ed0230aa6000c0ff861920ae0b9c0e487f11a96106c44a841f0cd2190439186c120b1035639f8c451725034636286688183154c6f140bb942e416205cc5bf0b4502de36085ba816b154c5aa40a38a1a1624616409f9a96154c48c929b13ee0e9c188809d85e24b6a04bc6012019021e0018adc810b126c5fa406b88863022022c0032655010e0f38425168900f62728e0c8077189c0b18b948073038c10c8040803f001c001c0390d52000a002c34b1939000e01e801f0c7206f40df863d0d361a7c1d6803b000606544484003807a00e430b863d0d361a7c002801f000606f40dd81bf09da13c458680431a5e0114090847d0cc100ee230800580760014022c0390c2e00f431e869b0a7a1a7a002c00500771aa401c40058076048c01e863d003e18fc0de8005037e1a7c022928b010e059c07c8506808b18f401e869f0072007c31c81bb037e2c3427880dd191d00ee01c8113022a00ec35680450c7e18f438d861910c500ee01e863d003e065c0ca8039037a06fc14f86a90d3d00e601e863d007600e400f82c1000a021403583e1013a048c0b785e9081101ae098806a810b01ac16085f9010e025c01d8085117e01ac001809d024603543178110812f00ec01e863d007201ac00f82c1037a00140df857f07c203e404e809f02d2048c04385e925161a8a042c06b058202141e383cf07aa03042fc4085807600e401e863d010a295c09186a3075202ea042c03d003e06f40df863d0332065c5f94045807a18f434f869b075e295a01dc06b007a007c16080050c7a15e41f085f10bca17bc0b782bb0d4500e6035803d003e0b0400280390af20f842f885e515720aec0b7403980d600f400f82c10006001431e841d0072160c1f0819d016e2ae401d82b907ea310c52b88bf02f20354557817b02220ddc61d8096807301ac022803d003e0b04002803901462ad42c283e10b9e027c0ce80b702de2ae447e85e914ae00f400f8ab9010a026c31f863d0de61c7c0bc836106fe037c3c080e901da02e44a189a7130e1ce42b540a3807201ac01e801f058218fc002863d01461c6c38a832d07be06545898b0d0bd2059c0bc83e1030204d406840a3807a007c00280a3016a066c06540b581460e9405a40a380d602d41968a03017500e601c803d0c7a01ac00f82c10c7e06545898a5705761c542f485f88073021c01c809b00d6011401e801f027a0b040df858507c2173c051819d10f22ae41cf8693167a0d5c1b08377016a1d8437980df0f0203a407680b912ea250c4d3894d01c2257a076c03d003e04f44db894712ee2544070896081d3007c09e8949138225e44b1895301c306ac0c6839b063a0aa46f540df807a26d44d289bf017315840c740b59886007a043c1bf017101ae043806a814700f400f80050c7a06740628ab9057617a4716406b803e0014051816f0582) (ReplayFast.packedGroup 6 0x6ee21281ba8347414481d8d43034506b640087fb22de2adc8d181ad034501d613a9027201201d400390290cd61adc15c9021043e3af400782af204a407417380bd0a1a2e5c609846f092646740358589056f153c282421fa04e0adc8128649043d0ae606e9025056e0f2475e42b7800e409c8148ba50ff22a6480e42b38cc6467429a85891205087e00390290cd60adc10f8a4084eb001c159906104ea405a159c2b300ea0aec00382c90572006429382c10cd6084c766864518260aac24982d7825a34b2160c2b9032e34348ac8b2f0006006417e8303207e3b040ff8d29031228fc52e841f05810ae60cb82b905ae19ac1818d0d0ec640ea16bc197057219ac0c842c9981e154c60e9250858317c448842bb855e01d215cc1fd2086417c18182e70e750ade29283f714820fe42f293a08567406435b80070cd601d48068303055e405439186f11a1a2aac29a88950eda12ec60f8c1d083e1c92157c5251482290c6058e068557125c24a826b10b2096434440dd81ba29020d7c0030c8a190203ac0752096407c82686b7000e19ac80781ff035d0a7e001875f053e28fa03fc00300fd0a7e096929902e501d6003807520c2405c81382758cd606940eac8c32081069635d904080eb001c0ea81a5205219ac35b8d0d22e201d48108425231e360423a8f9d23be3cd203acba50ff2402480e82750d7e409454c82e71d7a01d40e442758c020f62113c0031a9206f479a41a583aa089c003827505fa001c0d2829f0cd62cbc82a8801084a2cb20d2c29f0cd607fc8218bc50aa61afc20d905f083e069214fc29f05fa1e12153c05105150a962868b7484eb0bf480c866b0d6e2e9468691d322e209d4808842503d239dc6c0827709363e6c3518057075e032a13acba523a60bf46118ebb0d6e19ac68688c5112a030417e86bf202a2a5c03ac55300e9089e0ea8227000e0a7414f82750cd641548218303068e4db417385350c32417a14fc6af105a065a14ed2510aa612d420d929b1ad6113a113c00720321adc3358d0d22e22e948e9900d0606321475d8227202236840f48e770a6a09dc24d8c4f02450676001819c8517000c51f42198d7e0f620eac003000e084c0ea90092052406c35b8d0d1a26225c8b887a30ff20864810842515ea463c6c0847508e63e7479a8d491d7a075e5d4875b041e00b60eb802c84331adc10c428188661d6c107822185be4eba0eac1d50442000c17e82810d5e1f940cb428184261e12110c00303aa0bf4109901920161adc5d28ab1112e474c7cd917d18463aec6a48f3308ea4ab48c783e9093639fc80841d583aa084c11081eb04eb34348ac827504ff225481d81ff0ee1088611086af018108861109037174a474c815827586062cba0eac0030426406435b8d0d112e45f40ea90111cee12943b18f9b1d763524799822b88ea343a0eacba523a607546118ebb044f154c94d42218426086210fc535083e198a10cc633231a49442a9849b08362d2c20f8589256e143461642138cd619bc81b4211887a0b720f5c6b9258103a62a980e883ab0c0c80641bf88ea1c3a0dec475236506ee6d682e70fee46b20d7cd45060640e20d2c2e70231068e8288b112075067e2128118833b3e847608d491e71066e1738b8c832f1ae4358903e83270c0c6a2419183fa35120c7c645051e194c5548b6d06460a0c542418180020144096860f0212043c948824482db046c9708120822b0be467685330dd503b609081f916b102ee32b93a8813f07243f887f5234645c444a88c5113e138203fca3f02e636f403f82c314f901fe0018a3f00164a6c52e85571221001e003811501da045403f8007207a027c81186570c020ad204fc09f209e411c03f80070d8202ec70a850d25362d0c17e81f9008501fe003807f01f3000c32b86c108b2190203fc007022a3b1c03f80ed8c9a2fe203fd023208e000c0038e150a1a027c82784270d820fac4239159112a0c948fd4007822a01fc00680ed0c9a060400340ed822a01fc006809f000e085c01b8b42800f000c08a807f001a001c05d929b13ee0e9c18882f10c1e087a03fc07f022a027c05d852725d2307c0b68bc280ff4164763904700fe027c224809f209e109c81e81150176005c30c905701da143465e890f03f20b7c30081da81db02ec30c90570e46045400b85070a0a18dc01b816d03522ed41098e0317720bd414c835e80ff411c7639059207a02ec811830301da03e482b850d00fd05b630e8615244d03b604f904f1d8e10b407689e2822b000c05d81150d82141c286903d2026027c82786190a4e415c82382e7163e408c32b86010c81045608a904711f605b405d818882db404c81e9059022a411c47d905705ce027c8278ec7041e1d6c2168c04822b416481e8115202602ec04f904f07c6063c212816d20ae0b9c08c81f925360c240058b29025a14743c5418fa07a41648098ec702da415c0c6c2e707cd0626096929b0a4e050208ad013207a41648118115060605b482b82e701761cec03ac1f90083000c00589f7025a28fc94d83a70082340c18880af02120f5403a91a882f317ac4fb416d8176186208acec701da40f405d861920ae0b9c43540ed860640f205dc55501da045405d8535013e413c82c816d20ae05e4823864d00362d04465916f1b323b1c0c0c217006e28720bcc16d20ae)))) (q (q (ReplayFast.packedGroup 6 0x154c4fb414b84fa05448e680ad029605348ed41518cde2024430815123c504fe0a5813f15f905460a88b4a885710b41039254881312f481743fd80320aea1fcc1fd25550fde12981fd1d020b421fad30110a10226262808904650f9e1458ed687cb081c55643df884e32821e4c18b13ed0f161458eb6877b159401543bb80b20a2a1dcc05f086905ce0b9828a876b109c6508aee876707f46e7842719fd0eb60788fd0875304d4180434580220d121d3d26321f509fe3e986a0844f07e470e41eb8a3e2a520ebc25307e1075602b8295048d065e17e87b48327413435d9038831f01d4327800700ea064c0cb863b0c6a063a0cbc1d503a2065a0eac66b0ca640a20cbc22706f9064e0cb80750c7618d400383a7143a07440c990610cd607520c9c1d103fe075c82690390cd6064a0ebc1d103fe18ec13f8303118619ac82a84250086492458a41d1a5c607ac35d9060832f01d40eb83a72022406480b800700ea18ec31a81d10d6e19ac73b8b011a1a12948b78ab70ec63e6c0cb8ebb05fe3cca1d3c65100e9063e329818e874701449cb427f83fe410481d827f084a1fc44238d0d07d2071c22a831a873f154c30c439ba02a04ac1458eba872f0b4c16c8b8c86fb194c3289020855f19bc319916f112e22343d0820f085a00ac70e8d811b65089e212863b0c662bd48b7850d1b02141c29a8d990ca63af41138f9c83af194c80441d1943a403a0cbc47503a1063e50e901e813f1ae41818ab080eb01d40eb919b013d02e63fc8a98813f01d405c8007055e065c04f839b20c1027e0eb807501720e8c003818f072e0abc1cf819706fa19ac6ea8dd920aa417c65982e703f2027c29a8188874701d40eb8283851e0a64720923505062ef4590439f832e40641cdc66b06f9063e0eb80b900ea001c0c79043208240ec971866b1a1a459c8b891bf14563e842528d81240e0cd420f846f18023b021b0c7ef1179063e0eb80b900ea063c72241d783ae0d8482090610d76001c10980b900ea0df415780b886c30d8403a8007042602e40f5837d80320df4293863724ee1bec23783998b22240a1cbc2c901710e361078d2886ff1c8c107866886fb00642938ace851b14d410cca271991065e0cb82e1208102e605c81d781f201d20d2c7990816143442a819d8a1246fc6ef40df8c020cea05cc0b92096037c0ce81a520c106760039053084a41843358633231e45bc23a8d811e860ca47d540df80ea001c830901720821aec06f837f072e40d206fc2e720ba1afc3218529056218641be9332817301d4003838d01be413433586b70c6645bc0ce9045207202e40eb828d05ce3e8c05e84a5115a14344ec40b9a072001c3358d130f2a1fe45f4902d047209dc0f981f903920b9c82486bf0171067635b866b033a40e20ebd049241208620cec0c10aa6494435f849b2092465c39182e70b1224ac69e40df800e01d41c680df033a075c33590551a3a28ac79f81bf1f59075e00381eb0c6645bc0eb8d130ff20e6c35f828d073210948c78d8108ea1d7c790439987324142146c28d00ae4bfc91c862c873718cc8b7839503af40ec212918f1b0211d47d08dd71e710676003807503d6084c44e88271a261fe4319916f112e06741ca86370d7e075c1cd872305ce173465181c90eb209340fc868903ea11bc17e918f095e0b721cdcd130f2a18cc8b79051206610948c78bd5069607146c0846f1e8208dc13b8fa9049a07cc17f8adf0d09075e109903720aa417c5ea8425175236040d640b98a52190c283854f0171067668987f90c661e9c8b78897205640ec5ea842515ea463c6c0847303ae06721ccc2e7161232ca1cbc553265e159c36b40df80ea154c99780de871b403c80c866b0d6e18cc8b7839720220e34212839920160a34450805725fe2b6a1ccc66b201a2e943ca81c504ee07cc0fc8d2917fe40521cbc6b70cd634344628895174a1e541cb900b17fe32cc722901503f22eaa1cbd00d0cd6071413b924d03e6030417e81f90d7e0c9c80a43958c020402068c20f0fee229c068875a872711d45d9438da022360c7cd4387894a373a1bfc66b06960dfc17e82dd104220948d1916b03922f2c0e2437f8cd607d492681f904ee07248db81c486fb16fc985436197fe01d61b08097201201d480f8007205219ac3608319204a1acc1a69021084a34348b88d811f3a1094686889715ea089c44a91a319290dde24b92a486db2cc454c4097812e0d864f6807486bb0bac1abc00f003d06b67d681ad1d99025e03a8007012e403c82686c10cd607fc81c86bb1a8a0bf470a85550a16311c38f42cd86ae0b3482f43578d661ad482141bb8c024e320d6c2ff1e89068e35d86b520bd025e0d68075000e1b049c183d9069a025c0dd866b03461acc166c6bb207d06ee82f9043037641520d1c1a30c6606f46d68b7f198a27fa0d6c07506ae0d3400382130d820cec19781a303fe06b421281e71b5a1fdc4538633235a19a416686c5207d0d5e04b833a869b1b040604003800634221a4c00318190d1600192968683000c587433b8006208a199c0031aa50cbe00187e48653000c61f432580062f32191c00310b902ce00180b2863b000c939431980060d12185c00323f50bfe0018d4885df000c17742e580064a32160c00311dd0aee001924e8573000c66b42758006496210fc0030ef9) (q (ReplayFast.packedGroup 6 0x2865788853265e0282208c07f0ca203a486a80b7069619b4656916b046e09342a98d4b10a6107c69481f9248108c605b86510aa6055e6a5841b10a5037635c80dc8183030400340ef942e3ffa05bc0b701de03fc05b411d8d6a0db2077c439082210a4077863b22ca304428340ef883a08c4231801e81bb1ac488e40c181e242ea05bc0b70aa630e4060811d06010306328855310a64cbc2c18a170ae2113a05bc07f097a03748428651016e447c07788d721ca154c42980c101d2107c89086af223a19b4694820f1a263bf45ea93671eed03be03f84bd01ba02dc88f8651031e030407491210d5e447428990e5069e19b45fb80ee81bb177c06e811d8aa6285c32880e910a62bc43038a691ad64c342c18d510a8a340c0ab810c81bb177c2a9865101d2030442984bd01ba4bec6b5930d0612160c616811d02ae087c086872b05f510fe336843e81bb194406e45df897a138a2eed01b043e3d522edc66d064d17562d082b08b9b03c47d645bf8a6a1412265c66d099516ee078904a8b7303c482645ab80b6138a2cfc0f1210905366a589190aa605342d5929a8ae3154c0a6929b0c324ed4020452d8d7e14a42964039a2ba00e204bc097261d028661c80a08a47076c47381dc82b344d4359913881ff352c07f852280ff19441a6807e8143191c2cf815906021a542c18571007e113a03fc65100fe0284228852303be154c3288017053a15142d5ca3d2599167e02d92f302b3099c1c081591a0915c613393a501610e7e337866b21e9028e337866b20fd025e35c86bb200d01fe1cf8651069a01fc29580a108a2148c04b908b0ae2420204bc52b0e32107c0ff80970cd6449c89292371152474c908829c812f1c6420f8897014622348889237221d01fe05084510a461c6420f85530a56077c228859f0b5601fc33590a71aae3b6c078809680ff154c0ef8d130146474c849926300fe096a2d5d0a50ae242422cfc59f05ce2e3417e829c812f037404b459f8e32107c29588c30cde19ac89b914d220e07fc93188010ebe2adc9738f968b2f439c35990ea8aff421c359908a8acf1aec35a90048a57274c2b5428986be0a244f942c98592436c35b90dc85931acc35890de822741c435b906e8143028432c84510226494429585670aa60b242a245678bea0a640d3452b8cb214ac05b80e90ad6154c61c925109364cbc30383e1113235422add1110a9b1adc889452b91ae15ca089c0a108a214ac32c87190aa603c430084510226063c15a92fb0c2a160c18041138cb21c642a986010226106e15a841a887f03bc13b87008227114432c925101d2154c99780c10a8a087c303829d022612645348309261a35440ab810d05f74c6c17d441ba5f6160c6b5930d023a30b40b088ce864f0d2c6c940ef8cb207dc0f982fd03f20c9a050ca170142430497886510cd61c64928849b0146465c85b858f01de407206ec607083a106c21f8a688143194405080dd0c02006c2a9871924a2186c48140dd81e2028406e866b0b0a40a421dc01715250376928849b0aa6152c0519197203e16243038d5114d102e673781f90d4a4a12050ca1708a202e42ad90c125e242fc335889723462234328864520ca037421d90bd1dbe1c8c575875b0cd20b7c20f919f183e1f7c6e980190b96153424880a08ab7114430080f1031e03fc2b340b98172430497890b70cd6194405140b98ca203a42bf90672192432c863866b174a154c05c855a8aff1144078818f0a9615fc02d80a30b0b19bc33590b48aff1144078818f0a961c64928841f093615fc86f866b043e22947b0457f814619ac83890dd05ce1c8c1458d111dd115f635c86b5200515de35f882c8ae719bc33590ea8ae319ac05145138aa6144a2b7c66f1ded15ae2b586b30d62449a2b5d1230d6e4492051c633156e1c64928841f09360fac051919680ef01dc5e3456781de1c622b2c6b90d6a436a2b1c6bb0d6a43722adcee1218e01fe03f8041083e07e4694455988ea455a2a8c49b1701152e35c86bb21bd150623a8540831318640c4453b89a6292a1c7c38f0a75151699786d6855718dc15544c3890e130a1c2c487070914c60278ad086e70cdc29841c586e616e201cc66d0389002600480388a87121446a42bd86620af22a0c66b0f7914fe88e86bd223d14f6336875686730ce443744f5802e13d229dc5d519c914b632588f28a571964291c553083603bc164452180b60d02289cc390ca2106c46b8cb3050600fc180450381e2430227dc6bb268113e66638475043e3d22077c55301de303a278c34b04a624c2277c21f1f2d139e2cb852089cb19bc5e944cb97aa344a1dec20708662e4c1de8be2806b194456684cb0e6a015c14a869f018e091c279803501024ce2271c0f1031d13867b982ff1df113763b18efc89a33dd417f8efa899f01541ab44c783fe3872081c2bb02060c9225dc1fd096f234c46044b58a6a0bf462144ab9a1a237c8b6431f849a0c7a24ad1592346156a246c057068111668b78ab708b23352244c3f322de373a23ec2df275e200223dc49b1b9d11c60788ef888bb14d420f845c88d7107c95c810e88cb1554896445d9b7a117494d4461a2de0fca22cc535248e327a225d0e70cd21c8c87444478c8a287221ec0f11df904fe09f8ad9028a2cd221bc4751985088e11191a882a30f3c6c785c6829b) (ReplayFast.packedGroup 6 0x94c8dc437d831a077c0788dab06f91b9635f8e4d145d06361a2818c8dbb1684372888689e319b4278418d80fe1b740c680f10dc63cf4373c5a100ba11b4372cd51098218b2371c66d0d760c9a0c6c0f120aa168402e834105161eac158912f1e2a45140c691428dbb01fc36b80f1205e168402e87ab06820ac425f90fb21da43e40c68eee8daf017c50c45838b061132369c4cb1e511b266b98643091d1af603f90828cab29a457045f381e24042239c2f71acd00260968839001102961e785c680db029435e806c81d319bc32b86c1086e2f54286886701d21422202c6550a110b0e998802c855b194c0d7429b8c7606f2016ca2b0059067e88d86b7223100b6369802d17fe15aa016c19f08a21b4c10d807f005a420c871829b09a21b2470e429b80fe420c1078e1d06523dd2016c19f08a21b4c10d84050536194c9688bcf055a0bf40fc818f005a0bfc319918d058643ac8748b8109361a8c5ff876d1556439a161c2c3069e2274689863311ba1e548c6829c858738747be402d833e1144156818f0da62f3c0fc86530536101410d807f1c820b142f982c321d643a477590e1160229b457a889703da2ea46b484730f4e00b2161cbcf0536194c72082c3033e1144156818f03f21b4c10d86d70b1e0d3c64982530dba2e2c8cc46dd855e3a6a2f9d2d10ca60a6c0d7869d0be61a7a36bc2af1e0510160cf84510da6086c845908925a22f3c15682fd03f2063c2c78bff210e465c37884051a511b4e0cf84510da50a762c7829c8da7138c156cbcf0536015415d82ad032a21120cfc0330462067c8428a2b179e086c87281f91c3a0ca47bb41f39eee094c60b8e1c833f00cc118807f14564b445e78bff05fa07e436a81f30da64dac2ef82e70dae44040cf90ee8daf19b4550819f22951b4e4078d1305ce1e5487f83290da507ce01981f309c51b5603f909f212e428485190790cda1bc46948535083e109460f908e8da745243a08f8e8d9307e45e742318462447c11886bb229513ee27d86b92211153669c854c8d8b2fbc96c404783f2011a21bcbd5086d15462868af4853b154429e40758ca601d2019c03326e9086e2b9829d21c904de0058aa5263a086c6da81370af61f5a156cbcf0ca60a6c02a8e41058634d20f9cbcf0536015491884cf0559031e12980fa8067194c02c84c5053608cc063803303e51af60b8938a8d5b0c0c7de45f18be22c4a34dc47523ad1a6602d84be8d2706841ac457f8afe1ad435d90a48d23421435d90a28d03016c330467789d61efa330c5a106e1181600a86048cbf109c619449780b61c4a049c015092e1f7c13592bd19d6024a0c5c18b014d10fe2aa843f1c2919762138da88cb711d48c7410382060c8a32cc6bf0a362d42176c12d0aaa1d744fb859b05d90ec62aa83b10eba379c50946558a6a2de2241c5a100a605ec6a881691ac2120c34b430f81e2405a0bfc55511363852081c0590b42040c8da8d510a0a05fc4bd40ed80ba12fa05dc30f01da02ea325ccef1b9d19261ab82eb001e149c0968143039a34b431b85cb24ed19068518b69214118fe29392a48c37121c17585430c3516fe84185bf210918be02d83568b7f16fc845866d20e6017c317857711da18f630c859b0a8e18b2317d08b0cda41cc1dc908100be18bc843448f891e2162317c4251942229c31790890d820dc431cc59b190e18b2317c425246e2bac1458ed28c5b2fc430445bf8b7e420a313c05d051516fe2df9084810b10b4042448fa53e123c95e936104d6183e2d88c348b7f41942df86270c664204212862d0c1e3eca316c6271cee126c443900d22ce45ac84593470bfe41ca2dfc6270c66459c8b585bf100a3eca2dfd16f211616fc8069347077241ca2dfc5a1110e126c29385bf081d189e845857f0d6e0c64844462395361474553461b918e37f2307c059194117fe02f83c08bf3081c67d4085810a102a2fbd1e322b60b422fac42d1a0d17c69388b0c896701642598bf108d117be0c580a48bdb3a6410f8ebe8bd3083c2198cc925b200ac33380d9102617f2156c1950559179e3db80a887e3094c1f88fe886fb0df403a408b85b60b6404545e38d76230a2f0c4751e6d169615d8ff0846f094c11b41479072002c09681cd028e34b44718c370b49177e61290fe8ae309f45c445538c8e23a40ee826700c11516005851382a2088c1b991a888c704b4005878a8013051c004835e887f065402a82b88873428484f908502563b6205ad0a1210a321476c407f816a01fa024c32b009110a635b9136883b19b4543441b96de3dc21a6c01b003d0d0e2198475184d0a76337866d224105863b686a282af19bc336914a829b325c34d40ff814641e2077c88321fd03a62c4939e816f11d40f6407f897a01fa050c6850d0209c41a1407f814201fc07780a100fe3f8c05b80e9002e0d32074c0a100fe352c7f186b9016e3f5c8008b23069603a47e483031a8a07e493f8c9c81d301fc0508fd720021964074843f1ff9028607f8157029a100c03f8d31016e19440504157942e05340ab807f2202452c13e8701223d05363798651016e005c2a9814d0a8a0a7446792fb02c235421a6ca93082108c635b86b92241055e03f82310ca2055c1a690d682af02dc03f82310ca2100c6988156882303c400342318ca202dc03f82312176436420890af0aa6))) (q (ReplayFast.packedGroup 6 0xb9c19388972346072c23d836d1d5511ee12689de864f36ac59142e99b563f6433787ab043e15f47978327200906367598ffd0d6a40043118dab1fad026600480990a1e063417386b50c0219bc2528897198e465c73691a3111e11bc2c4853503961414126850d269e1b620c6c095031a002404a80990a1e1294288866f1a1a331c8b8846f05d20d2c64e824d0f1211ec6e784ca8a2318043378b630011143e0048099094a0254272813d0a1e1ad429c85110c0a0db477687db0bd91816335839f1dee109c10f8dcf0d32106a288c0090132143c17386010d6a14e45b1866b1ad23bda287c0090132129404a84e50c0206342878dab01de3bcc8788427114a087c7b6450f80321484077921e831b1eac29540998012025427286010a1e0b9c35a85110c0a06343d5821f0132188e336836c8133452c7c99133013218a20c6c22d0d6a0b9c293927708de063410f8f9316de0db2302c21f1d3e089c78d451180120254272850f05ce35a428845399b560252288cdab1de1143e3d5821f228e3e3c35c8dab21fe45242ef832689cb1b9c04a43d18692211c8b883d089973a843718f1c88f744dc6aa85db1f050f4623d88868693109c6f742278cda1ba20c6c25307a102565ff8009012a06347d08db71b763b04113903f069240e482182cd0cda03cc82084a18d821972079c4270cc6122495b855f0a7203cc2508511107d0dc6625862306e10d2604a86ff00e9037630c8b4f056102565ff8227031a002404a80dd1d5a3f947f180f90a1e3f9a06ec095044e063400483490996037433784a50c0a1bdc239848901f2129427291268c0b449407c80230c0a448a287c6b1055d03761168e531cae4474886842701f2447c06e821b09120fcc32e92b71a2612a42508ab70c7614442878bd50f2e0fa2265cefd1dfe19bc25280f91e021ac48cb858f1e050d2604a8227045a1bf21a2c64516c50256113818d06923f941d883451fce3ca43588253012a3fa21a4c3450012063411386ff09961c0c1a482530e09025633680948e0b4dfc6908cc886933de47be8473069219b43c64703845a2fac8898f7308e619b46c944cb9dfe0ec41a28f011d361ac432984cb1e051bfe243863e86932ecc1bf833b1ef5089e0c683491fa22ffc004818d1d5a3f9436b8fe3044e486c7ef80f90ebe3f9c79492e7108e1be644a837e86932ffc1a48009031a1be48728eeb21ce129437f90e101f243a46e78ba910a11bfe1a486f90dfb0d04293837700c11be607c82838ca60a0a37bd113004619ac07c918d07e64442375c6291eed18168c68b00844f1814113437f885a0dfa34cd1c325cd0d265ff818d0dae3bac00490e70692438421383b1068a43a47b28629841e4dfc1f7cc55246d0d2636b818d21ce3bac00483b1069243a47b280cf085a083c1f79236870b194c6fe83850d561a547204473876215aa0c6c241031a0e3635f82e18c021cca0c6c18d01e2002417082e708e619b4374838d068a3a4a239cd691d990b861d8834505c23d0432984378996417a0c6cbff01e2063475f800920660e361738d6885ef19b43a042e9a26e373c78e424181e201d20c6c0f10dae01d204ccf1b084e44ca011c4a517010026004807f031a008c04c86530016427483b866d053204b441c828902fa0734084850d05be0bdc84c87ab017a426a0c6c023001201fc841809920ee3b5c10f818d0482423484e866d0d7618cc7a7909708ea2adc96c4241801201fc841818d0046087c300801906820ba4293840107fe0904481859d02b60df63148dc30215090632986fa831b1b9c01140999b56008e004807f01324042004c07f031a446c1be90e30cda008c008824126ce0ec409691190ca6002441c84731ace1e2c88b82df0df1090603f818d06fa008c0c58efb043e446c8718bff222e19b41d8911914da0e320c5c52706ed008e03f818d22360df4871866d1fc23dd43298023222a062c77d8189221603a45ea8ba52231062600586530311062e12980cf0316442c5368e348317033c1298019086d008e329818d00fe0df48718f7504a6446c0118efb097e002c02e903b01f6201c09682991072468c34c4023831a01fc1be90e31eea094c88d866d1fc2033c12085a113ca017434b8887221611bc24d802319ce08dc3d6833d239a062c0b7424180fe06347ba837d21c6094c88d903b048203ea0c4c52711f61bec0c4469985120f3c56b81c686fb01fc0c686d71a3a36ac1be44378a4e304c5cb846f083e083c71e437d9eea446c88a903b01f2446435b8227016e442a113c65301f21924141418d86fa01fc0c680f1031e4d9c37582270cd61a6425f86010dee2ffc21b82e70dd20cec6c68f8b0df3143405e4437897e4d9c7c48d8d0ca61434293843722551bde00587ab025a194c14c90fb10720a240be8109039a0b7c17b850d017a43e2113d3671f1a36ac3d5812d00164dac87e91450d72194c14c883905120f3c11391a88dd744fc7c3828b0016016c9b590f70e82094c40391a31b8244ec1588529016607321becbff00fe0df40c6936b01e2063c37586f70df21bf435d836d043e1aec1938f888dfb1aec9b5821f1ed21bf435f88fb037a43b237ec6bb26d60db487c46f99dde087c3718e9c8def43f478a87ab043e45147c686b904a62cc466446eba6d644fc87b86bb043e0c9c7c346e98e82) (q (ReplayFast.packedGroup 6 0x422c33584a516c215fc2fa4075807a005484080090806028c601800f01a1005601e801501063ee40538fb10cde03a40048fbf0d7601d410f865b1e4503a601e80151f6a020c7dc80a71f6219bc7df86bb0c02149c93b846f11f6149c00c803d002a020c7dc86530df60e62053c2e90107020c07680748107005401e80090dae3ec47df866d01063a9c03a805d0b42221c33086e509363ef42448fba8107005401e8fb513ca01d600a803d1649005601e808301d2025400a800901e201d408c86bb014e05440c487ab26ce00f404180e9012a0024329818d094a0a6441c812d00160a2438083cf04ee2ffc8d481f703f20bf436a418d8d7639da0c4c6bb02a21eac3298189094a3b64850821f084e3d440678b010e021e9c13b8cbf0055062635d8189043e192c76c84751d2906263258cc71db1054683c84a509f1029e078807502321aec04a908f20ea12941a587ab043e424c7a68cc7195a39b419a8c9d0f7214d476a80690792029a08cc095212a428c252811926ce2cec7a941199db6109c10f869b1ea503a637380e90d820b82074c009007a00540418bdf1c72194c078901720164064212834b0cda32b495b86631cee45ac8f5850d0a6a126c28280e58b1214f2041c6d705d10116427885b01c900560228009007a020c04a80e903120052041c045001200f4041863101d315fc5b086908107011400a849704810116004803d11f615fc00a800f0806011200ac083002a028c13a82408107028c004803d01d2191419d8283012a2ffc08c8bff0105046632280190a4e18fc5cb841f0232103429a89030b3a02cc1be4119a13e0cec23090a081d30904051c8fb090e0ab41c280010a2e304c28f809989fe2a5204ac0a301fe19b485140459806034201ec0f901d200f408c8fd11fd2025404c8fdf008a3f8c3358fe7012e2c045d29167231a1e548f5815100ea4d9c794829b17a905461a786530539046607c80e9007a3fa404a80991fbe01147f1866b1fce2c048c683270cd6163c9cf8118808b17ec7e88199008a1b040c68fa0808b195c7f48151008a4cd20a8c66d22ce45ac0a841999fd219b404b916722d605447d093670d161b4a0a8c66d069e08dc16041378d7e0cba08cc3a31e5103a604a8009007a04649b380ed026e194c5ff8dab043605442b581f30b2e03a41b6415183d605262528e76826f00f40048095013204640769113221a19ac25293671ee6391c3298bff1b56443c87086b304a607c48cb8e1d1946327464d86c1041a08241c782fd1556444208cc03d0292002404a809902a22ffc08c821b0ca6100c23981370aa2118a0a4c151012a2ffc04386d70ca6002414c883905120f3c005812d08c646a428688b30a6a27dc94d83010292462a0a8cbff013200f40049039221e054437b910c830319bc0f84151812a2ffc01e80990dae438404387028233194c14c883905120a3c50c826903020dd4122403d8232002407880750c020cec329810117fe026404a8dab0806002c25f8137053204b46c682890a3a13f40be8b29253627dc084814903320ebc98d803d0d45051e35f8da88233002404c80950dae132c0788601010e2ffc19d80ed0232025400484030ca604dc07687330d5e021c0a882c70ff20b9c0e481f91b7a2ca42bd8146858f213c4548d0f058e11bc17d4151886e3d0208cc00b206a40cc1738425025a054408c42c7909e216c0058403084a461c687840b07d6014c237849b0a1a119c087811102722f4461b83830d0e1a9435482c70cce11146f844cb812a1b5c04c80f1010e2ffc076902d1e764124278904c86c312943ed434980b60a2a193cdab00e90ba66d582408583021c79441f39ef21acc7be41eba2ce45ac0f990e4833b12948b38d0d237e45c41b0415182a22b5a077c4510cde03ba068c9e90a2e121c3098a9b03d502660c48095812a002404c80d11d5a06741608fdf17fe4cd417482af1fa10ba602d8d1d244a3ca412684751b990b06329819d0132034475680091fd219ac32281af17fe0cec3578fe51fce1be4686419d801202640688ead012a3f8c443849b13ca486c1a48fde81a3026400482c101a212940ce82e901e6109c33585731b9e347442885591ef90ba65ff84a51e063bfc33586b31ced06765ff84a51df2443c889866b0d6617d2079c4271b9e1e6432588550a1a1abc0ce40d18582002404c809517fe132c174842707a24474079833b0d82083c6d687f7114e03445a686670cba1e64352849b1642086a079cbff07a2447472b8e53084e04f488f86b122420c9c10d80f2864f447c68e86ea85d32ffc329910d221e01742d086610d2e444c9b0846f064e3dcc87080cf04a60ba45c244cb9df23bf423dc8871afa1a5a1c6cf7d0cda3d921a4cd6d06910db688e86b322410b0647d8099012a002416084a50c8a18fc50e8bf908de18ec35783270ae6331a193c05b244a0a3c33d824b0d3a2c841a98bbc81070a6432284a5232e331c90f8e6d0b1211bc00085350a0a020c28f85191852066435483e08583025404c8327223a44843598dab21ca086c329916722d60b040f9432780ba0e12174d1a100e107c62528cab1cd902661c68098831b33e439940998132139404a818d05d20c9c33786b505ce225c44e91a3104e072c0e4825303f2194c1b6834b0e020b7413b81f086db087c79843278d6a) (ReplayFast.packedGroup 6 0x44c03582b785c2167415b42e180c20d020a1c63702850b1e293807f0032160c60f83ff07f618dc56391f08357006429381ab183e240c2218a9a8357110423f83fa822723ec293807f00320ee422381ab029e18fc2488b970226113430a8d51026215d49138141023e042c516933c858719f41b64113854e00645668112858304bc08742b3819e0fd46c042ad8f1a199a155cd0d22e2344c8e98897111a02120b7c2ef000d059e13b8cde822b2f247f1408388224452025c53319da012c691927905f2045433f8082820b19b45e440f782ce05bc08280f70e3a047a154c64d0032053c3288a8d0caa4c346b2429d88de03ec9b887548537193c0424289a22a137488f42838032121423f806b14dd09d6775808521c5097625e90e48483275402d8ad50496083612e835306bd082633685e283ef00042a941eb80fe11920ddc6f30a9903be07785de83571afc15541a589f64d020c4c54b25e106062b3933482c30b0c004402d805a0022041c581067100e6004808300fe00e40c48fb10aee05847dc85bf0d162c920b0c0831f7e00e403f8fb706323ef435b86bf0cd605840c0418982c2020c7df803900fe3edc18c8fbd0d6e1afc3368181966e3ed20b0c8fb0073020c0c08fb900723ec40048fb300be3eec7d786ff1f6a037c7de812b02c1060604180391f623efc7dd86b30cd63ecc0c0800901063ebc03f8fb71f6a34343199159156e10949738f23257a041c13b833b0d5a07a20c0c0831f7e01fc7db8fbb0d66191431f852700320cec2378b971f7a107c33582b28073020c7df80391f723ecc1a5808300fe3edc3368fbb0d6635fc6bd86ff1f6a2e14689889d22fa1e5446e8b19084a39dc8c78da9093614ec31d853c807300240418faf00fe3edc7df8fbb0d6619b401c8b8522fa3ed47d98b3f084a14d49738f23020e0cec7de8d29025607e40208ea68073020c7dd808300fe3edc322833b1f7a19b40048faf0a4e006450e863f172e3ecc31d846f083e0c0c8eb8039093609dc5be86a282c30a2c753414f8c8a124c29792768233179c5a5411380120a2c096805b0a2503b62529196810703b447d808300fe4274004906901da044c83b811913da426a089c0ed13da020c03f800920d203b484d807f2132191484180190a4e0ffc20f80f12022016c1458d571dad03fe2608b948107020c37f80ec814710b46ab408381da028c041852109c5028e07680a32109020e0768009010627b407f80950226190483c41139c720d1207fc64520c641ac837866f0d722d8a041c0ed13da421404a80e9010606740078ed281db03fc07686bd00fe1b9c2f940ed81fe01fc089908300fe03fc07690770d8206ea089c0ff00fe002483480ed20ee420c089805b0be5044e03f909b213a425c18186b70cd601fc6a2820707cd040628e8d2c81ff03fc360830b0c0200240c0800901fe1b04185807f020211440a7410181fe1b0418583190afe07c4300908481ff03b408080ff2102425483a866b02c103fe08080ff214e422433590a108f60c3a07fc11303560c0c0d286bf01da040407f818903d6017c078847b073507ae21c81b381e20d240c741ab820200240c0c07f030106960768113020203fc004807f03020c0c0c481a5072a017c31c88ec834b011407891d3031e0d2405a4199a3a601120c4c4a50cd610946c08c8310a209dc8be92bd25ce3d4a0c0d08b0cd616fa07fd07301fe03c4805938f0db9058684780f1201e055e2d08887264e4d342608d5107c104060ab90930226420418181010d7e424400480e90de2351429a81f90082096a0abc101001203b4089815701d206240b08180831b16846a841618d7e18ec03f85bf060634348ac81e904ee17fc0b0909e831303a40a4410181d2062484080f103e2403c080908e831303a459b41818bfe42820abc0e920e641d483e830302ae1afc83d83f31a8a45bc0fc818120f203c480588870936192c2058bb11da1058673b8aab093605820c0c4a51cda192c29a80411da1055e83a814920f203c480581018d1633e40804113801241c4089906502ae19ac835800901e21b9c8044157801203b4831906702ae41ac02f80090cbe0a2c76741578292419a0a8c66b03e1046603f811881db002403f80ed20d2427413e8701210503b607686c106160c6403f857f0302053e30085be81db01fc076909b213a01fc834811996d2420a076c0ed045a01fc2df81190cda02548389095214e09f418180f1084a40640d98c82823303b403f85bf01d2225c319888d22de053c838906f0db60464380840b0c761afc13b849b0d3e41b43528e00829f09f404f8701214d046603f90670db636a2076c66f094a03a403f8e6d198e459c6898633232e17442d487b922d6474c8b78d810db6136c2b0827d0ffa36948f181e9015a0c5c1548365071206ac0a788410fda37fc5b48de881d338e498a40e5894a0342053d04b20c241743598dc480eb19bc7c9403d82ae298c8804015802a19ac2b740159e3619b47784009807a0054053908500ea3ecc004908b0cd6129473b8bff0afd034621281a4814f005401e800900ea029c36b907317fe422c329857f1cee0f048c7916709360174237916b23d6119c2c980e4814f005401e908b0cda1b5c8394075807a00547d9800900ea421484080a3a11619ac0418ed316c2003c2bf819c8107))))) (q (q (q (ReplayFast.packedGroup 6 0x9d433685cd05a21fec078888d20be2ce483042c585621684138429b802e00a4191810f063a07e4176827114c2498c3fd888d01e22ce4819427581e235145e483031f55022e6a281971b89020e03f83c8805300a400b803f0106022c187827521c219b488942758116020c014807f002e00fc10d80130466131420b846f0b7a12044438a7515360fa428e88471a5a45c48ac88950c5618ec13a8bf5051319b4781408b8052005c566808a840f109c9b283e88117020c014807f002e00fc19482bb0116442c77c864704e20cec29591110ec63432045c6470052005c19183290576020c138808b0a5607cc1be82c281170cec014801706520c8c041807f007e344c68686330f52474c44a8ab70116081c74d8a7525cd081e53692e7077a3d92045c2891a19020e0148017159a022c04140a3873e35d2045c02900fe005c1918329057600549b58647067609c401e80a301dd020e00b8029159a180401f81df0a5a020c6aa8d0d112a45c4689882b23a600a403f801706520aec0ed8beb0a460b7c07882dd208a3b0c181829b0b75020e014801705760ca419181df0a5a01fc0458cbb010618cc0788ab713fe4b9c79e408b8052005c15d81df0a5a022c00b807f0052077c296832306520aec103863301e22adc4ff80071b524b9c360879303323d0a103c1410c660c9c55b820684e333b4158836304e24cea132c19920a5081e042842701e20fa42f080068053191c01440b18f4e0f92014c029040e02c496b81da8163081c0ef852d0052005c2918265002e099c0588e6f058a0b82103c43b005300a400b803f03be081c87091131fbe2f9433684f507f6443a103c02900fe00fc0ef852d05f6081c336833b1fe60d0c89c4207807e00a40ef852d00fe081c7578feb1fde028c19d8ff0840f00fc01481df0a5a081c17d434396d244bc78680a3226d0bee03f90ed1dda10b419d8be6840f355417d4199860635146ca8c9c82570eac1a14029825600a403f8361033212bc77d911b1fc2081c33685f683330d840ef852d025600fc0cc8ead1fd2486c0c08fe5040e19b4694865d0d823f9a0ccc1df0a5a005c13e8199179219b41b28f0283331abc0cc83f486c3077c296812b00fe00fc8718eeb1fa205048738a6d040e17e410d801306763d9487483ef07c90d0e67682b10c320d8c1c185e52676170400985a2825700a403f801703be14b41b0808b025601f61a1807c87930cec8a2412b86c2077c2968029079219b4078905f1d9a0cec09590608793077c296808b002e03c45e48ea51f5204ac32e86c11f550d860ef852d005203c475f903302560cec81a43438cda0be60789054811703c4166408581e23afa014c21f03be14b409e807f002e0e94042821b00de00a4045840a8567445c359911a8117077c296808b0302196c794408b83be14b400b84a517922cec0f94085874a04f403f8085056619bc17c808b03023ac41a18f2a85f319bc04581811a26343431987a923a6225455b842525ce0ef474842b380fe00a49b58b23002a1094159841a8053050403f802907920d82042c07f0cfa0f9c17c808516460d9400a4085884a344c686808b1b52474c8b88895010a3aca17ccef11ed60be43d387a10f52081c3f988a710a20114042c63b0109102e88b911b1fc20fee3598bc887eb3bfc3598f0280df086c16190e505f63f8a014c02902823f547b48e3321fa3bbc23a80cf233a331c68986330b16163424f87b3156e339c03792e706de39440ba43e7a1ee44fc0338ff4879f11d473e408b802e022c5e4436182823aac1b08e988793109c0798633094a2adc9738f2687731ad435d8f1c8757005c15880b306c50e9600b831c8583005c17882c0841b0274106821c83b7005c178837303b5083602d820d07560e9452e43a186b20e841d1c057019619dc061420d84960834123425d84ba438a1cdd1251fca15c481f43998cde11d43c7939e872b05ec0278c81116d09be00b82f504de07721c7c433155a4abc973419983322e4a1c2c03f22190df623a88aa86eb09cc67643398672438a159c20705650d8e294836286db0ef426841b988ea46440dc4365840e1fcc5ec43459592169219cc0f1205d0cbe01f8bdc864f03c409d430f80ae0eda17dc01717910be677883e51fad0ba600b86c685c30dcc11442b79a1a4564319916f1cda11746c0421d84c6087404e835e8507223491b41aba4c6059491b41499fb60524880414f81e2411209dc2bb205d04a63378410822b04548724113860635140fc810fa756076207bc42d056500fe0899321007d01f60788bc91f4901ae974864d003207745cf919e807f044c293832125d213b403f8019007e01ac22682c70c3a0b82035c113007e149c974833300fa073201fc1130c9a0064293807f064200fc97484ed089a04ec0ef8bf9058e043c2ba89030c3a34b4085815d05ea4cf40ad80f7062201ac30a8a1d0e1a37d431d812880d7149c00c854313ca0b1c696403f8226149c1908019023e053c03582b701622a4c01f8d2c823f044c32692e90506153c0d5411382260ca408f81130a4e01fc00c814f0c7e12445cb858305c30aec69641418b2e1aec35a9106823f044c17f83330c91044e47d852700fe006431f837709222e5c08982c7089a1e2c0a0810b1aa215d41e6933d023d044e00c8527172e18fc2438377029e) (q (ReplayFast.packedGroup 6 0x77c0ba802900720ca40149085019a05943198ab704563d2a066c0cd033300a41948038819b00a40ef80cd02eb11442df40cd82ca00a47a580cd210a11d45f68618819b00a42bf408f82f600448b3916b0c661d9413e8da523c6093419e808f155e03342f740d783fa01641ef87f7267e0662039c1fd084e08840464071912e468c8b3916b0c6646343d882531c3a1f6c23a807100e64e7c11b8e11039607ec24e80d7028a16b41b587dd02e90666357819917660c2a0b2c165007e3f7c0148039173a019c0dd826e8357014c1b8417383fa34340c887fd22e2059a0b2c165007e442c0b980292102156c4eb84c71ee505ce2ad910d005242040b982af09c105ce01484c72101059e17e816682b305640b98428833306640d541af807e42020b2c31902ca00fc0d780110d820c2c13a8bb2835f00fc014908082cb059432786c100520c2c18c81af1766420413ac067098d09ce78086b71e0509c688f853f061509be18c9110820b45c408284b519a903960728eac84db06541d142658cd63fa207fc59b01fd098e2d089028483006c566421d9d82040c90d42138c8e099c5fd835b1cde104c8f3420d832e479a05cc64d1a5602e45e341ab97763e5a0b9c6c302e5066635986b11f31065e13693b082f319b41a786b3193905ce358815882cb013400f40af898a02ba0a7c01b090e145c4f48401089a0d546144149890e1b8209cceeb0d763bda094c6af080a142a03ac66d00e904661c680f11e89045635f865c815f01740578468821f03c47664105a2e245645bd8dce815f12042f840a7894a03ca023c087020100a6095803f008e00a4033cd5522261acc8874029808e00a403f803f014e442c033803f00fe0a2c02d814e80cf00fc03f90ed007e01fc89780f100ce41141998fea814f191c01f8047014e444c00b8105221a19ac0578acd1fbe0edc02d90392312008a057c03f008e029c870803f014e011c082910d222619ac014809d002e2f240578fde820b00a4405803f008e029c00b83231fbe444c08290e0814f011c01480a7022a00fc1c082ff021e03c41778fa2822b0b84053c029014e04549bb8263002e2b3404e807f007e09040944115807e011c05380a3005202740878115015f02bc1454115802e00fc0518fd31fe63fb4078834b02023e8c0cc8344821f00fc051801717920adc87740a78052202c02380a7007e005c18e810f0cda16e2087c017007e0c745ed40a7802e0c8c023803f014e2f24078831d1f45029e00b8047063a0cba023c647008d01be7be8f290ae23ce2023c047005201fc03782ff06ea0e04137810f014e060416182b3028209f4252811502960b3208ac3950b12046448a80cd063d029e023802900de0e04087821b05fe01fc00b80a70292011c014806f0702043c10d837505fe005c6898d0d0f2a45c403e817703f204546c1833b084a04e20a4c21f00dd043e170806e80fb0e6c873406f80de00a410e8267052601f41e9407b9efa19ac7bb406f808e01fc00b806f04e201ec88d8f7521c6445c81d866d0d662f247f08323016e445203dc06f04e200a400b807b0646043c080852a821f01ec023801700520c8c10d828b013a02be08081df1a1a45c405782fd062235140d081f913ee2d946de40afa536297429a80af081a107c0b9407b80de09c4014807b0a560bb4080407b808e01bc03d827100520cec2128017021e07e40a4844b0cda449491b91268293229c454916f23a636840cb81e680f701ec01441399a523f9a037c3ab00de0cec295406f808e0e9410d8029066601fc00b806f014f3f845e490e280df00a419983a5008e086c00b813b021e040403781f91a1a0adc44a8fe516723f9a023c0470702029a094c267076e07dc737808b0d52044e222829e814f180401480a7008d022e09c808a814f098c10e8017159a077c096820d021e2a0c2e382bd048a01f61ce84a6808f1804053837500520bfc023807d002e0a2c177810100ee14ac0fc812904e9029e03f807d014e4dac0148047020201fc09d8aa30052005c0788113066612bc13241139a26474c00b8bc900fe043c7fc81f924c5029e014804700fa005c053866d0cde0cec8a5830301e2001c19983ab021e2c8c07781f9060a1fec2128282814f01f40148101027614ac053410185161d742aa8c8d02f1029e014807d002e04b403d8333011605e403f803f01e2344c8e98b2903f2351493182fd0f6a029a045c61d020101ee00b810f03f2022a023c07d0052011c03d864705fe01fc87e86bb26d6344c8e9828b05de01dc0bc81f9074d01ee300804700fa0dd403d80ef02ee23a4139833b03f239bc01e86a524c60594942407b8052011c17f807d051601ec0a0807703f20522023c07d005201fc023936b21ee1804089413b875609c2089c07f1ed211d487e86bb002e07b4455813b022643ea023c60100fa00a40d5833304e2050402380f10426001a023c33302f204b400b8d130c66474c55b80f1000e3cdc81a92e724c6107c02341798eba38542aa8179251d06ae014828b00fa005c030810f075607e40a0814901de109419d81ab007905266a282fd06064a6c2aa814880fb1804014808705360b1417d807f1976005c191831d00f90bee14d801700fe0c7419c429b8052021c14d42e1810e00a214dc2c50536005c0148323021e0c740fc82ed0a56) (ReplayFast.packedGroup 6 0x22e00980ff00be18b425e8efb097a03c40c68ec4810b151c1d440638026075402b829524721c2c04580bf06a634d45898195057e0d7c03183a30c5e04cc5008b03095a18346da406380c6036c04240bf8026015c14a92390e16022c1ac81a1017e021403183a2817f004c3858057052a48e41ac81a1073a2972055d0c10cd642ea045c08b0112004a045d2bf0025021600980850cd64af4751408580264af474f40758cd63ba2021c00b159a04b41538544802b28ac0044013802600a4042807f00ea005404a936b0436010c01e833b0c9e1b040454043805202540ff834706060b7c1528042811707fc21280451b5a1fe48e988a7038e02fc3338cb5063501d603f808500ea02ac009802901163b44777810f00ba3afc078815e8117021403a808b0025043e21281ff230e32843fc91d3114e46b40e380bf03ce47d4333831506360da4150839109ae1a9a045c02901160eec01c408b8c4e0464043807f07c600a40ef800b025a0c8c04587d7021e0dcc17e8223024229741e3854f05c90466228825d00160c740788408821f07fc5c68b3300850216009817300ea004c042803f1dd9021601f862717b901d63368075002a3c0c07886e71d9901d63378013010a01d404ec007013303c410d407580260214177807501320ccc59140998052075c04a40858052002c1918039063a021c3368119010a03c40eb8fac810b00a41f88038802705d40b0809d02ea191c3298733097a004c243801b0802145c3cd861f0131004e04e84bd02ea191c00983dd010a3bbc3368f14810b05d4323809d00260f740af810f1dda11ec042410f813a004c0ba864707ba19b4786815f08f6043a0afc2891dd5053e25e8647029d02760ba809d002a057c0b041ab97ae217c685409d802a05840058647042e076404e830d10bd05d60ba841d02ea19b40d584bd1dd2434c814811f110e1a5c6be90ca814b094c031800b267e072c0fc82df014a46a20ddc6ff219506ae0ba866d0a05061e07890b882eb3b740ba84070f820a2a0bcc407203505d62c290ae820b00a401f9075010641fc35d8d0d00721144078818f066604147684083810605d42288029012a01fc33590fd03fe1094300833b22120c0c58a819b0a6a1864883408382ea19ac2288029010618040788179031e016c0d581870cd611bc22a833b03761a1435281ff1cb906ee126826b1f320c0c9bc41ab8052114433580f1031e016c0bc8475030f21348af4179805200e40bc818f052a015c031828b04d905e601c91df1ea5020e0ba807f005219ac84e81791e2a07f40c38aef0f4e2adc300808305aa498c17187fb234622342f441878cd6016c17c41798cd60d2417c417580fe19ac0ba803f225d05d633581750c020cec01f913882eb19ac2288029060603c40b9818f00de016c335803f05163c340fe886b15de4aac173916f049a44dc0ea8619247600fc7f94173807e028a0b2c4c100ba4e1a0a5c0f12041041e33590c081cb19b40668d1306060d2c3ca882b04222c2a06bc5c12529034e10480cd8cda01c205ec0bd1b4e34a2053c28b1dd1026e47d8b631f95023e7e787051dd101f61458ee080e301fc026406f807e4252026c07d009a01bc038808f173a3f82047c04d02ca01c444b888d1a26474c31987a706d901f603784c700e3013488d86b722321acc18c911680df01340149082809b013435f8165166e01bc357804d00e20ac46438c4b153501c6038806f009a059404d85290c320ac42f285a3030e073429486af00fa3854047409b80de0bbc03886af009a059403e8319011f08c4053809680fb039477e4071865201be0b280cd009a01bc30c82b10b4201f403883f1056216842ca85290d6e023c00582d6811f38548208097036a3c0203ec6af00b20a2c0388253011e01f4781408f84a6016414586af0d6e15548208f0101f6116440640719efa1adc5b9406f8562162429486c300de01c470a823080fb1164069407184a6464c1cc81e3106e108c2d98367028a132428a406f9efa1adc18c8f7a809b059406681df009a01c43199167112e45ac8d1806f00a6004403989d70136023c03e409b810e3ab203ec087045a2f847818b891d8101be04d80d722ce45ac116807d00de094c6d28fe902f23e8206bc8972346017432f80d704a636940e58ead05be002c34b846f04ad035e5ce8f288137016404d863307c60a2c32f8f031dfe3a6c1298179043a3282038c04d0a5606ac066804d02ca07cc03881d7030101c602c828b01ae0fd2026c165019a05d43198897234601c400881072242052c7f1804d051601cc77e414ba2ce45ac2b88007009e023a083c165019a05d4038916723d645ac11680290376063c0a5817300fa3fa408388650b1e0d3c14e41bb82ca03340ba8897234618cc038801100e6013c047817305de3ab20b9c165019a05d41948070815b2d1c8d64071912e468c8b3916b00e244847bb82531b4a384407d8fe31dfa0ccc0034071a2ce47ac8b5822d015a01c47be8f29176605cc79c87930b1e0a740f64173866605cc74d40ad9a1a45648b3916b0c6646343b2916f04fa369425280ed1b02481c8f1830505a2279c128824f015a16a42eb842308420e2418b8d631abe21020bac1650a560b0c0ba810107e905d629586af084e03cc22c849b1002229c3278bf4829712940a540cd8052))) (q (ReplayFast.packedGroup 6 0x98402d8063002601b40fe824d1c221fc48ac81e504ee09ac00e8119255608b4045803f004d022e00980cf0336020c18180df1ffd009e01d826104d6004c00e805b00c601b40fe824d1c221fc48ac81e504ee0464073824b25560bf457787a7045a0424093813d004e00ac092822501161944963811b02c60ebc0aa8a0d0d3a28444f586790e920714507408b802629b40418085085a44a2042c433002501b608480a30071018e084812700c600e4835866f0146418a031c0130212049c01d824d00c6057c13580a3010a01b43358f630116072c3fb87b119ce11bc23a863f2195022e009801d05ce437404788fb219501b60098109024e057c0518085007609ac02d824d1eba033c0458277047633243f887f7239a1ec4036408b80260074084812700c6057c0518085007609ac7ae80cf04c2039c516805b04960d4c1af812f01de4354173807f1ad2022a077c15f00b6092c009801d05e6089410781831409028e01d826b0026007414a826c80c7042409380aa8077042403181270dce00ec086809502be028c00981fd00fe4dac21381530a1a385401e830305aa03bc58a4153802601fc9b5842703fa2be457180ef85ce14d430c80ee824f1eac016410d87c61b9c01d810902c205cc0af40d9886a42aa031c10900c602bc01c84bd00760174228801302c203640fe810d02a619b40938fe9071a0b44595880107be444a0a9c451097a0434009803f07a24382093c0130cda0fdc7f4410d84ba19b488d40af802600744eb80ae81b342a433690c080c7086c01dc10900b6054c1ea803b002b091c14a803904ee0054009801d044a2bac03183e301b2043436484bd089229b45ad812715de3f0c0678f56824f004c55b83df07d201a47ba410d845a004c05591e115de07943d38ab70ff6468c4468e1106d217a206cc3e3002603640558aef0f4e10cc01540d98026007436484bd01ce11245368a0680c7004c12380d915de45bc031810d097a0574885410d807e024e889866b2219018e123829504ee004c00e806324aa04340938093031a066e1328fe2831b004c0678d811eed049e7ef8d8122190436123829500261b240ae8fdf019e3dca06cc0ab02ba42da031c42d002500ee02d824702a60a541ea8109002a004c00e80630d9212f4073815d021a0894224819b00763d647e290c3019e10b4503403b8212005402d824702a60a5403186c9097a057408683d50336004c00e8449044a039c01d8fc7031a3d6a01dc109002a016c123824902a60a5403186c9097a05741ea8313025e066c009801d089208940738165007208b41ef84270fee281c5408b5b03920da416f803b174617f445c88bb1162206409380d90aba2fc45cc419b802604241078038831b033c2198a0682bb191424381b71bf9043602d824704ee004c084824902a60a5401c91e105be018c9a68a2d025e17543b5803b0c021a0a01dc29500b61aa434a8b9500760574086884b0571018e084815307aa0c4c02d824700c619ac14a803904ee08b4009801d031a2bbc3d38ab70a6200fc0098109007207f40f287fb111a468c8f082e30bd23fb47c080cf085601fc894418d8026016c123824902a60a54084801507aa0c4c031866b007204bc03f90cd1ad2060e16f82e721aa14a448d82b080c7004c02d8247052a00e400a801d030606342988f63002a016c123827700260a5404290d9019e01fc031808a831b004c02d822d003a020c57781fd0ce240043d387cb0a623e4c0678027157600aa0c1ca2d0baa221c34b8cf902eb399405f415380b6091c51689d48267191c14c8cfd10be0d7c00b8d0a8213233c014805d00b6057c099800102120a6409ac647035504ce000803703a504260998001147a0bc4097810902a6046a099c029002604cc0fc821506620cac19b88e9160605d421d8135030619bc7aa838f069a42aa0c1c8e90052004c7ae834d218a10cc55687a3108e0fac28682c082eb0524099832b066e2c0c19888e9042a07e4014801705821b1c2868175215619b486541758026060c3368f6302ea3f3a0c1cf551f8205d655692af0e7d04ce323813282bf161420e90ae826b3f043378fc88267005c8ea411996264bdc69a408ba1a619ac86640859b7e3f2203ac2630a8e2bda031c013094a10b405491fd1b0101261c883e90cd2199c1f5847908ee15a444288af117220cc43b83070e461452022c249049609a44ea4013810a0a2c024808b1dfa01d40148063007202140098601007e3c1c03f833b1e1e3c641818a9f0336011435f8f16811701d4009822d02310216009822d010a01d404581198cd6020c781408b810a0124009805b011610f40c74085802601fc045805b010a0bac2948112810b02140218012822704b402d805100ae0004696861d0c3e044a087c07f1f19041e06d90c08117004c014805b010a022c335810701b703c4814408b809200a4009805b010a030203ac085009201d477240858092004c00a8a2b051e4d447228dab07a633a40fb404980921b2400940498026017c50c808b002603fc02f862d00923b7c078818d1d79012600980ff00be18b4312806307b6021409a88310a8e1a042d092ef0a0a0c442bd8048817f4e8c34a86828117004c02f828b0052004c07f80630072017c8af916f0c5a022c9b980bf08e2063476140bf9bfa060c24385191c2d) (q (ReplayFast.packedGroup 6 0x1fc7e388fb0a4e3f2c28386b3004100964f68fc51f9e009435d8fc2804b01fc7e386c10029008629a8d26802b2cdc009c02b004e004c02c80290132063a009c02500b2005403180130f460192009c0350026018c0448059004207f400a802500d21fdc0e4831510020794453802b004e001c42380f100f6024c219804880cb00ac013800701e202240158065002501a60158027000e004c04487a701e2019603d809307ca3f8a01ac02b004e018c0128059002600840fe8015000e02240f380f1100201ec04980b11fc5009603180270026007404e4021804e00ac00a800700b200a42cf401580b200a411680630112020c00a803900ae00d40ea8295049a00e4009908321023d2c21384751c6a45d473e401580b2004c00a824d1c221fdc55b8059045a020c0318089005601ec0128092802b0164116808300c6005424d807f0cd60224015807b01262cec88d40158112004c00e801508921944745925d0a92155c22784f3029a1a7a00ac013003a016401480af044a07540fe866b00c6022400a86351766106401086750d3e09dc0f28801156e009489780f71fe5009604292e6804318d420c801303fa19ac044802108aa2e64042912f094a3fca010c1fd174e2e6c1c9842d225d0056009801d00b200a4057822503aa07f40318089004e00543448685186e1ffc35480250042173c0328ba716be282c5738bb7173601a426f836f0b6e1e0c2b6889280cb173c00981fd0cd6115422b8a0917322ebc5ae8ae5175a13643c1856d00ca17ac6dc8f311f0a073c06a4021802a1a143548013003a018c3ff8059005202bc11281fd0056009c05183e10b4604c4010845508ae2eb2051c01500c6009c3448c3700b2004c3b485c5015609dc4ea91e1025e4c8a00ac059045a020c0148063011200ac00980a30932172c2e185c90d061aac055827723c20b7c0888001002902ae0ea8059002607f411680830cd6022401582470002044491f82df03921fc48b887a322b23fa404983b32235028e01580270c3e185c35485a30d06028c122869f0d42193c5a940a380c6009c61b8013003a016401480af044a075405181fd050e4a2405583bf027e115c5748145172102ae1e682b11cc902760ea870b052a09a41d04059805602bc02c80aa80c7004c031885904d601440088027003a097c0ea8203030a31f2031c0af00c6027433780830ae50276013802b013902be06280af0022032401ecbb5007903261948008815f009c05780c58c8e0582057c16103b604ca044c03f0111028e0158027031d0226019802b02be028c04440ab8056009c003866b2051028e009801d0096084a044c02b0066009c0c7805981e202aa019c16100360112015c013003a00cc000802b090e304c28b8c15097a11341aa861b098500ae25e803300b200040158009008b00ec1e6803d8c8e0a64017c03b026a4b2a015c03d0066014c051802b008a009c02c803917ba004c3368ff307ee3e12015c03300b200e40298001004e00ac044866d002607f4213802f04fa0b4423e91e0805f3eb40788fe88057011401383390066014c02c8045004e00bc01583ad1f3d00be79b80f11ec900ae0098427008a00bc0fe80cf01924954015827907221e8c3d087f1108e214470881c9193e0fa46e78cd506d20c54165847708f212a42af8e271081028e0228063804e05e40138062807b009c014803d00c719b4083403d8052011401381788067004c00e84bd0146105c11984c50066275c2cd8595090e120401e80630965028e01380a3090202bc2cd808f153502be051848b004e11b4260808f151d028e01386090a8e11a426083010262182204ac01119b9023e2a381310601018e22481a10a8e147409880630241022601c8009002619b47fd810f20aa06d486940638a8e38545278586808b01149778013003a0224013805f01fe18b40d385470fa90116009801d0112017c01380630c420114097816c80c7018c009801d0112022c258808f0c06058c08d81230af22a6a047c4c1004e28a46a88bf0811708ec9628b950cf609fa031c013003a022402f8027048e0924143816d025e04c41df806309161b7c5478c190245018e02f8247186a4b1201dccfd05320d7c184803a807b01640629271105d00ee329829917ae07d2013c02702ae00f4009820f004e12f4009803d00ba0424093803b049a071c3f887f722b2018c336808b05a2434c1ef84352195022e01d824d002600f40e387f122b21fdc01384bd0116017408481271ff63f3c1ef81e71fe60bf4047406380760934009803d038e1fdc01384bd011601740848127012a3f047ea806307be0bf40478fd2812b00ec1268013007a071c3fb8027097a01740848127012a42b41ef80d8812b087c013803b049a00f403182fd011e004c0e387f122b207943fb87b10f4645c425e8109024e02542378ce71ed20ecc7b340958d2e009a047c05d1bfa121c99b84b10b322a3c6b58e17109621f2045c0af004d018e1fc8012807b009c08480af0071009e084803d004e025201ec0270436018c00981fd0076093495580270606037c01e406d80aa046415f8d34804f004c031803b049a0074116805b145a09ac130806d03fa384457792ab0fe245bc3d382fd22b2079413b824b02320d4c1af802700f6020c1818f2d1f2200fc09792c71f020ecc7c340278076) (ReplayFast.packedGroup 6 0x41b204cc09900fe433a04cd0bd01e21804812833b0aca0264863809300320014009c2bb00250266300833b0aca03c481280992162013c8b790dd0bb63d7c177848306523b9c00283870041026e213812902bd004e009809a80e3004c038404d8026013205ec013017905de00982aa81db004c07641738026349a0b7c0130d8905b600982b681bb004c06e416b80260672068c01301a103ce00980f282c7004c90f415f8026197a0aec0131cd9055600985f482a7004c0f84151802635320a6c013046d05260098836828f004c8c9411d802604720a2c0130955027e009809e8287004c95b413f802606f209dc013096d04d600981908263004c4554125802639da091c0131c39048600992068237004c58d411980264e7a08bc0130fb504560098b00821f004c19a410d80263272084c013118503de0098d2881df004c8b640e780262bd2070c0130ea5037e009880281b3004c8c740d580263712067c0131879033600991968193004c68940c580262272060c013112d02e600991668163004c22d40af8026117a055c0130ea9029600982348147004c11c40998026026400280a3004242f403f90cf094a03c430090250676016c2b2828b1dce026c04a90c68147004c8ef8f5f0132001424690c708ea01fc86790bd0ac6463a04ec1510041026602f809905163b9a04cc01300fe433c02f90bd21ba1aec049865f218d0256009864a81272794042d025000f03c485e400580fe433404986af0d7e436485d8005012a3d74041906b000e176c86290af0c5e0302041c013012a001404986c121ae1afc86a86af0c6e02148578723112e099c44680b90106431204ac01300fe433404986c121ae1afc86a809520d64c840bb90c503f210946944095802601fc86680930d82435c35f90d521761abc00382e7218a225c1bb888f1a3d001603f90cd01261abc00290c50316004c0498ee50d7e435485d8095023a41aa04ac07f219a024c3578005218a1afc0428213215d024e85d8093088e4312049c07f219a1f8400a40858276435485d86b521b20d2c00990d90d8632745c2824d111a191c19d90d70e46020c8628d2b06b602e4106408380fe4334042842518fe2f1a003d0bb0106024c7ae8253215e03c40428349000d024e85d80f102de0212041d0d50106004c04987f9038e07e40e582df000a002c096846b1b79024e00990d50106344a044c013194500160098ee5084e001495b86330a1a45bc20685350a0e1b0404490d6800b004c7728005022a4352042c0131dca109c04290d70112001486c90d50d6e051a044cee501121afc04886b921750246009865c8113004c77290d50d622ea444b40858632435400986c10109001600986c31dca109c83590d90d66005c04490d707e6198c32e92b7184e2adc29a86370a1a11bc85d85050352081c972824d000a42ba044c0130d66128477240859dca42ec35a865c81071ad485d407ba5364ed44fb406980263512032c0130ff9018e0098d1a80b30e2c151883a809f004c319404b8c8e4d2a024c0130f1a4a12017c0170c8e2ed401740478012011600b8044807b004c15640358026309a015c0131a19009e17a803a804b004c1e0401f803e009400d80291f96193401e4025803e002401f8fca803f007c03f8ff6803f004c0c084031fde00940148fcb004e344c3ca802b042e003400f8037084a4adc28685070a8e1f5c08b92c303de093413b823d046a3f62015c013200a400c580916f0302367c6cd8eb5084e192c66a92b7184e176426985370b5e2932013c7ab0761009600980091f9600e48028fef1a261e540128fd9019a039417b90031e5e1b04023865d1d6900967f2801300123f2c01c802509763ad2012c013004a3ff43198ab7054e08ac79740258026017c32f828b1d6900867e18aff0026008402e8fcf004a3f3435b807f1f8e009c01c81490d2e3f14237918e804f004c010807f1f8e00947e680270d7e3f0c7e580f11f3a01742d08887266e126c7e2848905163aa2013c013004201fc7e380251f9a3f3c35b80271f96186c09b8fc50d16225c8d18034804f2c9c0138fcb026e00843458b48804f004c0128fcd1f9e1adc44b91a3004e07240fc802a806b1974754800b010e04b43638f25014a3f02015c0131f8a3f3c0128fcd0d6e01fc44b8ba916863aa2013c01300fe3f1c0128fcd1f9e1adc44b888d0042047c1bf8ea880432c1c7ce821f002600847e186371e4a00d403f8fc900563f140128fcd1f9e1adc0138fc10bb600e42939277064211bc248844d0b223542013c0131f8600d4754802b1f8a009c7e58b071f3a306c08e8038804300d4754802b00423f1201ac01300563f1400780271f962c1c7ce80251f9a149c01a841f1a520d5c09681f91b1a4c5c1ad40358a4e003c1ff8321028500ae0098fc900fe3f1c0128fcd1f9e1adc015865b1e4900ae009802b0c6e01fc7e380251f9a3f3c35b80270c6645bc5838f9d009e0bbc754842719aa309c95b8535002205ec237850d0a0a025404884f7184100ae0098fcf004a3f3435b807f1f8e2c1c7ce865d1d520bbc0098fc9004a3f347e786b7037a3c92013c013160e3e747e4807f1f8e00947e68fcf0d6e1afc01386191f8614d407081bd1d520bbc79240278d7e1b0c03f8fc71f8a47bc292835d0096290475480390a6a05aa010c0131f9e)))) (q (q (ReplayFast.packedGroup 6 0x33e47d81b4816b02d408780cf0a5623ec69c40cf821e02d401280cf007e019a067c0ad0d02043c05a88fb01e2064a03cc02b22e2221c34b85a1093611bc2078079019d02d6056805f01164dcc01240ad811602b447d86bf016a443400a80ad016a448432186c30d6e09c205ac025016a046e0ff813a815b02d4161810f004a02d4161811b01921fe40158895011644740ff8425015a039a08dc025070a009405a82c3007e009401480f1031e016c04e828b1e0d043e0848024816b009401f808b004a00a401c8057210a423c087909f0d6a00ac00a91590d820a2c05a410f804a1afc18c80e90029041e01f802481ff00a42d5408b811601fc88a8025005216ac045807f01fe0a2c78740ff80fe022c88a80250052062c84b409d813a0092066c07f05163c12045c1570115023e015915901921fe420a408b811603fc02f808f0c5902be252885b10ce032445680af0d5e1d2a04ec0c1092a00aa049c9ff208900960128093013a0f0c017409d80760092049c161004901f610f8e96806b087c7ac4025804a00d403f90b901e21484810402580fe00d485c814b00b60a2c01a807f1dc601fc01a90b90126021435a90c3004a001403e8f5b08ea05ba049c07f006a430c03e8f5b004a001435f805d0d7604fa03ec03500fe024a01ac107024a00d403e8025000a12940aa4035813a021406680350235041e03e80cd006a419c04e8085023a42da04ec0cd006a1b0c90680cd00fa007401a8025000a0cec864809d20ce096c083824d03aa0084252810f00b9041e21681c704321fc48d1889501821bd4334409d806a033419d90c90d7e0094002826700ba075435b809c819b0094002848d0157037c010407d806a009400280ab019a01f447d8107010901f603e805c82371ad485b407d815600840128005006a037404286b301da163c80f805b00f9041e010800f00ba1acc0b540cd8042037c77040ab806a02ac14882411dc102ae0ea824d006a4afc7708ecf11f6021405580c90ff2370476f40ab8d5e111a01ac025000a0334010870b03aa0cf41268107084e04a405c80c9012a024401a814323d61fe422986bf08ea046c0e5805d010a1b440554129820e109c066802103aa09340128005025216240a3811b00ba1acc042828d0c31041e066802100ae0a2c083805d0d763b7a083c0cd0042015c14581d5004a001406c8475020d04966268020823709ac1338f46820f09ac74b40eb817e054a066c025033a001205fc4a50d5e049204dc589019902660958084811340841ef8ebc804b0224012805f0c7a1b92044c6d70dfe022404d85d52489022636b805f00ba1aec0278ab70112093405f82490d7e175454e837b160a1bba044c0eb0dae017c02e86bb018a237404480db05be021437281370c8616242cd810717e22a6c96284e9059e02642da41078d7e146c34686ec81d70ba4070c03901170754262808b0e15036e1738088804b1b5c02e80850d66026c03f86d700be009485c40bf8dae1bfc174805f00ba0214359809b049a038423780cf006a122c12480db0182223403f82590db61a0c05f86a503861b3c33240e18236180a05fc24d020e0f6436086b3018a237402f8249067a0384123804f156e123c0ea80ff0c5a0a1c30e86250aba03ac12c80bf0d122e54443846f0b1213fc2808a9d07d2033c05583cd160a0de4365872d0d9a288c5798c790bb213546dc410780be092412388ed0b621a3c34140db8c6e041c64380da82374b1402f82470c1e0922083c59b177e2e5206dc05f0c59026e36b80850dfe0ba4833805d0d6603243fc90b705ce03c40e5901f049a180434b8887145a05d203ac16500e9017605390cb00fe434c02e80052182041c36090df023645f404d822b1ec5026e06d809a820f430404d81071ec6036e17780da820f029c865805d000a11d40988189027d029e04d807f21a6017400280df001e008415d810681370174002807f21a63ba40d090cb01be00841fe810680bb06ec08381bf00ba168404d80a6837f01fc86941bd88ea04c2072c6b701c9065e3238196836f00a433941b59a72156a0d5c3b907e9027e04f8070835300a40c7403b80760582041c0290105010603d8040816b00a405a40a18c8e02820d3c07f168505160a28070834306847b18475084e051c2c481290069068620184510652068401040df8032149c0b586af0a0e037c28441a1800a434c0cec4a5024a1abc06840e9805203a20cdc24d021904160149079020a41ca024c6a50091024e10f8092832301fc834404d80520134839418d88ea0fb48bf80b0808f005c023417b88ea00d2023c2bb008d037e29a858901bd001e974846f11f6001c86086b3003605ec15d81ed203905ee47d800721821acc03f90b9003605ea0c5c1fd0275016605280fb0f8e01620c3c071217106161f6908d225627f488541838d7642d20bcc2bb02f502663ac80aa8127061c8104085810a01fc8678007218e026483680931dce003415d82ef063a00847af81bf0009024e04c906d0126008400b82ba812701fc8678007218e024c1e88004812701fc8678007218e004e25280f2800f0264836864d000e1abc18582c8800f05e4867809920da004c773801b012600140039025099e05ee0b580208027007404c906d02f2433c0a780050036193485e80f1002640920bcc0990552) (q (ReplayFast.packedGroup 6 0xf3c833401f803a09dc0b0805f003e01540818b131a820aec24d84eb006215fc266804f22de337c207853514020cb407a86071bf60f8418886c10c5500c613b8b1309360aec6a0813b03fa078403280310d760b6c169823f09dd00c60ca8055009e45bc2078535140200c407a8f17013605a2032c6b505ce0194064401f84fa00e40c0801f0276032417381e100cb1fe441581cb045e0b7202fc01d04ee017c031c4e70d7e19645898d4107ae351a02fc01d04fa00e409d81fd00ce3ae410f86e31d21007602f806d00ca017c00e80010272087c01f8e991dda018c1818ef50d821d7409f85a11de101b60a282db05b24574051406580be002c0328067063a0404295814480cb019c02f80010282018c03282fd03f2002c096828b2536299c0718d8c80bf00740b080f10002017c76e828b066617743e08021000a12940338d8d0a1a149c0c690aa80cf0a2c29482b102b6073202fc70100b9015e01c83331d9d007602b816101e2000400e821f03063d5402d90ab0033279400c81790009016e213817b000a1f040af40578316058401c801d0047040c011401d803a00ae380802a808701fc834821f1eb6094c664402b808600ac051880922b2058402e81e905b203ba021c02b0086011e014804700b9010e078812b034603ba015c60101e201fc1a582db005601740b0804300ae4154766905f002e10b40b980b9009e14d48b587a7014a02ec126906103b207e407b4057869600ac02e804702c1014603f92e90a4e0c84276844d058e3544059810a80870d2c0158bff00b900ae16d8144804b000403f818721c5008e000807f20c6041483b40018086017c01180dd0056041c036800100ce043a000c0250052017c021800100461294015805108a203cc07883b9031e045c10f8ea080a300ac012805f08a200a40d9402b804a00fc015805f0046000402180dd221d00ae02f804300461294068805f008602fc011c0230002010c00f88fb0d7e00ac7ef8319012e0052015c02b021e01b2015c025072e01b2011c05703aa0a543859239159a01bc57d84b901860204145933880030094014805f08a2016c0c7808b00da010c011800100a2015c054804f018246348d1803f015a01cc046816d1fd202dc7944023812202a4036804f231a00ac8b880250052017c228805b031e022c021803f051602b40118fe9070e3c0a011c04f231a008c04e8eac815b0094014805f08a2016c0c7808b0086444c0118fde8153017c01284510d86010c29581810202129401f81ab01e6019a048c08b0d86017c048852b1c2a1d744f683290a1a1624033814903e5024602f80250052114402d818f011601b401f828b06520274046cef91e0602dc74d405b843e023404586c300be016c29581bd03e5016e02d828b043e01b4046813d0116010c02f804f156e463458c809d1a763c0c69f8e9b022e04643e484a3093a162c308408d80b6022c03686c3004a00fc04681590516027477c408d804a00fc045804300be1b04054808d0056054c8b891591fbe0244032816703cd02363618066811701b4021805f08a2009401486b505ce03048d1808b011a1b040a980f1031e02a40368091039102a602f845102010246012803f036e38542aa8acd01fa2802046c05f08a201b435a82e70122022c012803f0182468c01480f1031e016c145808d1e15024606091a3018a209c01280290606072c03180f105ba093413b818f067a090a045c6b500da036c12680250182468c173808d0086017c22880ad009e2adc58c8029048e0924078860104ee0cf40c789f506a20cec01280430056456413b81e905fa087c02f808b078a0a140978b028117013c8c6802b239a45c425280ed115a360409080a9022e174421085a9036235c49a44043804a00fc03f8043004a01b40458cbb0182468c5888090815b03fc012409180fe010c012808b1976017c22880292256450c0488f11054e0a2c7c4805b016e063a048c043004a062c036408b80860094036818b0a52022c048807f1c2a0a2c78940918086009402f845101fd022e04585290d7e010c02f807f0d7204fc04880430d7203048d1802b22b201b420a8024812301440898e9c81170ac430c852900860094036807f225e07ac35d8303026a3c1406682a7025a002c0e6805b01ad010e03f802500be00fc88580430d7e14a470a819f027e1d7c7ba4043804a00fc036807f03fe446c01481df222e1acc045911901ee29d41a48042811701fc012803f2216017c2288e15020214340a88efa80db009401480390e16015c14a923900da126c037cb130d26032a036c06f009e463401280290072017c04581d5052a015c228803f051642545c0832900da06a2037c08b004a00a40d7808b004a00a435d806e8117009402f8029015a02c401c80570516022c0278ab7012208ac74a4091804a02b405880910c7605da058c02901d20c642bf40ad804a00a401c832900fe00940148f4f00be4274228803f211a02c48c680ad0a82063a058c07f004a00a4841909d0d76013a056c05f08ea009401480390f62463408c80b10b12126c1928b0d02e230c2047c03f2119022e0cc802480bf009401480ad01c202b402f808b011e0092045c0ad00be009404580b5007e019c1da828b035502d618c80b5015a017c012808b019e0ed44058272819f0094067803f02b1) (ReplayFast.packedGroup 5 0x76402581f90091004e00583a50011002e0048017001600a430080f10002004c80d902902561aec1a58085021a09340ee81d905be07e400c901f002a109436080f7204d00665fc80bd204d004e07886010012002c00b812b01f2074400980270031007615a82170c762ff40d34019802e00040ee806b049a2fac086902c8027035400a80d9084a030429a803708de050c44681f90a1a199c28286a50141002e00480290c0203c4000807f205e408400b80f920a61ae482a84af02564144380810d04ee093430583cb03ba07e416f80bd012603da004c60101e201fc005818f0026404400c9021005a00240bf83228033000403f902f20aa0cec0729052802703c4005818f0c020584009803920120cec119803f08de38e406c900e8027180419d816101e2002c0008013206a406c35c81088027058400580f103a2004c02e90610606032404f813500be06b2009c00b01e207440b0818f00fe004c37f901f009e1b8c79a808700a60222009c00b01e20744084400b8032002c21f80388017180400c8bf9043e002c009807f024e38543ae850d0a5216242d0801d1efe44ac278912e803b01fc00e8f5b01a63e3200ec149227613c489f4019805a087c005801300fe006400f8023003a3d6a011c03f225e1b8c7bf401f80fe023c0c8401987c600b410f800b002601fc00c8039032237cc6fb8f4f2136040c15d833306061ae405c804f0182425c9bd802b213a01a48b591bf156e468c0dc847502324b9c2178431040209ec1028b1d0d7e4ab40c285d30b4e09544204019805a087c005801300fe00647ad8f8b01ca3e3200cc02d0016004c03f805f10ce213c00e801900fe1afc15886190372168469880e5227d007603f805d044e0bdc1738807010a468c03380431dc5006655180c88017004c300800100fe41dc10f8f69003243b409390ad21fa1aec00f90fb060604ec09a81f91dde019c096800b003a0a2a00fc00100fe38543ae850d0b1216840a490f68033000403f803f17f200b4856401382c2004c00c80230071006608d8018803b01046c6854f01c50066009816101e200040c1821f1eaa0064855805b1dba0a2c0338d8d0a1a039a009c161003a09dc00f8031002616843ae805d0a961b8c34b807500f200d2009c01d02c2007c13b803100aa00840028057002602bc02fc7f90f2a27ec167814c8027008403e8013015600d202bc01f02c2001400e827700620154010805700ce0a2c0428d8d0d6a149c075803480af058400f801d04ee00c4371805c80ab2c4c031849b010a1ad4173805d044e0ff401a8095066601f2018c03900ae01540818b13043e0d04002849b1e8e))) (q (ReplayFast.packedGroup 4 0x1741158253000a03ec34b901c800f07040b08001000d000e0008033007e000c003c0092151000e019803f014e23ec04286b3000e000c08f80050032003c0e086450012058c06480210f2a0bfc2678f57018e063a001c009000600cc012803f0dfe008406f800480071bfc019800111f6001c004803f000a3b7c7078e0b2152029c005800313da42fc7ab8253174a048c086879504160cfc02c401980660072003c01b000e00640b0401b800e058447d801b029e0d349908001088e00bc028863b052e0182003c03f0dfe001a00ec0090049001e0028009000e419200cc6470039004e1948f5680170504038805d0d660212004c00b0012005c15d8029003e008400980830032037c0058009075600a400f80850d6a005c15d80210026020c00c860100460a2c080807700f614d40ae4023801200a4005821f0032007c00980830756021435a8027002e180402e834b0046066c96e4027800242ac7aa842502f5008e00480170c02007c2918029001601741d580850d6a0d2c0cb8229240a043200fc60100122ed409940198c02002400c801d0016005c02883ab00fe1eac55181c1008e194c01d82f502fa0774088824d0a1a2d5c000807f26de05448764019801200a403f800b0756021435a8001215a005c300805d06960cec868810d049a) (q (ReplayFast.packedGroup 3 0x1fc000804d001e006400180eb216d007e17f82bb1eae02dc80e4015800e01fc000804d001e000c85b80190029006e003807f0002013400790650c8e0cea00cc00700fe0004026800f20ca017435980988023109401e400f808a0582005c001000e01fc02690a9008a41ca003c00900060004003807121c2002c35f86c121ce43a40ff842501ed002e003800900e2002c0018001002a4382005c001034a0c640a04007838205840048001000e062418c800a800f000c0e08161001242dc064804f01b21e5455b846f000e07040b08f5722de1fe42128011065200846c08281000a021c76f4007800607040b090b7000e) (ReplayFast.packedGroup 2 0x4007801c800300240038003000201fc026800b001e017483290b70c8e00640648795002a1afc006800500f2407407d824d002e076402581f90d4a0042006c00700fe0004026800f00ba006c85f8115156e006400190b720ca008c010800d1dbe109c9738012801b003400f4023800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39375 : (runProg 6 (evenMask 217) (s39375,get4 s39375 0) p39375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h67 h74 h75 h89 h105 h116 h118 h119 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s39375 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7151 u125 125),(R u65 Z20 65)⟩,⟨Z995,Z4779,Z995,Z995⟩,⟨(R Z1763 u97 97),Z5474,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2460 48),Z6396,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z285,Z3721,(R Z7512 u89 89),Z285⟩,⟨(R Z1173 u55 55),Z4942,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u118 Z1953 118),Z5653,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6600 u125 125),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 Z502 74),Z3994,Z7665,(R u74 Z502 74)⟩,⟨Z1369,Z5147,Z1369,Z1369⟩,⟨(R u105 Z2121 105),Z5835,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨(R Z3021 u51 51),(R Z6837 u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z705,Z4482,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5352,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6118,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6993,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3553,Z7414,Z159⟩,⟨Z1036,Z4828,Z1036,Z1036⟩,⟨Z1819,Z5520,Z1819,Z1819⟩,⟨(R u112 Z2479 112),(R Z6448 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3774,Z7544,Z310⟩,⟨(R u32 Z1203 32),Z4969,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1984,Z5712,Z1984,Z1984⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6728,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4094,(R (R Z7711 u89 89) u125 125),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5225,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2168 105),Z5872,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3052,Z6886,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z767 75),Z4574,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1601 96),Z5377,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2339 105),Z6160,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3351,(R Z7071 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3619,(R Z7442 u89 89),(R Z188 u67 67)⟩,⟨Z1082,Z4902,Z1082,Z1082⟩,⟨Z1857,Z5574,Z1857,Z1857⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),Z6488,(R (R u113 (R Z2521 u97 97) 113) u117 117),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩⟩,⟨⟨Z346,Z3847,(R (R Z7587 u89 89) u125 125),Z346⟩,⟨(R u96 Z1242 96),Z5013,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2017 119),Z5750,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z6782 u89 89),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨Z621,Z4210,Z7794,Z621⟩,⟨Z1477,Z5274,Z1477,Z1477⟩,⟨(R Z2214 u11 11),(R Z5988 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3114,Z6943,Z3114,Z3114⟩⟩,⟨⟨Z883,Z4690,Z883,Z883⟩,⟨(R u32 Z1642 32),Z5404,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z6312,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,Z7095,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z244,Z3663,(R Z7488 u125 125),Z244⟩,⟨(R u118 Z1125 118),Z4922,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1899,Z5616,Z1899,Z1899⟩,⟨(R u52 Z2648 52),(R Z6528 u89 89),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z386,Z3873,(R Z7633 u89 89),Z386⟩,⟨Z1309,Z5072,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z5785,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2986,Z6808,Z2986,Z2986⟩⟩,⟨⟨Z659,Z4338,Z659,Z659⟩,⟨Z1519,Z5320,Z1519,Z1519⟩,⟨(R u48 Z2247 48),(R Z6058 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3181,Z6969,Z3181,Z3181⟩⟩,⟨⟨Z941,Z4744,Z941,Z941⟩,⟨(R u96 Z1658 96),Z5430,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z6353,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R Z7119 u89 89),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3519,Z7398,(R u65 Z62 65)⟩,⟨(R u52 Z1002 52),Z4790,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5483,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2464 48),Z6404,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z289,Z3758,(R Z7520 u89 89),Z289⟩,⟨(R u119 Z1181 119),Z4946,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6628 u125 125),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4014,(R Z7687 u125 125),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u75 Z1394 75),Z5183,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 (R (R Z2134 u73 73) u97 97) 105),Z5857,(R u105 (R (R Z2134 u73 73) u97 97) 105),(R u105 (R (R Z2134 u73 73) u97 97) 105)⟩,⟨Z3035,Z6845,Z3035,Z3035⟩⟩,⟨⟨Z721,Z4518,Z721,Z721⟩,⟨(R u32 Z1573 32),Z5359,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7006,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3560,(R Z7422 u125 125),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1040 u116 116),Z4851,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1824 52),Z5534,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u112 Z2483 112),(R Z6452 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3800,(R Z7567 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z4978,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1995,Z5716,Z1995,Z1995⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6735,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R Z590 u11 11),Z4134,Z7733,(R Z590 u11 11)⟩,⟨(R u96 Z1440 96),Z5247,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z5954,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,⟨Z3081,(R Z6890 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z777,Z4602,Z777,Z777⟩,⟨(R u96 Z1605 96),Z5383,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6293,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,Z7079,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3635,Z7450,(R Z192 u67 67)⟩,⟨(R Z1093 u117 117),Z4906,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨(R Z1867 u116 116),Z5585,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2556 113),(R Z6494 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3855,Z7595,(R Z351 u67 67)⟩,⟨Z1255,Z5035,Z1255,Z1255⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨Z2956,Z6790,Z2956,Z2956⟩⟩,⟨⟨Z628,Z4230,(R Z7816 u125 125),Z628⟩,⟨Z1483,Z5293,Z1483,Z1483⟩,⟨(R u75 Z2224 75),Z5996,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3119,Z6947,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4718,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5409,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6318,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3410,Z7099,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z263,Z3672,Z7492,Z263⟩,⟨(R u118 Z1130 118),Z4927,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5624,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6534,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z401,Z3878,(R Z7641 u89 89),Z401⟩,⟨Z1322,Z5083,Z1322,Z1322⟩,⟨(R u112 Z2064 112),Z5791,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2994,(R Z6817 u125 125),Z2994,Z2994⟩⟩,⟨⟨(R Z666 u73 73),Z4386,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1530 32),Z5331,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),Z6066,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3204 118),Z6973,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4751,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5436,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z6359 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3464,(R (R Z7127 u89 89) u125 125),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3527,Z7402,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1010,Z4798,Z1010,Z1010⟩,⟨Z1796,Z5498,Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R Z6408 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z295,Z3762,Z7528,Z295⟩,⟨Z1188,Z4956,Z1188,Z1188⟩,⟨(R u118 Z1962 118),Z5679,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2821 119),Z6713,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4054,(R Z7695 u89 89),(R u74 (R Z510 u73 73) 74)⟩,⟨(R Z1408 u89 89),Z5189,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2153,Z5863,Z2153,Z2153⟩,⟨Z3044,Z6853,Z3044,Z3044⟩⟩,⟨⟨Z748,Z4534,Z748,Z748⟩,⟨(R u32 Z1577 32),Z5368,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2318 u41 41),Z6132,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3322,Z7014,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z178,Z3568,Z7426,Z178⟩,⟨Z1046,Z4859,Z1046,Z1046⟩,⟨Z1833,Z5540,Z1833,Z1833⟩,⟨(R u49 Z2499 49),Z6458,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z329,Z3827,Z7575,Z329⟩,⟨(R u32 Z1219 32),Z4984,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z5728,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2895 49),Z6739,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4154,Z7745,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1450 96),Z5257,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2181 74),Z5973,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3103 u116 116),(R Z6900 u125 125),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4630,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5389,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6301,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3642,Z7458,(R u65 Z226 65)⟩,⟨Z1100,Z4912,Z1100,Z1100⟩,⟨Z1871,Z5600,Z1871,Z1871⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6500 u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z357,Z3860,Z7603,Z357⟩,⟨Z1261,Z5058,Z1261,Z1261⟩,⟨Z2030,Z5773,Z2030,Z2030⟩,⟨Z2965,Z6794,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z637 9),Z4282,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨(R u105 Z2229 105),Z6030,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3125,Z6951,Z3125,Z3125⟩⟩,⟨⟨Z922,Z4734,Z922,Z922⟩,⟨(R u96 Z1650 96),Z5415,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z6342,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3436,(R Z7107 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3684,(R Z7500 u125 125),(R (R Z270 u2 2) u5 5)⟩,⟨(R u118 Z1139 118),Z4933,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1925,Z5630,Z1925,Z1925⟩,⟨(R (R Z2705 u54 54) u55 55),Z6560,(R (R Z2705 u54 54) u55 55),(R (R Z2705 u54 54) u55 55)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3883,Z7649,(R u9 (R u1 Z423 1) 9)⟩,⟨(R u74 Z1347 74),Z5107,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2071 112),Z5815,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2998,Z6821,Z2998,Z2998⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨(R u32 Z1534 32),Z5336,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6095,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R Z6981 u125 125),Z3234,Z3234⟩⟩,⟨⟨Z984,Z4760,Z984,Z984⟩,⟨Z1750,Z5455,Z1750,Z1750⟩,⟨(R u112 Z2434 112),Z6364,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3489,Z7135,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3534,(R Z7410 u125 125),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1021,Z4805,Z1021,Z1021⟩,⟨(R (R Z1814 u67 67) u97 97),Z5511,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z6418,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z299,Z3767,Z7536,Z299⟩,⟨(R u119 Z1192 119),Z4965,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1972,Z5704,Z1972,Z1972⟩,⟨(R u119 Z2833 119),Z6719,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u75 Z557 75),Z4070,(R Z7703 u89 89),(R u75 Z557 75)⟩,⟨(R u32 Z1419 32),Z5203,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2164 105),Z5868,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3048,Z6861,Z3048,Z3048⟩⟩,⟨⟨(R u75 Z763 75),Z4550,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1581 32),Z5373,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨Z3333,(R Z7036 u125 125),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z184,Z3615,(R Z7434 u89 89),Z184⟩,⟨(R (R Z1068 u5 5) u17 17),Z4867,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1846,Z5544,Z1846,Z1846⟩,⟨(R u113 Z2510 113),Z6464,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z336,Z3831,(R Z7579 u89 89),Z336⟩,⟨(R u96 Z1235 96),Z5004,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2013 119),Z5745,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2908 49),(R Z6747 u125 125),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u74 Z606 74),Z4190,(R Z7768 u125 125),(R u74 Z606 74)⟩,⟨(R u96 Z1457 96),Z5266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2206,Z5982,Z2206,Z2206⟩,⟨Z3109,(R Z6935 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4662,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1637 32),Z5396,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2364 48),(R Z6306 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,Z7087,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3649,Z7466,(R u65 Z233 65)⟩,⟨(R Z1119 u54 54),Z4917,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5608,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),(R Z6504 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z379,Z3868,(R Z7611 u125 125),Z379⟩,⟨(R u9 Z1270 9),Z5065,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u48 Z2039 48),Z5780,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2971 u50 50),Z6798,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z652,Z4302,Z652,Z652⟩,⟨(R (R Z1515 u89 89) u125 125),Z5312,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u75 Z2234 75),Z6048,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3158,Z6961,Z3158,Z3158⟩⟩,⟨⟨Z932,Z4740,Z932,Z932⟩,⟨(R u96 Z1654 96),Z5421,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),(R Z6347 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,Z7115,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z277,Z3715,Z7504,Z277⟩,⟨Z1154,Z4937,Z1154,Z1154⟩,⟨Z1942,Z5640,Z1942,Z1942⟩,⟨(R u118 Z2775 118),Z6569,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3974,Z7657,(R u74 Z498 74)⟩,⟨(R u74 Z1353 74),Z5137,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2079,Z5830,Z2079,Z2079⟩,⟨Z3006,(R Z6829 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z697 u10 10),Z4446,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5343,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),Z6112,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3255 119),(R Z6989 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z989,Z4774,Z989,Z989⟩,⟨(R Z1759 u97 97),Z5465,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2453,Z6368,Z2453,Z2453⟩,⟨Z3496,Z7143,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7170,(R u65 Z22 65)⟩,⟨(R u52 Z996 52),Z4782,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R Z6400 u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z286,Z3733,(R Z7513 u89 89),Z286⟩,⟨Z1175,Z4943,Z1175,Z1175⟩,⟨Z1954,Z5659,Z1954,Z1954⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6620,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 Z503 74),Z4002,(R Z7666 u125 125),(R u74 Z503 74)⟩,⟨Z1375,Z5148,Z1375,Z1375⟩,⟨(R u105 (R Z2130 u97 97) 105),Z5836,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨(R Z3023 u51 51),(R (R Z6838 u89 89) u125 125),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z706,Z4494,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5353,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6120,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6998,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3555,Z7415,Z160⟩,⟨(R Z1037 u116 116),Z4835,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R u112 Z2480 112),(R Z6449 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z3793,(R Z7545 u125 125),Z320⟩,⟨(R u32 Z1206 32),Z4970,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1988,Z5713,Z1988,Z1988⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6730 u125 125),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4098,(R Z7730 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5230,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z5879,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨(R u52 Z3054 52),Z6887,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u75 Z768 75),Z4578,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1602 96),Z5378,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),Z6162,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,Z7072,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3620,(R (R Z7443 u89 89) u125 125),(R Z189 u67 67)⟩,⟨Z1089,Z4903,Z1089,Z1089⟩,⟨Z1859,Z5576,Z1859,Z1859⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6489 u125 125),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3848,Z7588,(R Z347 u67 67)⟩,⟨(R u96 Z1244 96),Z5014,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2018,Z5751,Z2018,Z2018⟩,⟨Z2946,Z6783,Z2946,Z2946⟩⟩,⟨⟨Z622,Z4214,(R Z7795 u125 125),Z622⟩,⟨Z1480,Z5277,Z1480,Z1480⟩,⟨(R u105 Z2217 105),Z5990,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3115,Z6944,Z3115,Z3115⟩⟩,⟨⟨Z894,Z4698,Z894,Z894⟩,⟨(R u96 Z1643 96),Z5405,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z6314,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R Z7096 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3665,Z7489,Z247⟩,⟨Z1126,Z4923,Z1126,Z1126⟩,⟨Z1901,Z5617,Z1901,Z1901⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R (R Z6530 u89 89) u125 125),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z391,Z3874,(R Z7634 u89 89),Z391⟩,⟨Z1312,Z5078,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z5786,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,Z6809,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4346,Z660,Z660⟩,⟨(R u32 Z1520 32),Z5321,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),(R Z6059 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3182 u54 54),(R Z6970 u125 125),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4746,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6354,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R Z7120 u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3521,Z7399,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1003,Z4791,Z1003,Z1003⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5487,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6405 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z292,Z3759,(R (R Z7521 u89 89) u125 125),Z292⟩,⟨(R u119 Z1184 119),Z4951,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u118 Z1958 118),Z5669,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2818 119),Z6704,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4018,(R Z7688 u89 89),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1396 75),Z5184,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 (R (R Z2135 u73 73) u97 97) 105),Z5859,(R u105 (R (R Z2135 u73 73) u97 97) 105),(R u105 (R (R Z2135 u73 73) u97 97) 105)⟩,⟨Z3037,Z6846,Z3037,Z3037⟩⟩,⟨⟨Z724,Z4522,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5360,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2303,(R Z6126 u89 89),Z2303,Z2303⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7007,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3561,(R Z7423 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1041 u116 116),Z4854,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1826 52),Z5537,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u112 Z2484 112),Z6453,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z325 u3 3),Z3801,Z7568,(R Z325 u3 3)⟩,⟨(R u32 Z1215 32),Z4981,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2001 u55 55),Z5720,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6736,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4142,Z7738,(R Z591 u10 10)⟩,⟨(R u96 Z1444 96),Z5248,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z5956,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3099 u116 116),Z6892,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5384,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6294,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3372,Z7080,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z193,Z3637,Z7451,Z193⟩,⟨(R Z1094 u117 117),Z4907,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨(R Z1868 u116 116),Z5586,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2557 113),(R Z6497 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3856,(R Z7596 u125 125),(R Z352 u67 67)⟩,⟨(R u9 Z1257 9),Z5053,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u119 Z2022 119),Z5765,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2958,Z6791,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z630 9),Z4270,(R Z7817 u125 125),(R u9 Z630 9)⟩,⟨Z1484,Z5298,Z1484,Z1484⟩,⟨(R u75 Z2225 75),Z5998,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3120,(R Z6948 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4726,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5412,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z6320,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,Z7104,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z267,Z3674,Z7493,Z267⟩,⟨(R u118 Z1131 118),Z4928,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5625,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2698 49),Z6535,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z403,Z3879,(R (R Z7642 u89 89) u125 125),Z403⟩,⟨Z1325,Z5092,Z1325,Z1325⟩,⟨(R u112 Z2065 112),Z5809,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2995,(R Z6818 u89 89),Z2995,Z2995⟩⟩,⟨⟨(R Z667 u73 73),Z4390,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1531 32),Z5332,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),Z6068,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3207 u125 125),Z6974,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z967,Z4752,Z967,Z967⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5442,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6360 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,Z7128,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3528,Z7403,(R u65 Z67 65)⟩,⟨Z1016,Z4799,Z1016,Z1016⟩,⟨Z1797,Z5505,Z1797,Z1797⟩,⟨(R u112 Z2472 112),Z6409,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z296,Z3763,Z7529,Z296⟩,⟨(R u119 Z1189 119),Z4957,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u118 Z1967 118),Z5699,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2822 119),Z6716,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 Z544 75),Z4058,(R (R Z7696 u89 89) u125 125),(R u75 Z544 75)⟩,⟨Z1413,Z5191,Z1413,Z1413⟩,⟨(R (R Z2158 u10 10) u41 41),Z5865,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3045,Z6854,Z3045,Z3045⟩⟩,⟨⟨(R Z749 u11 11),Z4538,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1578 32),Z5369,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,Z6134,Z2319,Z2319⟩,⟨Z3326,(R Z7015 u125 125),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z179,Z3572,Z7431,Z179⟩,⟨(R Z1064 u17 17),Z4860,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u52 Z1834 52),Z5541,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6459,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z330,Z3828,Z7576,Z330⟩,⟨(R u32 Z1221 32),Z4990,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z5729,Z2007,Z2007⟩,⟨(R u49 Z2898 49),Z6740,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 Z599 75),Z4158,(R Z7747 u125 125),(R u75 Z599 75)⟩,⟨(R u96 Z1451 96),Z5258,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2182 74),Z5977,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3104 u116 116),Z6932,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4638,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1630 32),Z5391,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),Z6302,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,(R Z7084 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3644,Z7459,(R u65 Z227 65)⟩,⟨Z1101,Z4913,Z1101,Z1101⟩,⟨Z1873,Z5601,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6501 u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z360,Z3861,(R Z7604 u125 125),Z360⟩,⟨(R u9 Z1264 9),Z5060,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u48 Z2032 48),Z5775,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2967 u50 50),(R Z6795 u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z646,Z4290,Z646,Z646⟩,⟨Z1506,Z5306,Z1506,Z1506⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6041,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3127,(R Z6958 u125 125),Z3127,Z3127⟩⟩,⟨⟨Z927,Z4736,Z927,Z927⟩,⟨(R u96 Z1651 96),Z5416,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z6344,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3708,(R Z7501 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R u118 Z1140 118),Z4934,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1929,Z5631,Z1929,Z1929⟩,⟨(R u118 Z2771 118),Z6561,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41),Z3884,Z7650,(R (R (R (R u9 Z429 9) u10 10) u11 11) u41 41)⟩,⟨(R u74 Z1349 74),Z5124,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2073 112),Z5816,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,Z6826,Z2999,Z2999⟩⟩,⟨⟨(R Z692 u10 10),Z4426,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1535 32),Z5337,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),Z6096,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3235 u55 55),(R Z6982 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z985 u67 67),Z4769,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1751,Z5456,Z1751,Z1751⟩,⟨(R u112 Z2435 112),Z6365,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R Z7136 u125 125),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3536,Z7411,(R u65 Z71 65)⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨(R (R Z1815 u67 67) u97 97),Z5512,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2476 112),Z6420,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z300,Z3769,Z7537,Z300⟩,⟨(R u119 Z1193 119),Z4966,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6720 u89 89),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4074,(R (R Z7704 u89 89) u125 125),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1420 32),Z5211,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2165 105),Z5869,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3049,(R Z6862 u125 125),Z3049,Z3049⟩⟩,⟨⟨Z764,Z4554,Z764,Z764⟩,⟨(R u32 Z1582 32),Z5374,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2332 105),Z6157,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3335,Z7068,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3616,(R Z7435 u89 89),Z185⟩,⟨Z1070,Z4878,Z1070,Z1070⟩,⟨Z1848,Z5547,Z1848,Z1848⟩,⟨(R u113 Z2512 113),Z6481,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3832,(R Z7580 u89 89),Z340⟩,⟨(R u96 Z1236 96),Z5007,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,Z5746,Z2014,Z2014⟩,⟨(R u49 Z2911 49),Z6779,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u74 Z607 74),Z4198,Z7773,(R u74 Z607 74)⟩,⟨(R u96 Z1458 96),Z5267,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2210 u41 41),(R Z5985 u89 89),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3111,Z6936,Z3111,Z3111⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1638 32),Z5397,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R Z6307 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,Z7092,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3651,(R Z7467 u125 125),(R u65 Z237 65)⟩,⟨(R Z1121 u54 54),Z4918,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5609,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 Z2645 52),(R Z6522 u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z380,Z3869,Z7630,Z380⟩,⟨(R u9 Z1273 9),Z5068,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2041 48),Z5781,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2973,(R Z6805 u125 125),Z2973,Z2973⟩⟩,⟨⟨Z653,Z4310,Z653,Z653⟩,⟨(R Z1516 u125 125),Z5317,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u75 Z2235 75),Z6050,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3164,Z6962,Z3164,Z3164⟩⟩,⟨⟨Z933,Z4741,Z933,Z933⟩,⟨(R u96 Z1655 96),Z5422,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),(R Z6348 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,Z7116,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z281,Z3716,Z7509,Z281⟩,⟨Z1159,Z4938,Z1159,Z1159⟩,⟨(R Z1948 u54 54),Z5642,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2776 118),Z6570,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3978,Z7658,(R u74 Z499 74)⟩,⟨(R Z1355 u89 89),Z5138,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2110 105),Z5831,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3009,(R Z6830 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z702 74),Z4450,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),Z5344,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6113,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3260 u125 125),(R Z6990 u89 89),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z990,Z4775,Z990,Z990⟩,⟨(R Z1760 u97 97),Z5466,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2456 48),Z6370,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3498,(R Z7144 u125 125),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3510,(R Z7171 u125 125),(R u65 Z29 65)⟩,⟨Z997,Z4786,Z997,Z997⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6401,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z287,Z3741,(R Z7514 u89 89),Z287⟩,⟨Z1177,Z4944,Z1177,Z1177⟩,⟨Z1955,Z5660,Z1955,Z1955⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6624,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 Z504 74),Z4006,Z7685,(R u74 Z504 74)⟩,⟨Z1378,Z5160,Z1378,Z1378⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5837,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3031,Z6839,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z714 74),Z4510,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1560 96),Z5354,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),Z6121,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7000 u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3557,Z7420,Z161⟩,⟨(R Z1038 u116 116),Z4839,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1821 52),Z5529,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u112 Z2481 112),(R Z6450 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3794,(R Z7565 u125 125),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z4971,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z5714,Z1990,Z1990⟩,⟨Z2840,Z6733,Z2840,Z2840⟩⟩,⟨⟨Z565,Z4102,(R (R Z7731 u89 89) u125 125),Z565⟩,⟨(R u32 Z1431 32),Z5236,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2170 105),Z5895,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R u52 Z3060 52),Z6888,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u75 Z769 75),Z4582,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1603 96),Z5381,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6164,Z2348,Z2348⟩,⟨Z3353,Z7073,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3632,Z7444,(R Z190 u67 67)⟩,⟨(R Z1090 u117 117),Z4904,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨(R Z1865 u116 116),Z5581,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6492 u125 125),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3852,Z7589,(R Z348 u67 67)⟩,⟨(R u96 Z1245 96),Z5016,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2019 119),Z5752,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2950,Z6784,Z2950,Z2950⟩⟩,⟨⟨(R u9 Z624 9),Z4218,(R Z7796 u125 125),(R u9 Z624 9)⟩,⟨Z1481,Z5280,Z1481,Z1481⟩,⟨(R u105 Z2218 105),Z5992,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3117,(R Z6945 u125 125),Z3117,Z3117⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4702,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5407,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6316,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3403,Z7097,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z261,Z3668,(R Z7490 u89 89),Z261⟩,⟨Z1127,Z4924,Z1127,Z1127⟩,⟨Z1906,Z5618,Z1906,Z1906⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R (R Z6532 u89 89) u125 125),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z398,Z3875,(R Z7635 u89 89),Z398⟩,⟨Z1314,Z5079,Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z5787,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,Z6810,Z2991,Z2991⟩⟩,⟨⟨Z664,Z4378,Z664,Z664⟩,⟨(R u32 Z1521 32),Z5328,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),Z6062,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3184 u54 54),(R Z6971 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4748,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5434,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z6357 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R Z7125 u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3524,(R Z7400 u89 89),(R u65 Z64 65)⟩,⟨(R u52 Z1004 52),Z4794,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5489,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6406 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z293,Z3760,Z7522,Z293⟩,⟨Z1186,Z4952,Z1186,Z1186⟩,⟨Z1959,Z5671,Z1959,Z1959⟩,⟨(R u119 Z2819 119),(R Z6708 u125 125),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4038,(R Z7689 u89 89),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u75 Z1403 75),Z5185,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2136,Z5861,Z2136,Z2136⟩,⟨Z3038,(R Z6847 u125 125),Z3038,Z3038⟩⟩,⟨⟨(R Z746 u11 11),Z4526,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1575 32),Z5362,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2309,(R Z6128 u89 89),Z2309,Z2309⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7008 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3564,Z7424,(R (R Z165 u2 2) u3 3)⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨(R u52 Z1828 52),Z5538,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u112 Z2485 112),Z6456,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3823,Z7569,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z4982,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z5724,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2876 119),(R Z6737 u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4146,Z7739,(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1445 96),Z5253,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z5970,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3100 u116 116),Z6893,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4614,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5385,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z6298,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3373,(R Z7081 u125 125),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3639,(R Z7452 u125 125),(R u65 Z221 65)⟩,⟨Z1095,Z4910,Z1095,Z1095⟩,⟨(R Z1869 u116 116),Z5597,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2558 113),(R Z6498 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3857,Z7597,Z353⟩,⟨Z1258,Z5055,Z1258,Z1258⟩,⟨(R u119 Z2023 119),Z5767,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2959,(R Z6792 u125 125),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z631 9),Z4274,(R Z7852 u125 125),(R u9 Z631 9)⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨(R u105 Z2226 105),Z6020,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3121,Z6949,Z3121,Z3121⟩⟩,⟨⟨Z920,Z4730,Z920,Z920⟩,⟨(R u96 Z1648 96),Z5413,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),Z6338,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,Z7105,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3675,Z7498,(R (R Z268 u2 2) u5 5)⟩,⟨(R u118 Z1134 118),Z4929,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5627,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2699 49),Z6536,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z404,Z3880,Z7643,Z404⟩,⟨(R Z1330 u10 10),Z5104,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),Z5810,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2996,Z6819,Z2996,Z2996⟩⟩,⟨⟨(R Z669 u73 73),Z4394,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1532 32),Z5333,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),Z6092,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,Z6979,Z3211,Z3211⟩⟩,⟨⟨Z980,Z4754,Z980,Z980⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5452,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6361,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,Z7129,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3531,Z7408,(R u65 Z68 65)⟩,⟨Z1017,Z4803,Z1017,Z1017⟩,⟨(R Z1812 u97 97),Z5507,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2473 112),Z6412,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z297,Z3764,(R Z7530 u125 125),Z297⟩,⟨(R u119 Z1190 119),Z4958,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1968,Z5701,Z1968,Z1968⟩,⟨(R u119 Z2823 119),Z6717,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 Z545 75),Z4062,(R Z7697 u89 89),(R u75 Z545 75)⟩,⟨(R u32 Z1414 32),Z5192,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5866,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3046,(R Z6855 u125 125),Z3046,Z3046⟩⟩,⟨⟨(R u75 Z761 75),Z4542,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1579 32),Z5370,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2326 105),Z6136,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3328,Z7034,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z180,Z3613,Z7432,Z180⟩,⟨(R (R Z1065 u5 5) u17 17),Z4861,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1840,Z5542,Z1840,Z1840⟩,⟨(R u113 Z2506 113),Z6460,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3829,(R Z7577 u125 125),Z334⟩,⟨(R u96 Z1229 96),Z4992,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),Z5740,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2902 49),Z6745,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u75 Z600 75),Z4162,Z7766,(R u75 Z600 75)⟩,⟨(R u96 Z1452 96),Z5260,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z3107,Z6933,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4642,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1634 32),Z5393,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2362 48),Z6304,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3382,Z7085,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3645,(R Z7460 u125 125),(R u65 Z231 65)⟩,⟨Z1103,Z4915,Z1103,Z1103⟩,⟨Z1874,Z5604,Z1874,Z1874⟩,⟨(R u113 Z2615 113),(R Z6502 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z377,Z3863,Z7609,Z377⟩,⟨(R u9 Z1266 9),Z5062,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2035 48),Z5776,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2968 u50 50),Z6796,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z647,Z4294,Z647,Z647⟩,⟨(R Z1513 u89 89),Z5309,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6042,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3130,Z6959,Z3130,Z3130⟩⟩,⟨⟨Z930,Z4737,Z930,Z930⟩,⟨(R u96 Z1652 96),Z5417,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R Z6345 u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,Z7109,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z275,Z3710,Z7502,Z275⟩,⟨Z1142,Z4935,Z1142,Z1142⟩,⟨Z1931,Z5633,Z1931,Z1931⟩,⟨(R u118 Z2772 118),Z6564,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3885,(R Z7651 u125 125),(R u74 Z496 74)⟩,⟨(R u74 Z1350 74),Z5127,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2074 112),Z5820,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3002,Z6827,Z3002,Z3002⟩⟩,⟨⟨(R Z694 u10 10),Z4430,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1546 96),Z5339,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),Z6110,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3236 u55 55),(R Z6983 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z986 u67 67),Z4771,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1755,Z5457,Z1755,Z1755⟩,⟨(R u112 Z2436 112),Z6366,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,Z7137,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3540,(R Z7412 u89 89),Z141⟩,⟨Z1027,Z4818,Z1027,Z1027⟩,⟨(R (R Z1817 u67 67) u97 97),Z5513,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),Z6440,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3771,(R Z7538 u125 125),Z308⟩,⟨(R u119 Z1194 119),Z4967,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1978,Z5706,Z1978,Z1978⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6722,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4078,(R Z7709 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1424 32),Z5217,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z5870,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨Z3050,(R Z6882 u125 125),Z3050,Z3050⟩⟩,⟨⟨Z765,Z4558,Z765,Z765⟩,⟨(R u96 Z1599 96),Z5375,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2334 105),Z6158,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3337,Z7069,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3617,(R Z7436 u89 89),Z186⟩,⟨Z1071,Z4882,Z1071,Z1071⟩,⟨Z1851,Z5548,Z1851,Z1851⟩,⟨(R u113 Z2514 113),Z6484,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z341,Z3842,(R Z7585 u89 89),Z341⟩,⟨(R u96 Z1238 96),Z5011,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2015 119),Z5747,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2921 113),Z6780,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4202,Z7774,Z618⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨(R (R Z2211 u11 11) u41 41),(R Z5986 u89 89),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3112,Z6937,Z3112,Z3112⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4682,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1639 32),Z5398,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2376 112),(R Z6308 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,Z7093,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3656,Z7486,(R u65 Z238 65)⟩,⟨Z1122,Z4919,Z1122,Z1122⟩,⟨(R (R Z1896 u5 5) u33 33),Z5610,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u52 Z2646 52),(R Z6524 u89 89),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z383,Z3870,(R Z7631 u125 125),Z383⟩,⟨(R Z1276 u17 17),Z5070,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2044 48),Z5782,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,Z6806,Z2984,Z2984⟩⟩,⟨⟨Z654,Z4326,Z654,Z654⟩,⟨(R (R Z1517 u89 89) u125 125),Z5318,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨Z2242,Z6053,Z2242,Z2242⟩,⟨Z3165,Z6963,Z3165,Z3165⟩⟩,⟨⟨Z934,Z4742,Z934,Z934⟩,⟨(R u96 Z1656 96),Z5423,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),Z6350,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R Z7117 u125 125),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z282,Z3718,Z7510,Z282⟩,⟨Z1160,Z4939,Z1160,Z1160⟩,⟨(R Z1950 u54 54),Z5649,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2779 118),Z6592,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z500 74),Z3982,(R Z7659 u125 125),(R u74 Z500 74)⟩,⟨Z1360,Z5140,Z1360,Z1360⟩,⟨(R u105 Z2112 105),Z5832,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨Z3018,(R Z6831 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z703 74),Z4466,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),Z5345,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),Z6114,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R (R Z6991 u89 89) u125 125),Z3264,Z3264⟩⟩,⟨⟨Z992,Z4776,Z992,Z992⟩,⟨(R Z1761 u97 97),Z5472,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2457 48),Z6392,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3500,Z7149,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3517,(R Z7172 u125 125),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R u52 Z999 52),Z4789,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5481,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z6402,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z288,Z3756,(R Z7519 u89 89),Z288⟩,⟨(R u119 Z1178 119),Z4945,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u118 Z1956 118),Z5662,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6625 u125 125),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z505 74),Z4010,(R Z7686 u125 125),(R u74 Z505 74)⟩,⟨(R Z1383 u11 11),Z5167,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u105 (R (R Z2133 u73 73) u97 97) 105),Z5849,(R u105 (R (R Z2133 u73 73) u97 97) 105),(R u105 (R (R Z2133 u73 73) u97 97) 105)⟩,⟨Z3032,Z6840,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z715 74),Z4514,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1561 96),Z5356,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2292,Z6122,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7001,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3559,Z7421,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1039 u116 116),Z4848,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1822,Z5531,Z1822,Z1822⟩,⟨(R u112 Z2482 112),(R Z6451 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3799,(R Z7566 u125 125),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z4972,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,Z5715,Z1992,Z1992⟩,⟨(R (R Z2864 u54 54) u55 55),Z6734,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4106,(R (R Z7732 u89 89) u125 125),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1432 32),Z5242,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z5942,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨Z3075,Z6889,Z3075,Z3075⟩⟩,⟨⟨Z774,Z4586,Z774,Z774⟩,⟨(R u96 Z1604 96),Z5382,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z6168 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3633,Z7445,(R Z191 u67 67)⟩,⟨(R Z1091 u117 117),Z4905,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1866,Z5583,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6493 u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3854,Z7594,(R Z349 u67 67)⟩,⟨(R u96 Z1247 96),Z5020,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2020 119),Z5760,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2952,Z6785,Z2952,Z2952⟩⟩,⟨⟨(R u9 Z625 9),Z4222,Z7815,(R u9 Z625 9)⟩,⟨Z1482,Z5287,Z1482,Z1482⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5994,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3118,Z6946,Z3118,Z3118⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4710,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5408,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z6317,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3405,Z7098,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z262,Z3670,Z7491,Z262⟩,⟨(R u118 Z1128 118),Z4926,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5620,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6533,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z400,Z3876,(R Z7640 u89 89),Z400⟩,⟨Z1316,Z5080,Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z5788,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2993,Z6815,Z2993,Z2993⟩⟩,⟨⟨(R Z665 u73 73),Z4382,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5330,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),Z6064,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3201 118),Z6972,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4749,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5435,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z6358 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,(R Z7126 u89 89),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3525,Z7401,(R u65 Z65 65)⟩,⟨(R u52 Z1005 52),Z4797,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5493,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),(R Z6407 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z294,Z3761,Z7523,Z294⟩,⟨(R u119 Z1187 119),Z4953,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u118 Z1960 118),Z5678,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2820 119),(R Z6712 u125 125),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4050,(R Z7694 u89 89),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1406 75),Z5186,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2150,Z5862,Z2150,Z2150⟩,⟨Z3041,Z6848,Z3041,Z3041⟩⟩,⟨⟨(R Z747 u11 11),Z4530,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1576 32),Z5363,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,Z6130,Z2315,Z2315⟩,⟨Z3318,Z7013,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3566,Z7425,(R Z167 u2 2)⟩,⟨Z1044,Z4858,Z1044,Z1044⟩,⟨Z1831,Z5539,Z1831,Z1831⟩,⟨(R u112 Z2487 112),Z6457,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z328,Z3826,Z7570,Z328⟩,⟨(R u32 Z1218 32),Z4983,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z5727,Z2004,Z2004⟩,⟨Z2893,Z6738,Z2893,Z2893⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4150,(R Z7740 u125 125),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1446 96),Z5255,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z5972,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3101,Z6898,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4618,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5387,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z6300,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3641,Z7453,(R u65 Z225 65)⟩,⟨Z1096,Z4911,Z1096,Z1096⟩,⟨(R Z1870 u116 116),Z5599,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6499 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z354,Z3859,Z7602,Z354⟩,⟨(R u9 Z1260 9),Z5056,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2025,Z5771,Z2025,Z2025⟩,⟨Z2962,Z6793,Z2962,Z2962⟩⟩,⟨⟨Z634,Z4278,Z634,Z634⟩,⟨Z1486,Z5304,Z1486,Z1486⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6024,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3124,Z6950,Z3124,Z3124⟩⟩,⟨⟨Z921,Z4733,Z921,Z921⟩,⟨(R u96 Z1649 96),Z5414,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,⟨Z3434,(R Z7106 u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3677,Z7499,(R (R Z269 u2 2) u5 5)⟩,⟨Z1138,Z4932,Z1138,Z1138⟩,⟨Z1924,Z5629,Z1924,Z1924⟩,⟨(R u49 Z2700 49),Z6540,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z405,Z3881,Z7644,Z405⟩,⟨(R Z1333 u10 10),Z5105,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z5813,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2997,Z6820,Z2997,Z2997⟩⟩,⟨⟨(R Z670 u73 73),Z4402,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1533 32),Z5334,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6094,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3233 u55 55),Z6980,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z983 u67 67),Z4758,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1749,Z5453,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6362,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3488,Z7134,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3533,Z7409,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z4804,Z1018,Z1018⟩,⟨(R (R Z1813 u67 67) u97 97),Z5508,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6416,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z298,Z3765,Z7531,Z298⟩,⟨Z1191,Z4959,Z1191,Z1191⟩,⟨(R u118 Z1969 118),Z5702,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2832 119),Z6718,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u75 Z548 75),Z4066,(R Z7702 u89 89),(R u75 Z548 75)⟩,⟨(R u32 Z1418 32),Z5198,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2162 u10 10),Z5867,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3047,Z6860,Z3047,Z3047⟩⟩,⟨⟨(R u75 Z762 75),Z4546,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1580 32),Z5372,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2328 105),Z6138,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3331,(R Z7035 u125 125),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z183,Z3614,(R Z7433 u125 125),Z183⟩,⟨(R (R Z1067 u5 5) u17 17),Z4865,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1845,Z5543,Z1845,Z1845⟩,⟨(R u113 Z2508 113),Z6461,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z335,Z3830,(R Z7578 u89 89),Z335⟩,⟨(R u96 Z1232 96),Z5001,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,Z5744,Z2010,Z2010⟩,⟨(R u49 Z2904 49),Z6746,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 Z605 74),Z4170,(R Z7767 u125 125),(R u74 Z605 74)⟩,⟨(R u96 Z1456 96),Z5263,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z5981,Z2197,Z2197⟩,⟨Z3108,Z6934,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4646,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1636 32),Z5394,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z6305 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,Z7086,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3647,Z7465,(R u65 Z232 65)⟩,⟨Z1107,Z4916,Z1107,Z1107⟩,⟨Z1885,Z5605,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R Z6503 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z378,Z3866,Z7610,Z378⟩,⟨Z1267,Z5063,Z1267,Z1267⟩,⟨(R u48 Z2038 48),Z5779,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2970 u50 50),Z6797,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z648,Z4298,Z648,Z648⟩,⟨(R (R Z1514 u89 89) u125 125),Z5311,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u75 Z2233 75),Z6046,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3131,(R Z6960 u89 89),Z3131,Z3131⟩⟩,⟨⟨Z931,Z4738,Z931,Z931⟩,⟨(R u96 Z1653 96),Z5418,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),(R Z6346 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,Z7110,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z276,Z3713,Z7503,Z276⟩,⟨Z1148,Z4936,Z1148,Z1148⟩,⟨Z1937,Z5637,Z1937,Z1937⟩,⟨(R u118 Z2774 118),(R Z6568 u125 125),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3886,Z7652,(R u74 Z497 74)⟩,⟨(R u74 Z1352 74),Z5135,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2076 112),Z5821,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z6828 u125 125),Z3005,Z3005⟩⟩,⟨⟨Z695,Z4438,Z695,Z695⟩,⟨(R u96 Z1547 96),Z5342,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),Z6111,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3254 119),(R Z6984 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z988 u67 67),Z4773,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u112 Z2437 112),Z6367,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,Z7142,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3543,Z7413,Z158⟩,⟨Z1029,Z4827,Z1029,Z1029⟩,⟨Z1818,Z5514,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6444,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3773,Z7543,Z309⟩,⟨Z1195,Z4968,Z1195,Z1195⟩,⟨Z1981,Z5707,Z1981,Z1981⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6723,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4082,(R Z7710 u89 89),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5224,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2167 105),Z5871,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3051,(R Z6883 u125 125),Z3051,Z3051⟩⟩,⟨⟨Z766,Z4570,Z766,Z766⟩,⟨(R u96 Z1600 96),Z5376,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2336,Z6159,Z2336,Z2336⟩,⟨Z3339,Z7070,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3618,(R Z7441 u89 89),Z187⟩,⟨Z1076,Z4900,Z1076,Z1076⟩,⟨Z1853,Z5565,Z1853,Z1853⟩,⟨(R u113 Z2519 113),Z6485,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z342,Z3843,(R Z7586 u89 89),Z342⟩,⟨(R u96 Z1241 96),Z5012,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u113 (R u105 Z2927 105) 113),Z6781,(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R u9 Z619 9),Z4206,(R Z7775 u125 125),(R u9 Z619 9)⟩,⟨Z1475,Z5272,Z1475,Z1475⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z5987 u89 89),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3113,Z6938,Z3113,Z3113⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4686,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1640 32),Z5402,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),Z6310,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7094 u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3661,(R Z7487 u125 125),(R u65 Z239 65)⟩,⟨Z1124,Z4921,Z1124,Z1124⟩,⟨(R (R Z1897 u5 5) u33 33),Z5614,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u52 Z2647 52),(R Z6526 u89 89),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z385,Z3871,(R Z7632 u125 125),Z385⟩,⟨Z1307,Z5071,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z5784,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z6807 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z658,Z4330,Z658,Z658⟩,⟨(R (R Z1518 u89 89) u125 125),Z5319,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u48 Z2243 48),(R Z6057 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3179 u54 54),Z6968,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z936,Z4743,Z936,Z936⟩,⟨(R u96 Z1657 96),Z5424,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z6352,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R Z7118 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z283,Z3719,(R Z7511 u125 125),Z283⟩,⟨(R Z1172 u55 55),Z4940,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1951,Z5651,Z1951,Z1951⟩,⟨(R u118 Z2780 118),Z6596,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3986,Z7664,(R u74 Z501 74)⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨(R u105 Z2115 105),Z5834,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨(R Z3020 u51 51),(R Z6836 u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u74 Z704 74),Z4470,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1557 96),Z5346,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),Z6115,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6992,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u52 Z993 52),Z4777,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1762 u97 97),Z5473,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2458 48),Z6395,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3503,Z7150,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39375 ok39375)
