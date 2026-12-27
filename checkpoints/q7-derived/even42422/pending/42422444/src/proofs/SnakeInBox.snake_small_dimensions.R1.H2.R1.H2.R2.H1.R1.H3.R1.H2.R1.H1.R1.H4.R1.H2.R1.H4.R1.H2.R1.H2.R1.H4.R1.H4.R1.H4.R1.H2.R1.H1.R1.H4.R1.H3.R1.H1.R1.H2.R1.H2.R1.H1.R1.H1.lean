import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35794 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3178773) (lf 111060607123476) (lf 2113540)) (node (lf 52228882915351) (lf 918829992434565166) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 9371864816135868874792) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139))) (node (node (lf 24740957921293) (lf 3522875) (lf 882790193923768346) (lf 24740957921293)) (node (lf 31338833174537) (lf 1117010366271782998) (lf 31338833174537) (lf 31338833174537)) (node (lf 963883583378350214) (lf 9372062992111659581512) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037))) (node (node (lf 114910844559501) (lf 3391859) (lf 111061815083046) (lf 114910844559501)) (node (lf 34637770743823) (lf 6715371531134182948888) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323595) (lf 882794047180668942) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 8560172032700990390284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7896026205551489900678) (lf 734173611149213724) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 8043735265026314502172) (lf 105015642742935) (lf 105015642742935)) (node (lf 14363033746) (lf 129753177489450) (lf 14363033746) (lf 14363033746)) (node (lf 15772377275) (lf 1062927584633176078) (lf 15772377275) (lf 15772377275)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 7453232285785140805654) (lf 4630683653)) (node (lf 8191210140627843104918) (lf 1080962877555081268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516153) (lf 9371846803936382615596) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 8707538817509052563464) (lf 6241869901) (lf 6241869901))) (node (node (lf 112711552966797) (lf 3227975) (lf 7305658340891777351716) (lf 112711552966797)) (node (lf 101716168319113) (lf 5829873768000938803216) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 10805583914) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892515) (lf 6124985642184786214924) (lf 1892515) (lf 1892515))) (node (node (lf 46731190542357) (lf 3416479) (lf 1044943972181000234) (lf 46731190542357)) (node (lf 3288703017) (lf 6420178592157042720796) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 882794047583322132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 666610812995141646) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7969822190145161560200) (lf 756694358199435294) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639145) (lf 8043555122140730982430) (lf 12416639145) (lf 12416639145)) (node (lf 1745093) (lf 1062957271447273505) (lf 1745093) (lf 1745093)) (node (lf 210015311880286) (lf 129751902421006) (lf 210015311880286) (lf 210015311880286)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 7305793441184017317910) (lf 40133852274697)) (node (lf 24741763391493) (lf 1080966176089964602) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105529) (lf 9371864822732938641460) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 747672307753074696) (lf 14832738461) (lf 14832738461))) (node (node (lf 96217938927759) (lf 3359055) (lf 8560172045895129923620) (lf 96217938927759)) (node (lf 26941055131685) (lf 7600833256674315042832) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 74775448141832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 693631311247785996) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 117110136316053) (lf 774708755769425936) (lf 1062958370958917682) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 7527046286976412385308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999913480378728646) (lf 88521021145114) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16913170612) (lf 8559964868217642598414) (lf 16913170612) (lf 16913170612))) (node (node (lf 102814874558603) (lf 783718705078321192) (lf 102814874558603) (lf 102814874558603)) (node (lf 11584834534455804051482) (lf 7600896314765679738910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441649815) (lf 15570575464) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 738671705568083988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261243017) (lf 3391789) (lf 8707601877799440515098) (lf 110512261243017)) (node (lf 161631833489447) (lf 1080976071694614604) (lf 161631833489447) (lf 161631833489447)) (node (lf 14228717765) (lf 9371864826031473524794) (lf 14228717765) (lf 14228717765)) (node (lf 17114587355) (lf 909801896485994504) (lf 17114587355) (lf 17114587355))) (node (node (lf 44531361898509) (lf 3211625) (lf 11140415526) (lf 44531361898509)) (node (lf 103915460010125) (lf 9298122862643030704144) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 725164211797442572) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621220008) (lf 8707610877302113878028) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 87421443301523) (lf 756694357796782104) (lf 127556503011396) (lf 87421443301523)) (node (lf 11363464596172608667668) (lf 7527109337371195686940) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965201) (lf 11007172644) (lf 7583965201) (lf 7583965201)) (node (lf 1693423836756377656) (lf 747675606287958030) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85835946946058649289785356) (lf 819749701120606252) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107381) (lf 7896161313535881281566) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 5460875831733246869512) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 1062930883167993876) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277079) (lf 7231817313704694988822) (lf 1204363)) (node (lf 34636696838159) (lf 981880387217866798) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9298122875837170237480) (lf 8523341871) (lf 8523341871)) (node (lf 14832853195) (lf 7305577260705321746440) (lf 14832853195) (lf 14832853195))) (node (node (lf 42334217805837) (lf 3440961) (lf 10335174682) (lf 42334217805837)) (node (lf 89464347826477860678565896) (lf 1117012565295038554) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 6051171644292049518604) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 107756703334442) (lf 7674638256168252850316)) (node (lf 105015105872015) (lf 7895981166252251250712) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 1062938032275816462) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399415980) (lf 8707754992490189996044) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 31337759301653) (lf 819744752848519196) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 1056810) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554170359994) (lf 8560172033800502018062) (lf 138554170359994) (lf 138554170359994)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 82466727870486) (lf 10134560903)) (node (lf 270367) (lf 900819991971561526) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 7305604282303086018568) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828892453707914) (lf 3424585) (lf 91270471270436) (lf 918828892453707914)) (node (lf 6789194545579406164104) (lf 7600761199080276983824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 725156514947497992) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 7305577262904345001996) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 3539325) (lf 1062960569982205994) (lf 46732801187861)) (node (lf 7583703081) (lf 7526983236581629083676) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 1157552657516003348) (lf 1695823) (lf 1695823)) (node (lf 1153054011597390000) (lf 7453151216593801478158) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50031738724379) (lf 819744752982736926) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 7822203200455068467230) (lf 12416622745) (lf 12416622745)) (node (lf 14564368533) (lf 17248583748) (lf 14564368533) (lf 14564368533)) (node (lf 2089183) (lf 7231799298206673846292) (lf 2089183) (lf 2089183)))) (node (node (node (lf 9740205143287027277828) (lf 3309863) (lf 7453376400973216923670) (lf 9740205143287027277828)) (node (lf 1315075283132653572) (lf 918844286085726280) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 9445588753034933305504) (lf 7896107283534492270646) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 7453232278088559411208) (lf 6376087639) (lf 6376087639))) (node (node (lf 113810124955783) (lf 3539285) (lf 8707755005684329529380) (lf 113810124955783)) (node (lf 24741897609229) (lf 7600842263873569800208) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 1157533965012746248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 84671790792716) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954862087250813074) (lf 837759150552727568) (lf 13556596786) (lf 954862087250813074)) (node (lf 3959873587) (lf 6862972507520915324956) (lf 3959873587) (lf 3959873587)) (node (lf 999913480378695822) (lf 909815645750247450) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 17114800311) (lf 6125012664882062114830) (lf 17114800311) (lf 17114800311))) (node (node (lf 120409073901723) (lf 900812295390167080) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466222637210) (lf 8855274911780210950174) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038103) (lf 5239505895649074839560) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 8560027921910960783380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652502150) (lf 3457327) (lf 7231871359099246788634) (lf 900812294652502150)) (node (lf 100617059360903) (lf 963883580894396494) (lf 100617059360903) (lf 100617059360903)) (node (lf 179225630408775) (lf 9298140900131284402234) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038111) (lf 7305793433487435923464) (lf 14967038111) (lf 14967038111))) (node (node (lf 82208726765350394861289480) (lf 3244397) (lf 1062940778772709414) (lf 82208726765350394861289480)) (node (lf 846773498580074636) (lf 6862891440528599253016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173263995018) (lf 1044923633632083980) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1941613) (lf 891789696731267084) (lf 1941613) (lf 1941613))) (node (node (lf 100615985504407) (lf 819744752580083736) (lf 8707908146763358076998) (lf 100615985504407)) (node (lf 12685058197) (lf 8855274910680699322396) (lf 12685058197) (lf 12685058197)) (node (lf 14027448465) (lf 882796797234806822) (lf 14027448465) (lf 14027448465)) (node (lf 2040025) (lf 91268994875406) (lf 2040025) (lf 2040025))) (node (node (lf 85837127663781805736230924) (lf 927836092177694764) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9150566932148176764958) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 6124958618387998687240) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 909808493555761172) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 872488965) (lf 3408153) (lf 6125057705276382412822) (lf 872488965)) (node (lf 86441664234464075638292494) (lf 1144009973803499566) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325087) (lf 9372080988917983051816) (lf 12819325087) (lf 12819325087)) (node (lf 1827035) (lf 81372987424776) (lf 1827035) (lf 1827035))) (node (node (lf 9887797121271134789636) (lf 3547567) (lf 8560181047596826542106) (lf 9887797121271134789636)) (node (lf 128104447402149) (lf 1144046257687216240) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 9371909876321398472788) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 7305550241306580729868) (lf 1810593) (lf 1810593))) (node (node (lf 10403094675) (lf 3449251) (lf 129749620244522) (lf 10403094675)) (node (lf 104465417232526) (lf 7600878297068635340824) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306155323589) (lf 17248141326) (lf 130306155323589) (lf 130306155323589)) (node (lf 1974385) (lf 111060070252556) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 927831143905607708) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 9372080982320913285148) (lf 8120639543) (lf 8120639543)) (node (lf 1531274456545656852) (lf 141303082745906) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1711438235534458940) (lf 8560181040999756775438) (lf 1711438235534458940) (lf 1711438235534458940)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 1044917583901704214) (lf 11208351879)) (node (lf 1319071) (lf 1080963977066709046) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 9371864819434403758126) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 738665108498317320) (lf 8389369885) (lf 8389369885))) (node (node (lf 43432789811215) (lf 3195211) (lf 1044925280483098660) (lf 43432789811215)) (node (lf 8560118009301034123400) (lf 6862900443329807499280) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 1157503178686709768) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645553156100) (lf 3441023) (lf 15838576682) (lf 10182981059645553156100)) (node (lf 11879702673) (lf 8043492070646436053020) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 88520752709654) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582613) (lf 5682272792713718054926) (lf 16980582613) (lf 16980582613))) (node (node (lf 1270064576834273307) (lf 927831144039825438) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16711622809) (lf 6863008537417445982238) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 1157552660871446598) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056893) (lf 6051225691885624573972) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92918464454791) (lf 3522857) (lf 111060741341206) (lf 92918464454791)) (node (lf 810742502202319010) (lf 1080973872671359048) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953868503918762827780) (lf 9371873831031705026614) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376054863) (lf 882780298319052808) (lf 6376054863) (lf 6376054863))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 8707908128071660404772) (lf 7600770206283894702214)) (node (lf 59926403964941) (lf 9371765723749927010320) (lf 59926403964941) (lf 59926403964941)) (node (lf 181424653697099) (lf 1157552656710696968) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803273) (lf 7453223273088327909388) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 30238650343447) (lf 963859940119330832) (lf 7453376426261984362564) (lf 30238650343447)) (node (lf 31339638579221) (lf 6862999529118679597084) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 1157554856941944858) (lf 5436465225) (lf 5436465225)) (node (lf 17114652855) (lf 84671925010446) (lf 17114652855) (lf 17114652855))) (node (node (lf 8043618171440365453450) (lf 963862690173468712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 7600959365160463040542) (lf 4094124061) (lf 4094124061)) (node (lf 14967038151) (lf 6124949611188743929864) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 3326259) (lf 91269800181786) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 1135020366734786638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 9150503904843137646664) (lf 127007486189767) (lf 127007486189767)) (node (lf 778333) (lf 7453376393276635529224) (lf 778333) (lf 778333))) (node (node (lf 79724190736521) (lf 3375473) (lf 8560172046994641551398) (lf 79724190736521)) (node (lf 1062952877763625100) (lf 8043483061248158040088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132458688581) (lf 10805673996) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 882782497342373900) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 927831143637172248) (lf 127556905664586) (lf 118209782161559)) (node (lf 31339772796967) (lf 7896107269240841109532) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 1157554857747251238) (lf 16174948553) (lf 16174948553)) (node (lf 16711884985) (lf 909805195020812302) (lf 16711884985) (lf 16711884985))) (node (node (lf 103914386137229) (lf 1080958479508570156) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 7822203205952626606120) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 7305550239107557474312) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 7305793440084505690132) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1409392645) (lf 3522841) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 87421577519247) (lf 927840490224205876) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325175) (lf 8043618180232095678508) (lf 17114325175) (lf 17114325175)) (node (lf 14698504347) (lf 7231799291609604079624) (lf 14698504347) (lf 14698504347))) (node (node (lf 112711552835723) (lf 3293509) (lf 8707908122574102265882) (lf 112711552835723)) (node (lf 128105521160359) (lf 6420151563962208682000) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 9372063014101892137072) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105553) (lf 78074720927756) (lf 2105553) (lf 2105553))) (node (node (lf 1269907) (lf 3187075) (lf 1044942872669356074) (lf 1269907)) (node (lf 3288719405) (lf 7896134288639582126104) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 88520618491924) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132188794928) (lf 5534689832924518449166) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 6789122479188201341064) (lf 1080953531236483100) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541145) (lf 7895963155152276619294) (lf 3825541145) (lf 3825541145)) (node (lf 14564368533) (lf 1157533969039278148) (lf 14564368533) (lf 14564368533)) (node (lf 2072813) (lf 8707773007988211138574) (lf 2072813) (lf 2072813)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 891795194289471510) (lf 13356032135)) (node (lf 1351843) (lf 918836589504331834) (lf 1351843) (lf 1351843)) (node (lf 1548449) (lf 9298086850338686091310) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 7453223270889304653832) (lf 14832853149) (lf 14832853149))) (node (node (lf 1216014783430770703) (lf 3342667) (lf 909817289648783396) (lf 1216014783430770703)) (node (lf 163830319906859) (lf 8043492064049366286352) (lf 163830319906859) (lf 163830319906859)) (node (lf 119310502109321) (lf 725162012505718792) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 7231799293808627335180) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 734170311808974864) (lf 1062957271447273522) (lf 117108525670547)) (node (lf 16174686381) (lf 9371657643955939688476) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 1157554856673509398) (lf 122609439695047) (lf 122609439695047)) (node (lf 16913465556) (lf 675618012786769934) (lf 16913465556) (lf 16913465556))) (node (node (lf 102815008792731) (lf 1116982328389730334) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064487963) (lf 8043600158137004769310) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384967) (lf 1062960573539254346) (lf 14564384967) (lf 14564384967)) (node (lf 2105597) (lf 7453178241490100633620) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261111943) (lf 3260715) (lf 738675004102967322) (lf 110512261111943)) (node (lf 1368103) (lf 927853684363739212) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 9372026953419035902006) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 1062924286098227208) (lf 6375989279) (lf 6375989279))) (node (node (lf 7600842271574514024582) (lf 3473761) (lf 891803990382428198) (lf 7600842271574514024582)) (node (lf 90673421238059478307602444) (lf 7600977371862391160848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129206509478091) (lf 17248092168) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465800) (lf 747674507313201164) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1252030385236410391) (lf 1134996725959720976) (lf 8560199085085080240196) (lf 1252030385236410391)) (node (lf 31339638464533) (lf 8043600157037493141532) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965261) (lf 882795697723179044) (lf 7583965261) (lf 7583965261)) (node (lf 139654621479094) (lf 7453223274187839537166) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 33537051025429) (lf 1134999476013858856) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 8043699237328807100446) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 7305541231908302716936) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 882786895388819476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 909811796654784651) (lf 3359031) (lf 909811792090578970) (lf 909811796654784651)) (node (lf 26940786663461) (lf 1135023665269669972) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007083520135) (lf 9150666034429723279432) (lf 127007083520135) (lf 127007083520135)) (node (lf 729169) (lf 8560199052099731406856) (lf 729169) (lf 729169))) (node (node (lf 114908697059465) (lf 3482023) (lf 8707755006783841157158) (lf 114908697059465)) (node (lf 26941189349391) (lf 7379409281792660979736) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 725164211931660302) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399271468) (lf 1062926485121548300) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 6715326495144419672198) (lf 1080953530968047640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 8043699236229295472668) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602709) (lf 107762944606250) (lf 14698602709) (lf 14698602709)) (node (lf 16980467931) (lf 882783596854001678) (lf 16980467931) (lf 16980467931))) (node (node (lf 8117414157133615890572) (lf 810743601377476654) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341815) (lf 8043618178033072422952) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 78074452492296) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 7453376399873705295892) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1138823) (lf 3277077) (lf 127553281785876) (lf 1138823)) (node (lf 34636696870927) (lf 927837191689322542) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 7822347321140702724136) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 666607514460258312) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 42333143965709) (lf 3350935) (lf 891797393312727066) (lf 42333143965709)) (node (lf 57727112241161) (lf 1135024764781297750) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177416278150) (lf 9298113888429124780108) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1827033) (lf 129751499767816) (lf 1827033) (lf 1827033))) (node (node (lf 114910844559497) (lf 3424627) (lf 8707908129171172032550) (lf 114910844559497)) (node (lf 11142112670088899674126) (lf 7822176175558769311768) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 114912724082829) (lf 909815644944941070) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 107761535320076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551422750854) (lf 756694358065217564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292327) (lf 9298113862040845713436) (lf 12819292327) (lf 12819292327)) (node (lf 14631469202) (lf 141303082745898) (lf 14631469202) (lf 14631469202)) (node (lf 139654890078426) (lf 9529868302) (lf 139654890078426) (lf 139654890078426)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 8560036930209727168534) (lf 4630814725)) (node (lf 8191210140627843104910) (lf 1116991674574110772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 9371864818334892130348) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 82472499068936) (lf 8389369947) (lf 8389369947))) (node (node (lf 774704907479523466) (lf 3260743) (lf 7453232293481722200100) (lf 774704907479523466)) (node (lf 128105521160357) (lf 6420169578360718196752) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 108862456733766) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 666609713483513868) (lf 1925283) (lf 1925283))) (node (node (lf 29138736029701) (lf 3441021) (lf 1062958370958917674) (lf 29138736029701)) (node (lf 3288702993) (lf 6641539521041959993372) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 1157532866306408468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 666610813532012558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 774708756708950046) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 6715398556030482104350) (lf 12416639129) (lf 12416639129)) (node (lf 14295802005) (lf 1062957275004371012) (lf 14295802005) (lf 14295802005)) (node (lf 210015311880254) (lf 6051207677487115059220) (lf 210015311880254) (lf 210015311880254)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 7453367393773962166294) (lf 40134926016521)) (node (lf 29140078338053) (lf 1116994973108994106) (lf 29140078338053) (lf 29140078338053)) (node (lf 1450145) (lf 9372026952319524274228) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 747672308289945608) (lf 16980353181) (lf 16980353181))) (node (node (lf 113810124972175) (lf 3539279) (lf 8707745998485074772004) (lf 113810124972175)) (node (lf 26941055131661) (lf 6715398548333900709904) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 882794046778015752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 7231817308207136849932) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 117110136348821) (lf 783715955024183312) (lf 13288128562) (lf 117110136348821)) (node (lf 32439284441139) (lf 8043555121041219354652) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 84665751052314) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138555109834932) (lf 8707538820807587446798) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 120407060603019) (lf 810740302842593320) (lf 120407060603019) (lf 120407060603019)) (node (lf 11584834534455803985946) (lf 7822257243650597011486) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384919) (lf 17248878696) (lf 14564384919) (lf 14564384919)) (node (lf 3195139) (lf 738671706104954900) (lf 3195139) (lf 3195139)))) (node (node (node (lf 756688309946753158) (lf 3457325) (lf 90170288537626) (lf 756688309946753158)) (node (lf 161631833538599) (lf 1117004868713644108) (lf 161631833538599) (lf 161631833538599)) (node (lf 14228750533) (lf 8043735281518988918842) (lf 14228750533) (lf 14228750533)) (node (lf 14967070879) (lf 1044909887320375304) (lf 14967070879) (lf 14967070879))) (node (node (lf 26939175854089) (lf 3309929) (lf 882796790993535014) (lf 26939175854089)) (node (lf 130304812884133) (lf 9372026932528314974224) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173398221003) (lf 738678858970333196) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1941739) (lf 91268860657676) (lf 1941739) (lf 1941739))) (node (node (lf 100615582834835) (lf 774708756306296856) (lf 129755526299716) (lf 100615582834835)) (node (lf 12416622757) (lf 7822257242551085383708) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 91270269976614) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070709319761976) (lf 7453232281387094294542) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127537679366701088780) (lf 837764099630121004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 8043735266125826129950) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 5534662808028219293704) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 9932455956) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335435) (lf 3293463) (lf 7305604289999667413014) (lf 1335435)) (node (lf 52231030431767) (lf 1080959579020197934) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341855) (lf 9371909852132142661672) (lf 8523341855) (lf 8523341855)) (node (lf 1810651) (lf 7453151213295266594824) (lf 1810651) (lf 1810651))) (node (node (lf 9887652997286160605188) (lf 3473729) (lf 7305793443383040573466) (lf 9887652997286160605188)) (node (lf 97318121824421) (lf 1135026963804553306) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 9372081008709192351820) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 639588115719241740) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 108856349179946) (lf 7674638256168252850312)) (node (lf 855780697969049742) (lf 7600842268271616311320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629963) (lf 1157554856136638478) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218401956012) (lf 108861046964236) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 48929945346069) (lf 837759151358033948) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655861) (lf 9298140883638609985564) (lf 3825655861) (lf 3825655861)) (node (lf 51132995510293) (lf 107756703334433) (lf 51132995510293) (lf 51132995510293)) (node (lf 139653681987770) (lf 8707745986390446866446) (lf 139653681987770) (lf 139653681987770)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 882787994900447254) (lf 11208302727)) (node (lf 270365) (lf 918834390481076278) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 7600878309163263246382) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 8559982879317617229832) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828892453732493) (lf 3457353) (lf 882795691481841700) (lf 918828892453732493)) (node (lf 8560118009301034123428) (lf 8043483056850111528976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 630578723279699976) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 7453151215494289850380) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 13556596778) (lf 10182836931263069331460)) (node (lf 7583703057) (lf 7600770212876601507868) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139655) (lf 1157554856539291668) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011328954544) (lf 8559955861018387841038) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50031738740763) (lf 837759151492251678) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 8043564129339985739806) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 909835987185123398) (lf 14832804037) (lf 14832804037)) (node (lf 2089151) (lf 7305586274501646270484) (lf 2089151) (lf 2089151)))) (node (node (node (lf 9740205152083120300036) (lf 3326247) (lf 8560181045397803286550) (lf 9740205152083120300036)) (node (lf 1315079681179164676) (lf 927851485340483656) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 8560036922513145774088) (lf 6376087631) (lf 6376087631))) (node (node (lf 113811198697607) (lf 3359063) (lf 108862657576996) (lf 113811198697607)) (node (lf 59926403964965) (lf 7822203192758487072784) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 909815644542287880) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 738667307521572876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087519248530) (lf 900809545336029200) (lf 1062977062656868402) (lf 954862087519248530)) (node (lf 1378133375436881971) (lf 7527055294175667142684) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 999912930287337614) (lf 1044923634571608090) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16711999703) (lf 7231817309306648477710) (lf 16711999703) (lf 16711999703))) (node (node (lf 8043492070650799079562) (lf 918826693899681832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548349) (lf 9150422816960100646942) (lf 1548349) (lf 1548349)) (node (lf 1761479) (lf 5460866824533992112136) (lf 1761479) (lf 1761479)) (node (lf 3260675) (lf 8707601874500905631764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900812294652559497) (lf 3195187) (lf 7305658335394219212826) (lf 900812294652559497)) (node (lf 127005875364007) (lf 981897979403911246) (lf 127005875364007) (lf 127005875364007)) (node (lf 179226167279687) (lf 9371927876426256826426) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587343) (lf 7453367386077380771848) (lf 17114587343) (lf 17114587343))) (node (node (lf 82209907429036952849072140) (lf 3309933) (lf 11140481062) (lf 82209907429036952849072140)) (node (lf 1062952877965025444) (lf 7379400274593406222360) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1053962173398212746) (lf 1157552656979132428) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930637) (lf 909804095509184524) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171548823) (lf 837759151089598488) (lf 127556637229126) (lf 118208171548823)) (node (lf 12148056213) (lf 9150422815860589019164) (lf 12148056213) (lf 12148056213)) (node (lf 14027432137) (lf 882796795087323174) (lf 14027432137) (lf 14027432137)) (node (lf 2039993) (lf 78068681359374) (lf 2039993) (lf 2039993))) (node (node (lf 86322065875085) (lf 954857689941966892) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 9298140884738121613342) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 639585916695986184) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 1044916484390141972) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1409359877) (lf 3424537) (lf 7231862349700968775702) (lf 1409359877)) (node (lf 86441664369572614550798358) (lf 819754099167117364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 7527055302971760164908) (lf 17114325179) (lf 17114325179)) (node (lf 14967070923) (lf 6051207670890045292552) (lf 14967070923) (lf 14967070923))) (node (node (lf 95117487743115) (lf 3178821) (lf 8707755000186771390490) (lf 95117487743115)) (node (lf 97318121824393) (lf 1135043456478969976) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745223) (lf 9372026969911710318676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1777873) (lf 7453124193896525578252) (lf 1777873) (lf 1777873))) (node (node (lf 1220755) (lf 3473785) (lf 409642) (lf 1220755)) (node (lf 855780697969049742) (lf 9371765728147973521432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 725164212334313492) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 8707908114877520871436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84122774184073) (lf 954852741669879836) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 6715371534432717832222) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429617172) (lf 409633) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1711438235534327868) (lf 8707754993589701623822) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 1062931982679621654) (lf 13355835527)) (node (lf 1319069) (lf 1135007172595253302) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 7822347324439237607470) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 738665109035188232) (lf 14832853205) (lf 14832853205))) (node (node (lf 43433863553039) (lf 3244363) (lf 11006197796) (lf 43433863553039)) (node (lf 8560118009301034107016) (lf 7379409277394614468624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 725160912994074632) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 6051207673089068548108) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3473791) (lf 891820483057057842) (lf 99516071190675)) (node (lf 16174686383) (lf 8855148809891132719132) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 882794047717539862) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980582581) (lf 6051207674188580175886) (lf 16980582581) (lf 16980582581))) (node (node (lf 1270064576834289691) (lf 963859941058854942) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9150418326558640242840) (lf 7379517371482252951582) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232641372183) (lf 1157554859894734918) (lf 52232641372183) (lf 52232641372183)) (node (lf 1056889) (lf 6125012668180596998164) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110510650499207) (lf 3162411) (lf 127553416003606) (lf 110510650499207)) (node (lf 94569275629730) (lf 1117002669690388552) (lf 94569275629730) (lf 94569275629730)) (node (lf 1459208065542299652) (lf 9371900852629469298742) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604055) (lf 891787497708011528) (lf 8523604055) (lf 8523604055))) (node (node (lf 7600842263877932630150) (lf 3375457) (lf 127554355527716) (lf 7600842263877932630150)) (node (lf 59926403915789) (lf 8043618164838932889616) (lf 59926403915789) (lf 59926403915789)) (node (lf 181425459003467) (lf 1157554855733985288) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905372803241) (lf 8707601870102859120652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47830836387863) (lf 981874338628845584) (lf 8560181070686570725444) (lf 47830836387863)) (node (lf 33538661834789) (lf 8043591149838238384156) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965263) (lf 10805788698) (lf 7583965263) (lf 7583965263)) (node (lf 17114521783) (lf 6125057700878335901710) (lf 17114521783) (lf 17114521783))) (node (node (lf 8043618172539877081226) (lf 981877088682983464) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107771) (lf 7896107270340352737310) (lf 8389107771) (lf 8389107771)) (node (lf 14967038103) (lf 630578717441228808) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 8560036929110215540756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10403045515) (lf 3375413) (lf 84665751126042) (lf 10403045515)) (node (lf 8486322021408760414342) (lf 1144027565989544014) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113812943986823) (lf 9298077857433082495048) (lf 113812943986823) (lf 113812943986823)) (node (lf 778329) (lf 8560181037701221892104) (lf 778329) (lf 778329))) (node (node (lf 97316511015053) (lf 3408241) (lf 8707745999584586399782) (lf 97316511015053)) (node (lf 8707709976289488437388) (lf 6198817661073102192664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 725160913396727822) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868428) (lf 891789696731332620) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615985488019) (lf 954852741401444376) (lf 129755928952906) (lf 100615985488019)) (node (lf 31339772698647) (lf 8043681221830785957916) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 11141390374) (lf 14027399313) (lf 14027399313)) (node (lf 17114833131) (lf 1044913185855193102) (lf 17114833131) (lf 17114833131))) (node (node (lf 8117288054694580748428) (lf 1116987276527599660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 7896026211044618059816) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 7453124191697502322696) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 2483134469) (lf 3244315) (lf 90170020102166) (lf 2483134469)) (node (lf 122606218076311) (lf 954862087988478004) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 7527172396562072010796) (lf 12819226783) (lf 12819226783)) (node (lf 1794203) (lf 7305586267904576503816) (lf 1794203) (lf 1794203))) (node (node (lf 95118293082253) (lf 3342661) (lf 127553684439066) (lf 95118293082253)) (node (lf 128104447402121) (lf 7600743184681767469072) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 9372081028500401651824) (lf 57730333745221) (lf 57730333745221)) (node (lf 1712289) (lf 5534689831825006821388) (lf 1712289) (lf 1712289))) (node (node (lf 1220629) (lf 3219847) (lf 1062957271447273514) (lf 1220629)) (node (lf 3288719401) (lf 9298122867041077215256) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 81367216168980) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161131920359472) (lf 5682263785514463297550) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7969714099905612644488) (lf 1116982328255512604) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639529) (lf 8043537107742221467678) (lf 8120639529) (lf 8120639529)) (node (lf 14832804037) (lf 909834887673495620) (lf 14832804037) (lf 14832804037)) (node (lf 2072797) (lf 111060204470286) (lf 2072797) (lf 2072797)))) (node (node (node (lf 1122313) (lf 3260709) (lf 1044917583901769750) (lf 1122313)) (node (lf 1368227) (lf 927843788759089210) (lf 1368227) (lf 1368227)) (node (lf 2105533) (lf 9372026949020989390894) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 8560027915313891016712) (lf 14832804045) (lf 14832804045))) (node (node (lf 87420906365067) (lf 3391821) (lf 11006263332) (lf 87420906365067)) (node (lf 163831125213227) (lf 6420241635954756255760) (lf 163831125213227) (lf 163831125213227)) (node (lf 128106595131529) (lf 725164211529007112) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 82472767504396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283283) (lf 734172510832263184) (lf 13153894450) (lf 117110136283283)) (node (lf 11879653521) (lf 6862945485923151052828) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 10805755926) (lf 113813078204559) (lf 113813078204559)) (node (lf 16913465524) (lf 7231799294908138962958) (lf 16913465524) (lf 16913465524))) (node (node (lf 120407194837147) (lf 1134996726899245086) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064422427) (lf 9371765731446508404766) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777879) (lf 13557309514) (lf 1777879) (lf 1777879)) (node (lf 2105593) (lf 8559982885914686996500) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 738675004639838234) (lf 92919001391241)) (node (lf 30239724216359) (lf 954875282128011340) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561924391109) (lf 9372062982216054931510) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 9127149576) (lf 8523603999) (lf 8523603999))) (node (node (lf 1187857) (lf 3490145) (lf 909818389160345638) (lf 1187857)) (node (lf 97318390243469) (lf 9371864802941729341456) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455051) (lf 725160913262510092) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465768) (lf 7231871351402665394188) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1252047977422454807) (lf 1144003925214478352) (lf 8707773037675025088580) (lf 1252047977422454807)) (node (lf 33538661720085) (lf 9297978754052024352796) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 909817295487451172) (lf 5436448785) (lf 5436448785)) (node (lf 136354878636214) (lf 8560027918612425900046) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 51129237069845) (lf 1144006675268616232) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094009373) (lf 9371864810638310735902) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 8559919828922833928200) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 891794094777778196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 3359035) (lf 1044919782924959770) (lf 1155085)) (node (lf 31338833174565) (lf 1144030864524427348) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023109831) (lf 9298239987019668127816) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056857) (lf 8707773004689676255240) (lf 1056857) (lf 1056857))) (node (node (lf 114910844559503) (lf 3506545) (lf 108862791794726) (lf 114910844559503)) (node (lf 26941189316623) (lf 7600770210677578252312) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 738678859104550926) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 9395650572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7895918115861830975622) (lf 1116982327987077144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579666835947542) (lf 9298077833243826683932) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14430150803) (lf 111055640805409) (lf 14430150803) (lf 14430150803)) (node (lf 16980336827) (lf 891790796242960398) (lf 16980336827) (lf 16980336827))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 7527172394363048755240) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 5534689829625983565832) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 8560181044298291658772) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1204359) (lf 3293461) (lf 129752305074196) (lf 1204359)) (node (lf 52228882915343) (lf 954858789453594670) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 9371873823335123632168) (lf 8523341879) (lf 8523341879)) (node (lf 1558297154291458074) (lf 666607514997129224) (lf 1558297154291458074) (lf 1558297154291458074))) (node (node (lf 42334217707533) (lf 3375425) (lf 1044919782925025306) (lf 42334217707533)) (node (lf 57727112224777) (lf 1144031964036055126) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789254) (lf 9371927886321861476428) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1827025) (lf 5460875833932270125068) (lf 1827025) (lf 1827025))) (node (node (lf 6493974569610265067656) (lf 3473779) (lf 127554489745446) (lf 6493974569610265067656)) (node (lf 11142112670088899641358) (lf 7895963151853741735960) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849541) (lf 1044923633766301710) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 7453376395475658784780) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 774708756574732316) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 9298122869240100470812) (lf 12282290327) (lf 12282290327)) (node (lf 14631485586) (lf 344097) (lf 14631485586) (lf 14631485586)) (node (lf 139654890078394) (lf 7305793436785970806798) (lf 139654890078394) (lf 139654890078394)))) (node (node (node (lf 78582687194285503361908741) (lf 3473693) (lf 8707610882799672016918) (lf 78582687194285503361908741)) (node (lf 8191210140627843072142) (lf 1135006073083625524) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 9298122878036193493036) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 6051225685288554807304) (lf 6241869853) (lf 6241869853))) (node (node (lf 918820095555379338) (lf 3293511) (lf 8560036937906308562980) (lf 918820095555379338)) (node (lf 128104447385737) (lf 6715317483540607893520) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 141302814277665) (lf 119310502125765) (lf 119310502125765)) (node (lf 15705358498) (lf 666609714020384780) (lf 15705358498) (lf 15705358498))) (node (node (lf 46732801155093) (lf 3473789) (lf 13288128554) (lf 46732801155093)) (node (lf 7583703085) (lf 6715326497336932417564) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 909815645347594260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153054011597586640) (lf 7231790287708884205582) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 32437673631771) (lf 783715955963707422) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 7379481342685233922078) (lf 16711622839) (lf 16711622839)) (node (lf 1745045) (lf 1157554859760517188) (lf 1745045) (lf 1745045)) (node (lf 1720445434923302974) (lf 6124994653782087483412) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 8560172038198548529174) (lf 40134926082057)) (node (lf 10773132750418941878276) (lf 1135009371618508858) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 2105521) (lf 8043618185729653817398) (lf 2105521) (lf 2105521)) (node (lf 9298154428528259072156) (lf 7231871349203642138632) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 113811198713999) (lf 3391829) (lf 107763145932836) (lf 113811198713999)) (node (lf 59926672416811) (lf 7379481334988652527632) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 1157532865501102088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 8559982881516640485388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 810733705035423890) (lf 810737552788455440) (lf 1044946171204288562) (lf 810733705035423890)) (node (lf 3691421747) (lf 8855211860285916020764) (lf 3691421747) (lf 3691421747)) (node (lf 936862535504150670) (lf 84671052791834) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114800359) (lf 82472901722126) (lf 17114800359) (lf 17114800359))) (node (node (lf 120409073885339) (lf 819747502097350696) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 7896044219945569435678) (lf 12685107355) (lf 12685107355)) (node (lf 14967038151) (lf 15839010924) (lf 14967038151) (lf 14967038151)) (node (lf 3219847) (lf 7231862348601457147924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900803498022609030) (lf 3506477) (lf 747682203357724698) (lf 900803498022609030)) (node (lf 100617059377319) (lf 1135019267223158860) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 1062924286098292744) (lf 14967038159) (lf 14967038159))) (node (node (lf 44531361898505) (lf 3342697) (lf 891803990382493734) (lf 44531361898505)) (node (lf 130303739076749) (lf 5829873772398985314328) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300426) (lf 882794047046451212) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906726091) (lf 76969169731596) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 783715955561054232) (lf 8707773038774536716358) (lf 118207768879251)) (node (lf 12416622741) (lf 7896044218846057807900) (lf 12416622741) (lf 12416622741)) (node (lf 14027448521) (lf 141298384584742) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070709319761976) (lf 8560036925811680657422) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736280084) (lf 900814494413422636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 8043744273325080887326) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 5682236760618164142088) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 882786895388885012) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 8707556839604143472662) (lf 1335443)) (node (lf 52231030431759) (lf 1116988376039227438) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325111) (lf 9372026945722454507560) (lf 12819325111) (lf 12819325111)) (node (lf 14832853195) (lf 8559955857719852957704) (lf 14832853195) (lf 14832853195))) (node (node (lf 9887797112474236461060) (lf 3506497) (lf 8560172040397571784730) (lf 9887797112474236461060)) (node (lf 101716168335525) (lf 1117024659922944112) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 9372026966613175435342) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 639588116256112652) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 111055640870954) (lf 7674638256168252833928)) (node (lf 104465417232550) (lf 7379508360984463310872) (lf 104465417232550) (lf 104465417232550)) (node (lf 121509793849485) (lf 9529729038) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135037413930401964) (lf 8560199054298754662412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84628054252200188107210772) (lf 900809546141335580) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 9371927859933582409756) (lf 3825655849) (lf 3825655849)) (node (lf 1531274456747122756) (lf 107762944606258) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 2072701) (lf 107761669537806) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 891795194289405974) (lf 13355786375)) (node (lf 270361) (lf 927841589735833654) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 8043618181331607306286) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 84671522357256) (lf 8389369933) (lf 8389369933))) (node (node (lf 1171471) (lf 3539273) (lf 891802890870800420) (lf 1171471)) (node (lf 8560081976655523119240) (lf 6198817656675055681552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 1157502079175065608) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892551) (lf 8559955859918876213260) (lf 1892551) (lf 1892551))) (node (node (lf 10182981046451145187332) (lf 3383707) (lf 1062977062656868394) (lf 10182981046451145187332)) (node (lf 11879702701) (lf 7822131141761518780444) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 10805739540) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818463007429755056) (lf 8707529813608332689422) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270046982769180699) (lf 900809546275553310) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416524441) (lf 6862999530218191224862) (lf 12416524441) (lf 12416524441)) (node (lf 14295802005) (lf 1157536168196784198) (lf 14295802005) (lf 14295802005)) (node (lf 2105473) (lf 7453160227091591118868) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152083657170948) (lf 3424553) (lf 8707754997987748134934) (lf 9740205152083657170948)) (node (lf 1315079681447600132) (lf 963880282359513160) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 91268592222216) (lf 8523604059) (lf 8523604059))) (node (node (lf 113811198828687) (lf 3424599) (lf 8707773020082839044132) (lf 113811198828687)) (node (lf 33538124898317) (lf 6863008529720864587792) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033081294923) (lf 1044923633363648520) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915945) (lf 7231862344203410636812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 954862087519273109) (lf 918823943845543952) (lf 15570108466) (lf 954862087519273109)) (node (lf 1482805) (lf 7600842270470639566876) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1157552657918656538) (lf 1712209) (lf 1712209)) (node (lf 16711868599) (lf 7305604285601620901902) (lf 16711868599) (lf 16711868599))) (node (node (lf 8043618172539944263826) (lf 927833893154439208) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094124085) (lf 9297996769550045495326) (lf 4094124085) (lf 4094124085)) (node (lf 14430036119) (lf 5534653800828964536328) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 90169885884436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3277107) (lf 8560036932408750424090) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 1080977171206242382) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 179226167328839) (lf 9372026955618059157562) (lf 179226167328839) (lf 179226167328839)) (node (lf 14966972575) (lf 8560172030501967134728) (lf 14966972575) (lf 14966972575))) (node (node (lf 82209907429036952849072136) (lf 3342701) (lf 7305793449980110340134) (lf 82209907429036952849072136)) (node (lf 1062946280693858444) (lf 7526974227183351070744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 1062938032141598732) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1062926485121482764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834823) (lf 900809545872900120) (lf 129755660517446) (lf 100615582834823)) (node (lf 846777897163456660) (lf 9297996768450533867548) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16174948557) (lf 1157532867514368038) (lf 16174948557) (lf 16174948557)) (node (lf 16712016057) (lf 882783596853936142) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914386186389) (lf 963864889196724268) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091061) (lf 9371927861033094037534) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 639585917232857096) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 1062930883168059412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 2483101701) (lf 3473689) (lf 7305649325995941199894) (lf 2483101701)) (node (lf 86441664369572614550798350) (lf 900818892459933748) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 9371765739143089799212) (lf 12819292335) (lf 12819292335)) (node (lf 14967070875) (lf 6124994647185017716744) (lf 14967070875) (lf 14967070875))) (node (node (lf 95118293049483) (lf 3195205) (lf 108861986488346) (lf 95118293049483)) (node (lf 128104984289447) (lf 1144052854756982908) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964745) (lf 9372026971011221946454) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105561) (lf 8559928838321111941132) (lf 2105561) (lf 2105561))) (node (node (lf 10403111059) (lf 3506553) (lf 891820483057057834) (lf 10403111059)) (node (lf 104465350049934) (lf 8043618169236979400728) (lf 104465350049934) (lf 104465350049934)) (node (lf 130306155323533) (lf 738678859507204116) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695729) (lf 127552744914956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119307280507029) (lf 963859940924637212) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 6862945487022662680606) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 1318962) (lf 14564368581) (lf 14564368581)) (node (lf 14020102025498287898684) (lf 108861181181966) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 10066673686) (lf 11208417415)) (node (lf 1319065) (lf 1144014371850010678) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 8855364992568851546158) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 7231862342004387381256) (lf 14832853197) (lf 14832853197))) (node (node (lf 43433863667727) (lf 3260747) (lf 882795691481907236) (lf 43433863667727)) (node (lf 32438747504683) (lf 7526983229984559317008) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 666607520298729480) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 6124994649384040972300) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108257235091) (lf 3506559) (lf 909834881834975282) (lf 117108257235091)) (node (lf 11879686313) (lf 9150296715071022415900) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 1044917585579933718) (lf 114912858300559) (lf 114912858300559)) (node (lf 16711852213) (lf 6124994650483552600078) (lf 16711852213) (lf 16711852213))) (node (node (lf 87421711769747) (lf 981874339568369694) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 7527091324072197799966) (lf 1531963) (lf 1531963)) (node (lf 1540282755513507862) (lf 13288874054) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1056881) (lf 7231817312605183361044) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001325703) (lf 3195179) (lf 129752439291926) (lf 92919001325703)) (node (lf 98967322140834) (lf 1135017068199903304) (lf 98967322140834) (lf 98967322140834)) (node (lf 1459212463588810756) (lf 9371909859828724056118) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054815) (lf 909801896485928968) (lf 6376054815) (lf 6376054815))) (node (node (lf 7600842271574581174410) (lf 3408225) (lf 129753378816036) (lf 7600842271574581174410)) (node (lf 59927477723149) (lf 7600959357463881646096) (lf 59927477723149) (lf 59927477723149)) (node (lf 181425459019851) (lf 10805641224) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789159081) (lf 90169349013516) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447000599) (lf 1080953530431176720) (lf 8707755023276515573828) (lf 47832447000599)) (node (lf 33538661834773) (lf 6863008536317934354460) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465169) (lf 1157516374705487908) (lf 5436465169) (lf 5436465169)) (node (lf 139654621610198) (lf 738668407033200654) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 8043681222930297585694) (lf 4094074925) (lf 4094074925)) (node (lf 14430036119) (lf 630578717978099720) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 91269397528596) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3391797) (lf 882790193923702810) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 963886879429279828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9371864833728054919240) (lf 127008023060679) (lf 127008023060679)) (node (lf 778321) (lf 8707754990291166740488) (lf 778321) (lf 778321))) (node (node (lf 114908697059469) (lf 3441009) (lf 107763280150566) (lf 114908697059469)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1157506477624295438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639371844329504812) (lf 909804095509250060) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118208171532423) (lf 963859940656201752) (lf 129757942218856) (lf 118208171532423)) (node (lf 34638307680295) (lf 9150485866255372320796) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 3355787297) (lf 16174948497) (lf 16174948497)) (node (lf 17114833115) (lf 1062927584633110542) (lf 17114833115) (lf 17114833115))) (node (node (lf 8117414157133615939732) (lf 1135001675037114412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298010295745849426076) (lf 9297978760649094119464) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368585) (lf 8559928836122088685576) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 8560172037099036901396) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 4630618117) (lf 3277083) (lf 7231871356900223533078) (lf 4630618117)) (node (lf 105014031999119) (lf 963869287243235380) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 9150485875051465343020) (lf 17114325167) (lf 17114325167)) (node (lf 14698504347) (lf 7453160220494521352200) (lf 14698504347) (lf 14698504347))) (node (node (lf 112710479126669) (lf 3162439) (lf 129752707727386) (lf 112710479126669)) (node (lf 97318121808009) (lf 7822104113566684741648) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 88519813898248) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445732885817342951584) (lf 5682263784414951669772) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 15944596496389) (lf 3375485) (lf 13153894442) (lf 15944596496389)) (node (lf 3288719377) (lf 9372026936926361485336) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 81372517908500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279994892218925104) (lf 6051198666989325418510) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7969822190145161576596) (lf 1134996726765027356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639513) (lf 6862963501421172195358) (lf 8120639513) (lf 8120639513)) (node (lf 1810645) (lf 1157536168062566468) (lf 1810645) (lf 1810645)) (node (lf 2072765) (lf 8707908115977032499214) (lf 2072765) (lf 2072765)))) (node (node (node (lf 13745036271621) (lf 3309861) (lf 1062931982679687190) (lf 13745036271621)) (node (lf 1351717) (lf 963872585778118714) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 9371765743541136310324) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 8707601867903835865096) (lf 16980353237) (lf 16980353237))) (node (node (lf 113809185431691) (lf 3457357) (lf 7305793448880598712356) (lf 113809185431691)) (node (lf 163831125229611) (lf 6862963493724590800912) (lf 163831125229611) (lf 163831125229611)) (node (lf 128107132035209) (lf 738678858701897736) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098120) (lf 6051225687487578062860) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 99516339658901) (lf 734173610343907344) (lf 909835981346619442) (lf 99516339658901)) (node (lf 16174686377) (lf 8043537106642709839900) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 17248206870) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555109834932) (lf 7305586271203111387150) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 102814874558611) (lf 1144003926154002462) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115755) (lf 7379535385880762466334) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384919) (lf 17248632906) (lf 14564384919) (lf 14564384919)) (node (lf 2105585) (lf 84672327663636) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187435657) (lf 3326251) (lf 7231862351899992031258) (lf 110511187435657)) (node (lf 1324087980348211239) (lf 963882481382768716) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 116561924391109) (lf 9372080996614564446262) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070935) (lf 882780298319118344) (lf 14967070935) (lf 14967070935))) (node (node (lf 9346855575561) (lf 3514795) (lf 1044926379994726438) (lf 9346855575561)) (node (lf 130304007577765) (lf 7822347307946563190800) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314784459) (lf 666609719321985036) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992019110232232) (lf 7305658327697637818380) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1252047979033067543) (lf 734172511369134104) (lf 111063828348996) (lf 1252047979033067543)) (node (lf 93089501971846011145191444) (lf 9371765730346996776988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965257) (lf 1157552658589745188) (lf 7583965257) (lf 7583965257)) (node (lf 139653413519542) (lf 8707601871202370748430) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 33537051025421) (lf 783720904101576748) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 7822347315643144585246) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 8707493781512778776584) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 909808493555695636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 15944059559941) (lf 3391803) (lf 1062934181702877210) (lf 15944059559941)) (node (lf 22542605918217) (lf 981902377450422358) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393151111) (lf 9372026963314640552008) (lf 118211393151111) (lf 118211393151111)) (node (lf 729121) (lf 111059801817096) (lf 729121) (lf 729121))) (node (node (lf 97316510998665) (lf 3539313) (lf 8560199068592405823526) (lf 97316510998665)) (node (lf 34637770743847) (lf 7895918115857467949080) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 88520215838734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 7305793435686459179020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026205551489900690) (lf 1134996726496591896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639143) (lf 9371864809538799108124) (lf 12416639143) (lf 12416639143)) (node (lf 14698586259) (lf 111061479538730) (lf 14698586259) (lf 14698586259)) (node (lf 17114685659) (lf 909805195020877838) (lf 17114685659) (lf 17114685659))) (node (node (lf 17044242358287) (lf 837765199141748782) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 5682263782215928414216) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 8707754996888236507156) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1335431) (lf 3211543) (lf 6051225692985136201750) (lf 1335431)) (node (lf 52231030431771) (lf 963865988708352046) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9371900844932887904296) (lf 4228243487) (lf 4228243487)) (node (lf 12765570287955624935450) (lf 7231790284410349322248) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 42333143932933) (lf 3408193) (lf 1062934181702942746) (lf 42333143932933)) (node (lf 89464347826477860678582280) (lf 1080983768276009050) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035945575865442438) (lf 9372026965513663807564) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105567) (lf 5534662810227242549260) (lf 2105567) (lf 2105567))) (node (node (lf 7674566190327676371080) (lf 3539315) (lf 129753513033766) (lf 7674566190327676371080)) (node (lf 97318524477583) (lf 9297915701458217795608) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 1157552657113350158) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416012) (lf 8560181039900245147660) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13745439023113) (lf 810737553593761820) (lf 13745439023113) (lf 13745439023113)) (node (lf 855785096552431766) (lf 8855419025868775440412) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1744981) (lf 1318954) (lf 1744981) (lf 1744981)) (node (lf 139654889947322) (lf 7453367389375915655182) (lf 139654889947322) (lf 139654889947322)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 91269531746326) (lf 9597689991)) (node (lf 1318945) (lf 1144013272338382900) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 9372026947921477763116) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 7231817306008113594376) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891648401546) (lf 3342663) (lf 8707610890496253411364) (lf 918828891648401546)) (node (lf 128104984289417) (lf 6862891436130552741904) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 141303082745889) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 7231790286609372577804) (lf 1908967) (lf 1908967))) (node (node (lf 29139004465157) (lf 3506557) (lf 1044946171204288554) (lf 29139004465157)) (node (lf 3288670225) (lf 6862900449926877265948) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 1157536164841340948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153054011597586608) (lf 7305577264003856629774) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 50029859676187) (lf 810737553727979550) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 7600842271570151194654) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 13153894433) (lf 14564368581) (lf 14564368581)) (node (lf 1720445434923302974) (lf 675621310784782356) (lf 1720445434923302974) (lf 1720445434923302974)))) (node (node (node (lf 9740061028098951421956) (lf 3260711) (lf 107762206408726) (lf 9740061028098951421956)) (node (lf 1315079681447624741) (lf 1144016570873266234) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 8855274924974350483510) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911))) (node (node (lf 96217938911367) (lf 3424597) (lf 8560181053094384680996) (lf 96217938911367)) (node (lf 33538124898341) (lf 7527055287578597376016) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 891801246032773128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 8707556834106585333772) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 954848893111279762) (lf 819744752043212816) (lf 1062960569982206002) (lf 954848893111279762)) (node (lf 3959857203) (lf 9297933718055750565916) (lf 3959857203) (lf 3959857203)) (node (lf 999913480378728590) (lf 882794047985975322) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114800343) (lf 6051225688587089690638) (lf 17114800343) (lf 17114800343))) (node (node (lf 120407194820747) (lf 837761900606865448) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325083) (lf 8043618172535514284062) (lf 12819325083) (lf 12819325083)) (node (lf 1827031) (lf 17248911468) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 7305649324896429572116) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294115631238) (lf 3408175) (lf 747682203894595610) (lf 900812294115631238)) (node (lf 96218610196615) (lf 1144026466477916236) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 9150566947541339553850) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 9127215112) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175837705) (lf 3178861) (lf 909818389160411174) (lf 26939175837705)) (node (lf 130304812884109) (lf 6715317487938654404632) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053955576194228362) (lf 909815644810723340) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1925323) (lf 882782497342308364) (lf 1925323) (lf 1925323))) (node (node (lf 87421443301511) (lf 810737553325326360) (lf 111063962566726) (lf 87421443301511)) (node (lf 12685058213) (lf 8043618171436002656284) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 882796790993436705) (lf 16174948559) (lf 16174948559)) (node (lf 2040041) (lf 8707610878401625505806) (lf 2040041) (lf 2040041))) (node (node (lf 85837127663781805736280076) (lf 918828892922937388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 8855419026968287068190) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 6051171642093026263048) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 891794094777843732) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 89070240874630) (lf 3375385) (lf 84672461881366) (lf 89070240874630)) (node (lf 86440483642843358226989070) (lf 1135002774548742190) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325103) (lf 9372062974519473537064) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 8707529810309797806088) (lf 14967070923) (lf 14967070923))) (node (node (lf 9887797121270329483268) (lf 3522881) (lf 107762474844186) (lf 9887797121270329483268)) (node (lf 92919941079177) (lf 1135039058432458864) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 9298122900026426048596) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 7231763265011608305676) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 3424633) (lf 127550328553514) (lf 10134659219)) (node (lf 96768768655502) (lf 6863008534118911098904) (lf 96768768655502) (lf 96768768655502)) (node (lf 130305886871693) (lf 10805690382) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399170220) (lf 8707773006888699510796) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 84628054252200188107210760) (lf 918823944650850332) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 9372026939125384740892) (lf 3825655833) (lf 3825655833)) (node (lf 1531274456747122708) (lf 127554154201138) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1711438235534458972) (lf 7453376396575170412558) (lf 1711438235534458972) (lf 1711438235534458972)))) (node (node (node (lf 10134610055) (lf 3473695) (lf 909809593067323414) (lf 10134610055)) (node (lf 270353) (lf 963870386754863158) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 7600959373956556062766) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603766799) (lf 3162443) (lf 909817289648717860) (lf 25840603766799)) (node (lf 8560118005452542083208) (lf 6346391609265000529936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 725157614459142152) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892519) (lf 8707529812508821061644) (lf 1892519) (lf 1892519))) (node (node (lf 10182981059645284720644) (lf 3408255) (lf 15570108458) (lf 10182981059645284720644)) (node (lf 11879702697) (lf 7895918118056491204636) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 17248190484) (lf 52232104534087) (lf 52232104534087)) (node (lf 3031090) (lf 81373390077966) (lf 3031090) (lf 3031090))) (node (node (lf 1270064574955225115) (lf 918823944785068062) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16711622825) (lf 8043591150937750011934) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 1044943976006484038) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 82473304375316) (lf 1056895) (lf 1056895)))) (node (node (node (lf 84122371432583) (lf 3457321) (lf 108861718052886) (lf 84122371432583)) (node (lf 99517413531813) (lf 981894680869027912) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 7896134305132256542774) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 74770146476040) (lf 6376087583) (lf 6376087583))) (node (node (lf 6420178585566483398790) (lf 3391835) (lf 111061680865316) (lf 6420178585566483398790)) (node (lf 59927477723179) (lf 7822239221555506102288) (lf 59927477723179) (lf 59927477723179)) (node (lf 1486237360290627659) (lf 1044909888998539272) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108608430249) (lf 7305649320498383061004) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 927831143100301328) (lf 15838576690) (lf 1237015)) (node (lf 31339638579237) (lf 9297942725255005323292) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 1062938033081122842) (lf 5436465229) (lf 5436465229)) (node (lf 17114652887) (lf 8559982882616152113166) (lf 17114652887) (lf 17114652887))) (node (node (lf 8043618172539944263818) (lf 954855490918711336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124077) (lf 9371783745845017919518) (lf 4094124077) (lf 4094124077)) (node (lf 1761431) (lf 6051162634893771505672) (lf 1761431) (lf 1761431)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10403029131) (lf 3309875) (lf 8707610884998695272474) (lf 10403029131)) (node (lf 8486322024707362447522) (lf 1117005968225271886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118211393167559) (lf 8855355999663247949896) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 107761266884616) (lf 17114587295) (lf 17114587295))) (node (node (lf 82209907429036952849055752) (lf 3285391) (lf 7453367402570055188518) (lf 82209907429036952849055752)) (node (lf 1062952877965025420) (lf 7895909108658213191704) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535388921925) (lf 1157554856002420748) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 9395585036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879239) (lf 918823944382414872) (lf 8707908148962381332554) (lf 118207768879239)) (node (lf 1499191) (lf 9371783744745506291740) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 909818394999078950) (lf 14027432081) (lf 14027432081)) (node (lf 16712016089) (lf 891790796242894862) (lf 16712016089) (lf 16712016089))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9372026940224896368670) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 7231763262812585050120) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 9932521492) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 4630585349) (lf 3490073) (lf 7453223278585886048278) (lf 4630585349)) (node (lf 86441664369572614550765582) (lf 918833290969448500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 7527109346167288709164) (lf 12819292319) (lf 12819292319)) (node (lf 1794251) (lf 675614713715015688) (lf 1794251) (lf 1794251))) (node (node (lf 112710479093899) (lf 3227973) (lf 111061009776666) (lf 112710479093899)) (node (lf 101716168335497) (lf 5829855753602429288464) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 9372026973210245202010) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 8707502790911056789516) (lf 1777825) (lf 1777825))) (node (node (lf 1237139) (lf 3539321) (lf 909834881834975274) (lf 1237139)) (node (lf 1450033) (lf 9371864807339775852568) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1157515274120101908) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132188991536) (lf 129751768203276) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 101715094446217) (lf 981874339434151964) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 7822176178857304195102) (lf 8120639541) (lf 8120639541)) (node (lf 1777877) (lf 891820489163980868) (lf 1777877) (lf 1777877)) (node (lf 14020102025498287898684) (lf 8560199055398266290190) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 882787994900512790) (lf 13355901063)) (node (lf 1319057) (lf 900822190994817082) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 9150512897748741242926) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 7305649318299359805448) (lf 16980353243) (lf 16980353243))) (node (node (lf 1216014782356914191) (lf 3293515) (lf 891802890870865956) (lf 1216014782356914191)) (node (lf 1342104577880981547) (lf 7822131135164449013776) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668906181) (lf 1157506477221642248) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 675616912738271244) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 99516339626131) (lf 3539327) (lf 1044942872669356082) (lf 99516339626131)) (node (lf 11879686289) (lf 9297870667660967264284) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 1157552657650221078) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980287669) (lf 675618012249899022) (lf 16980287669) (lf 16980287669))) (node (node (lf 87421711769739) (lf 1080953531370700830) (lf 87421711769739) (lf 87421711769739)) (node (lf 33539064487979) (lf 7600878300367170224158) (lf 33539064487979) (lf 33539064487979)) (node (lf 12617996333166656798742) (lf 1044946175029739594) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105599) (lf 7305604288900155785236) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187370119) (lf 3244331) (lf 6125057707475405668378) (lf 110511187370119)) (node (lf 98967590576290) (lf 1144024267454660680) (lf 98967590576290) (lf 98967590576290)) (node (lf 1459212463857246212) (lf 9371927874227233570870) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604047) (lf 1044909887320309768) (lf 8523604047) (lf 8523604047))) (node (node (lf 7600842271574581174406) (lf 3440993) (lf 882796790993469478) (lf 7600842271574581174406)) (node (lf 90671650296583557193433100) (lf 9150485859658302554128) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 9127862280) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 747674506776330252) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447049751) (lf 1116982327450206224) (lf 108864805060676) (lf 47832447049751)) (node (lf 29140480991253) (lf 7896026204447548293148) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448841) (lf 90170758348836) (lf 5436448841) (lf 5436448841)) (node (lf 139654621610166) (lf 7231862345302922264590) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 15944730714125) (lf 1116985077504344104) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 7600977379558972555294) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 7231754255613330292744) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 81367216242708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624369291) (lf 3424565) (lf 891797393312661530) (lf 13624369291)) (node (lf 1384489) (lf 1117009266760155220) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 9298122893429356281928) (lf 118210990497927) (lf 118210990497927)) (node (lf 761945) (lf 108860778528776) (lf 761945) (lf 761945))) (node (node (lf 97316511015049) (lf 3457393) (lf 8560181054193896308774) (lf 97316511015049)) (node (lf 26941189349415) (lf 6862900447727854010392) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710733) (lf 1157507577135939598) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314162220) (lf 1044912086343630860) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 118209782210711) (lf 981874339165716504) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 7822338307344378200092) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855378520966094717072) (lf 8657453098) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114833083) (lf 9529802766) (lf 17114833083) (lf 17114833083))) (node (node (lf 8117414157133615939724) (lf 1144008874291871788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 9371765736944066543656) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 8707502788712033533960) (lf 16711885013) (lf 16711885013)) (node (lf 3408145) (lf 107762072190996) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 2483200005) (lf 3293467) (lf 7305658333195195957270) (lf 2483200005)) (node (lf 8191075032088930599054) (lf 981883685752750132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9298059827641410191404) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 8559964864919107715080) (lf 6241869909) (lf 6241869909))) (node (node (lf 112711552868493) (lf 3211591) (lf 7231871364596804927524) (lf 112711552868493)) (node (lf 128104984289445) (lf 7895891089861657165840) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 88520619204628) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 6051198665889813790732) (lf 1925351) (lf 1925351))) (node (node (lf 29139004497941) (lf 3391869) (lf 909835981346619434) (lf 29139004497941)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 141297176690708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 6124985643284297842702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 1144003926019784732) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 14832803989) (lf 1157552660737228868) (lf 14832803989) (lf 14832803989)) (node (lf 16980484285) (lf 127552879132686) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 10066739222) (lf 22541666230281)) (node (lf 29140078370853) (lf 981886984287633466) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 8043618184630142189620) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 90169080578056) (lf 16980353229) (lf 16980353229))) (node (node (lf 87420906365063) (lf 3490125) (lf 7453367401470543560740) (lf 87420906365063)) (node (lf 1417261) (lf 7527046280379342618640) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 74770146402312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098088) (lf 6125012663782550487052) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 117108525703317) (lf 756694357259911184) (lf 1044943972181000242) (lf 117108525703317)) (node (lf 16174686353) (lf 6862963500321660567580) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 738678859909857306) (lf 122609439662223) (lf 122609439662223)) (node (lf 16644735156) (lf 7453160223793056235534) (lf 16644735156) (lf 16644735156))) (node (node (lf 120407060603027) (lf 774711505823563816) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 7527109338470707314718) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384967) (lf 1157554862176436328) (lf 14564384967) (lf 14564384967)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261177481) (lf 3375405) (lf 7305649328194964455450) (lf 110512261177481)) (node (lf 161631296618535) (lf 981896879892283468) (lf 161631296618535) (lf 161631296618535)) (node (lf 13691846853) (lf 8043699252721969889338) (lf 13691846853) (lf 13691846853)) (node (lf 14967070927) (lf 891787497708077064) (lf 14967070927) (lf 14967070927))) (node (node (lf 26939175854093) (lf 3539297) (lf 1062940778772643878) (lf 26939175854093)) (node (lf 130304007577741) (lf 9371900831738748370960) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221707) (lf 1157507577001721868) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129196200) (lf 7453232280287582666764) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1252047979033116695) (lf 734173610880778264) (lf 8707908145663846449220) (lf 1252047979033116695)) (node (lf 11363464596172608782356) (lf 7379535384781250838556) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436416017) (lf 1157554857613033508) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 810742501865848876) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 7896134291938117009438) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 76974940848136) (lf 5973401625) (lf 5973401625)) (node (lf 3522821) (lf 1044916484390076436) (lf 3522821) (lf 3522821)))) (node (node (node (lf 42332338626565) (lf 3506491) (lf 10335109146) (lf 42332338626565)) (node (lf 57727112241189) (lf 1080981569252753494) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575865450695) (lf 9298276015816687157320) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 8707908112678497615880) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697043081) (lf 3359091) (lf 8707773021182350671910) (lf 114908697043081)) (node (lf 25841409253391) (lf 8043492068447412797464) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 88520215904270) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 7453367388276404027404) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7896026202252887867526) (lf 1144003925751349272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639127) (lf 9298086840443081441308) (lf 12416639127) (lf 12416639127)) (node (lf 14631485652) (lf 111059332055082) (lf 14631485652) (lf 14631485652)) (node (lf 17114554555) (lf 1044913185855258638) (lf 17114554555) (lf 17114554555))) (node (node (lf 34636696870935) (lf 900815593925050414) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 6051198663690790535176) (lf 16711884953) (lf 16711884953)) (node (lf 3522833) (lf 108861583835156) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p35794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35745fb839b0f724a4462e87ad2536348c94f928d0ec94a7634c8447088a4a728e6d1cd0db54a363d687b90f6e31743dd8c5b252235745fb839b2536348c62987bd18b20ca494687070dd228d434c86950cf217742f3871d18aa312c47a84590fb21a944268475051200ec260529f8f6e1ef462c83290f76316c1cd87b9251a1c1c38492910dd21eb434c8447088a243c48987d90fb623d4427871d0512158401d8ad1253b027c086529b8bc618a43b2858f12562432691cd5d0f7a1ee494687070e120afc94887b718a6348c2d28d28a533008c94a84569a471edc62987bb09da1ee43de86e1091211646919297869a1cea691d297238e348a94bc44f00464a5644d91dd049935763de87b9251a1c1c2768709057e4a443db8a350f7609dc39c873b0d4a471c2c385a1069a093c3538244907f47b413042459aba367c694801f107e09128f5c83d1133234444c483f907e47ac22b5291a51a1edc3dd8c5b0f7a316451a87b90d321a5435986b70d6a2fdc62587090e0e1ce49488459097d4a4e3f08818a5231eec3dc844508821a9439d86b1251f093c155528d8f761a7c3db8756a517314432c8bbaa51318c40f45287a40624326c1cd8319de0b246af52858d2a111c220819d00520682941c68f088e10ec0fc811103ed4a060c391e1800201343f287be923321043f2c9190fc9212e42591e108d549fe2228433006a00bc185527d8b9a121a93dc11900e6003a93cc7b70cd61a7292fd25b24bd49de19a824f055149d693a83d3079e2d1a93acb3f07ba2db2939c7b30bba192433f527188521d8c92688889a2f15ac68b526f8d0e15220e0c4330d0e088a0dec1c1037a003a0dfc3eb046604dc0df81f4a2f310f42169178a4db02cc0588af4a4d70f841e44d1788b213020e7c24f06d907360e7800903992f462b2865f1a2e2f4434e84d70bea118a934c4590c76147a933c6cf0d491cb63de872c9a2f18cc31a84629a2b345c68a8448a4cb04440a2526395f602bc5855259910e10a2617c2ff04bd2f462b292590d392e965e880b301622e925e8cbd1015e30ba930c5f30bf2160292fc2a905661aac13a525d849e0aca92dc23904760aa292cc4a50a85495e239800ea4ab01bc05152538fc2237a928c7af0f66303a927c763249b1f644874d658cfe208449088d483c335940f0435d87f20d72925c267061549261198641014207da495c9211189236e3ee88db0cfd1e9633f88d30fc624ac3d248bf8d06150a432c62d0de20b6427e886511ba22fa923c4290f4e2214921c92d1255201e48d880686bb0f341c583430852490c1ae5245856200e4263524390ea248444352418fae24343b0481b9212206a91fc113028d48f6371870ca47716b40a35215a42a201a91cc6e3246f1abc3525235904e1f744938792a4670cd41f4824f05d148c611a92170d2a1122917c1e906c2208c916c91110ed48ae35586a4a45316940a352278d621a920ccc2350331489637186a4a4471a7c3c552218a6211a26b2c82708521f744464d639ac63594224521f881a0f2290ec5a10b05486e40e88ef10b1486627684d2a42f08d40cf5215923622c2909c0b9241a2282908c8431161483e1ef9204a41b24243f8520b8b4a160a904c469240f227c3e288b109a121ee496887a916b044c45a47a78f5e1e9a902c7b10c6210a40f488872407248441052018f6a1c6c473c42911ee23e444548af91ce22ba45ac5a30b051f360d9881d0f9a22d426a51ff924223ca465c92d119547f647888c1925a23028d9d1b309a547ee17f91bb10aa0ae2473c7c111ce1be247fc429110a1f8c47f872ea3f3211c404c8ef1011229646888a4a3ef470c26a51f5a3d20af23e3c7c7000147ce17f82bca3e3009c06851ef84be092c8f6c835108106c600c81b10002470440d485d83f606ca3eac7d510b947ae3ea889aa3d3216c3e8c0010f9f1f443e751e789aa46cc15e51ad89aa46b423451e58faa212a8f1c84b08da47863ea88a69167242445951df8046093242bc0230f93215c12487c9107147763ea883ea3b7142423151d9849a475e41a8852a3ab075c00c8090a32b00048ca824c9003246440041b183ae06c28e9c029001d47462d78754a30b1eec3db844108661d543ab85cf070d34be69787b90f6e46143c251cf83ae006409851cd8f7a1eec34c86950d52130437051cb8b421ce241ac919106947263dd87b9088210ec39d91c706d91fae48c87eaa38f1eec3dc85a50e7121b6477886ca38b134c8e1c0011166470648487c6a37f03c401391bd80da034a8ddc84304bd46e601182489b8f01b46e351b7916e13528dad1a908a546ce42d88b791a222da6e3c033001d34be3dc87b70dc61b9c8c287871a5e371a8d8c4d5235f11b48d6d183116146ae2698457235322bc8d2c919112534be6de86010f761ee48d284d3115e1f0444987390b4a161c2d08d2f1b52008422b51a78f761edc2e58754a34b13b42798da92347168423151a1857e0ae28cfc5790e71467622c851ca33700bc00751998496465e0009195906a24643df5193803e0b4c27b919183ae02428c7c06d004e003a8c6c06d001d462e2798456a313098c8be82bca30f1eec3dc873aa30b10ec21983c8a307246c44f51819212215a8bfc5cd0b0945f642a88439236210a8bdc6af0ead45e611d830aa2ef157419486b90e35) (ReplayFast.packedGroup 6 0x1eec62d80c118961ad43dc8c5d1a4636fc3768c15088a10ec17740c18f761ee439c8699041600ec34a80c1098e1acc09c844b0f6e1ef462c813b189a15643dc8c5d0dd618b43d6847300f613f445d88bd0fae1f6c47989250e3a10943cb40c18272112c69187b70f7a31643dc8c5d027631343758ca70ab218b4105803b0f76316c51a87ad088a1104253825d1b7e1adc5fb82b10d6209d4239807b08de13f494d88bb0fae2354479867f01822b44195871881831edc34c8447088a042c06280c1251511ce3db813b189a082c01d8699088e111423941398f6e04ec626820b00761a642238445027211ce0868db315a104e6239820b00761a5434c84c108de04e2239c20b00761a5434c84c104ba1edc3de8c590f72317409d8c4d0dd6348c22384411a56068458981871a72045c2e6817e88df09743db87bd18b21ee462e813b189a1bac105803b1a461a642238445001201bc03681c11aa2042c6858bbb15a207f40588d3918a211bc0c14139841600ec34a86990982097426486b30f6e1ef462c87b918ba04ec62686eb027109763db87bd18b21ee462e813b189a1bac105803b1a461a1c2238445088210ec2198033006e11dc11292311a7231545dd8153162504ee105803b0f7a1eec34c869502764a8c22c91cd099104ee105803b1a461edc51a87bb0f721a6434a868f088e1114220843b0e2e04ec35984c9098e0acc15884590072314c3a1836b1a5606845898121030e2d7469c81f9012e07d408a800e8277348c34c868f254611642938d230e2e36fc367827709da082c01d84890f6e28d434c86950d1e111c220858708b2345c6d2851d002e11440388893112a1f043e288410fce097409c8d2b03422c4c0c386a51a72136493e41398f6e1eec62d87b918ba28d43d6929b001e04ec09c8c3d16ba0e5c948425d8416122469187b7006600e4239804b1a1635c462880b304b91c5e105803b1a461edc3de8c590f72317434c86950d1e1bb49568c15253a2b4438b851d0a4e1324260807100f602843598b5d2506314c462929b841600ec3db87bb18b628d434a8447088217742f58c55162611dc0d08135001d23163dc87b718ba0f7c31887bd18b21584195822f0f76316c3d6844711894a0e3dc87b718ba0f7c31887bd18b21584195822f0f76316c3d684470bc623163b2890d121e1f5c3ec88210ff2235c0f380eb0cfe068c10280ad03822eea38bc7b70f7a31643dc8c5d0dda3054956820b00761eec62d87ad0d2a1a3c22384410876112c22c8c530bc618a438b86b30eca24343eb88c50b26046c0d08b1302424a6a38bc7b90f6e317422c87bb0f7a3164105803b0dda30542228441254a0aca105cd230f6e1eec62d87bd18b21ee462e86990d2a111422087170d661adc5fb820b19a6132415986ed0dd63054626824f08b21d0a105c7b70f7a31643dd8c5b0e2e1adc5fb87b918ba1eb4955806100be2c4c568822d0ac2082c62686eb1b6601ec07787fd0fba23ec38c4db38f6e1ef462c87b918ba1bac6918445087633bc04282ef1829082e3db87bd18b21eec62d87170d6e2fdc02f8ad100c22c4c02c92af2556348c51a86990d1e111c21d820b0a4e148c22c8db3254e30540408b5d250607dc954c077001d4a9e3db87bd18b21eec62d86b717ee348c3dc844508760bcc952c24f0e8536ce3dc87b718ba1eec69187bd18b2111421d8cef0dda1d0c60a824f05e5082e3db87bd18b215843dd8c5b0bd608b43dc8c5d0f5a01ec07787f70ff21fec3eb87d90fb6208448f8813111623640c7820b16ba028460a86ed07ba1e42105c14f0f721edc62e87ad0d0e111c219863107be19fc0f384290416068c1108bba8e2f348c3db87bb18b61ef462c87b918ba28d434c86950d1e111c22087170dda1bac60a8c4d255a4a8c953851d0a4e01c403d809f01422b445ae822f065618c41ef8db30fee1f5c41081e703d2046c95285dd0bd63154589857b2552474c0ce52ad8f6e1ef462c87b918ba1bac62686ed182a348c3dd8c5b146a1a542238445088210ec1cd839d072e4abc5fb8b13187a093c93b81a1242e0bcc01a810f0132003a951c7bb0f721ce26d9c07b013e2b4411792a28e2f348c3db87bb18b61ef462c87ad19a64aac38b88f50fb2243c9578db318a6178c3b24db38f6e1eec62d8d2319a64abc6df84b109761ef462c92ab0e2e23d43ec884d1b4a36cc2448587255a17742f58b1300c22fdc1448023256b11ac959c4552563469444e52af87360e745fb806116254ab66918cd30f6e1ef462c92ab0e2e23d43ec890f0f76316c3d687648e2f1edc3de8c590f5a1c5a955c32906562fdc02f8ad0a553348c3db87bd18b21ee462e8a350d321a5434784470882068490b84c119a604d401b86ed0dd6003c60a8c4d0132149a953cd230f6e1ef462c87b918ba116462686eb19a612ec6df52a58346348c3db87bb18b61ef462c87b918ba1eb434c868f088e10ec08d81f516ba1d9494881d7121e1bb437587d9182a31343fc8527013e2b4419592a38ac203ba950c32b0ac21c7294fc3d90f2d4a6e5ae80a103f14a461ef86310eca1e5c946c90d1abb248448f4d239a4608f48e44d239a46046c3db87bd18b235745fb83290f76316c1cd92910dd21eb434a844708824a7c3b286790bd61c7458988f503421f6401d884d0511348e3db87bb18b6)) (q (ReplayFast.packedGroup 6 0x10a490b839102e2030261ecd6503cd30c61ce8761032230a648a8c2391ba205a60ac171242d2c5e1ef81e890eb044c2c041bf90ea06fc6cc84971b3d2c4e3de87b716261ad458b4b138f7a1edc5898c7c98031114220925c8ff72fdc46947db8fb61fea0b3c6950d0e111c220843302ce485c013822497ff20a410a48f191e22fde496882897b70a3c12a4bbb80de07025bec193021e05fa5aec6d905552316049800e90eb06fc24e8874839f1ef43dc87b7039e231464d4b178d76303212ac23904a92c4e35b8bfe95b71eec3dc813f027a1cf2568c1430e7123de33f8765249a235a462c6ef1851073e3de87b7039d21d62488db084bb1ef43dd86e10f6e326458e8c0d18fa1aec0228cd0839f1bac3788c2683871ef43dd86990d2a111422082a909821aac36c41bd837a09743db87bd190e1ee464581c30dda073c61147c58eca21d4490890c8387231413b81c30f7a1eec3e248c5918a4a8a479c89308a5231612e81bd1abe1eec3dc8587118a369401192971155231612e8d91037a357c3db88c518820d5c2d68d2a918b110421d85ad06d922ee25d845e9157115c449d1eb0495218e3de87bb0d560a6c36d485f8fc21ffa426c445037a1edc12e87b919161ef4643843b05e6308c3768d82838706f40e1825d039d1e4642687f8838706f412e87b70f7632243dc8c8b0f7a321c222844118461bb46df86b50d6e31d460082b30076017c6c187bd0f6e321c56d856104ba1ee46458c230dda329c1ee83250f5a01ec07787f70fae247c3c841bd837a1eec3de81c30f8b1a9c36d47c18f0a1e0c3a1c61b0791070e3dd87b719121ef464381bd18021adc6e141bd838601ec11e87b70f7632243dc8c8b0f7a321c3d681bd18ea157435a82d91846093c8c342d9864a1bb41ee82d90e3a47fc43041bd838601ec11e87b70f72322c3de8c870e8600ec02f8adb045e0cac2b080ef0fee1f5c43081bd1882093c61186ed07ba0b620dec7b70e86018458b805f037a2b6a3a1c1c300f608f43dd87b719121ee464586990d2a111c22284410e862b6c085806d0f822df4054863107be093c620839710be046c08f87c490bf08ac91747c18d321114223810b015a070c03d823d04ba1edc53387b919161ef464387ad0d2a1a3c220843b0136308c19286ed07ba329c66982d910be218c12b87e30fb60dac4148925034234ac0fa8797162e061c0d186711a72084410c8bda8e87070c34784470876036c3a1824f0156029c037836b03e91d0e3db822f038601ec11e87bb19121ee46458695088e110462083d9072e06f458b81a102360d8443b87d910461d0c9448b7c8e871eec3dc813f0e7906f63dd87b719120e5c3dc8c8b07b21ef4643832b045e070c3d6868f088e10ec2f587430236047c5be81f500de1f043eb891f037a21462148889109b1f644878760837b1edc3dc8c8b0f5a06f45ed81bb190a188c3c941bd8f6e299c220843307fa101c2018c61186203040de826724fe0e1a3e0c7bb0f6e32241cb87b919160f643de8c87065608bc53387ad110e243421487650d6611cc0de800f18c206d41fe8bda8e871eec3db8c890bd60e5c3dc8c8b07b21ef46438561065608bc0e1807b047a1eb4343844708660d8443a87d70fee204444380eb031a10a4056814f041208945ed41c384ba111421d82ef038511ce34c8695088a110402c924483871edc3dd8c890f7a321c0e186b518ea1adc600847315b6097453387b919161a3c223843b18461bb4677808116fa07e426cc36b04ad11ce34c8447088a017c08641c388e61edc26c8c41047a1eec64487bd0d1e111c21d836b03f22df40e18c010dc20e6c3db84470d2a11043a18adb0f8200ec01f87c583422c5a3e0c7bd0f6e321c2b083290f5a0a2442687d911ea1c6a3a1c7bd0f6e321c19487bb19121eb434c8447088a043401d805d05122c5c42785eb0fb6244c3b241c38f6e1364620847304ba1ee464587bd190e1a642238445049e0a94611810d03862b6a38bc7bd0f761aac14886da89b31eec3dc929688e710ec12e84450f6e1ef464387b9191636fc37682ef184511be2298425a3d6092212ec7b90f7a1b8c383424582860db2105c7db11ed073e222843b05d5070e0ea82bf0dda02040558cee837f3324662848f19a104ee47c88aa827322a448888f4818b1f8442840c1a5461edc3de8c590f76316c0608c4b0d6a179c2ae87b918ba28d43d686950d1e111c220843b0e76031460a83250dda0f7438e88f311ea1f5c3ec891f121e1e5c3b286310c460e745ae8c571626050c0fa81bf034206740e191d2818b03143dd87b90f7a030436c873b0d561b849518d230f6e1114220843b24ee093c01d82f302722c4c0a0836c827301ec3db87bd18b21eec62d80c118961ad42f3855d0f5a0e743b2890f0fb204e411687f916ba026c568832b01dd04e603d87b70f7a31643dd8c5b0182312c35a85e70f7231743d69291118a1bac568809f1899031695185870f6e1ef462c87bb18b6030462586b50bce348c3dc8c5d0d321a3c6df86ed0dd6305462680c50a4e01ec04f80a115a22d74462839b073a0e5c5fb8b13187a093c0a08244818b1edc3de8c590f72317469187bb18b6030462586b51b7e1bac62686ed182a4a8c2f38441087616b4062807b013e02845688b5d118a1cec1cd81cf17ed03163db87bd18b2) (ReplayFast.packedGroup 6 0xe5c443882b0f72326c1ef822b009e1eb466f816b02e22fbc06084030852085c19380e3181a0184656416d8f6e1ef43dd8c99072e2434064c7ad0ec1016602d805d1625015e1cb822b0bd6047c0c6404f8f721eec39d80570f7a1eec02c804f0d561b6a028c8f9109d013e074805901921edc3de805700a2013c54886990d2a111421984c9097e018c35880f1062209c2064c051009e01a412e4059a38e1edc3de844108760db41278c2700b20322074c7bb0f72472a02cc7b90f6e1ef464d83dd00b22fbc02b87bb1932013c58e839d0bd608b43d680e882cf04540b1c06f001d03a61328c3b080e0c6442840bf9222204a02cc0bf00a21edc3de8a91001e1edc3de8a9100a202fc2198687088e032402b83850442032c0d187bb1932013c58e839d0bd608b403d87b919361eb402c8b8f0c620f7c0f392870ec1032e088800e8193015c3db87bb22f5031e4448428817f111c0368bba80b31a3c223843b036a07d202bc7b70f7a01640288a9100ae045c007405980a21edc3de804f163a2a4469e8057001e1ef43dd87b90f6e110421983870e7203040aa857b1929015e0378d2e80a31edc3de804f163a015c028802f1a7a1edc3de8057009e2c7402880bf17de00c401784410866059a028c7b70f761ef464c86990d0e111c22284410866042c014802b00a601441128b130dc22fbc0b38d3680af015c013802d02d9015e3db87bd15c6013c58e805718fa010466c405780ae01643db87bd15c6471c3dd8c99009e2c741ce85eb045a1eb43478447088210ec23986b302c602b401880c9191a15540748c3b018e2fbc32c80cb08460c8c61392771886047c3b28b8f121607d43f181a317fd032e3db87bd009e2c74116807b019503a63db87bd009e2c74116807b063a032e10680ea8193058c056805708e61acc3db87bd009e2c7457180590f7632641ce85eb045a01ec3d680c901962fbc61d8407063a083407580e90cea061c10b88290fc6242c3b2420d8f6e1eec3de8c99073a17ac3d6924f0ff1058e3db87bd009e2c74571805702c605b634c926f00ae1edc3de8ae3191a05b461d80b31a2105b622284332495058e00280030f7a1edc54887bb0d0e111c2228441086600dc0198039044a0ac45f786a902c61b6464a925702a632340588cf680af1edc3de8ae3000a000c0278b1d045a01ec5488c0d007e0c9c0b6825d041a1f643fc80ef01d215540568c8d24ae015a106c03f0f6e1eec3de8c99073a17ac11687ad0d321a54409890f031e053c10682d7098d083600280030f7a1edc5488687088e10cc92b8033191a32c411280b117dd05b63db87bd15c63034193804f163a00fc3dd8c99073a17ac116807b0f5a009c016816d0f2203ba0b6c7b70f7a1a6434385550a92323202cc7b70f7a2b8c8e3800500061eec64c804f163a0e742f5822d15221eb434c86950d0e08340b6855b0aaa157c0de8c8d18fa495c02c8c0d007e064465b8817004e1f742a189150a120b5c25f40598f7a1edc5488003000a495c3dc87bb0d2a016468b8738841b471c3db87bd009e2c742228433063a0c9c1918c3b181a309c133820d196e009c18542d78d661d8a0b6c7b70f7a2b8c8e380030f7632640278b1d073a17ac03d84450882082401d8041007e31f460684730d6611dc154820d184e028c21d868f088e07d43dc87b70f7a326c1ee823d0f7632640278b1d073a17ac116807b0f5a1d94486890f02da347c3eb87d917de218444481b905ae10a41de8c6c841b00ec22084450f6e1ef401f8c0d08ee0aa411e804118fa11cc35987bb19320e742f587ad041a49dc62187c506c111de3de87b70d0e111c2198031006a099c67a8225187602bc5f7420d8f721edc3de8c9b0d1e111c220843b07be0f641e98b8f188631b40fa9277037200c41338bef19ea02bc61d4209845a0644077816f902624443fc416d845a243c48a87d90fba1fe4444881701d610a4104818c82cf05441c380c082c71ef43db8699088e111423e802d08ee32340858c7d15c601040588cb080af1edc3de8699088a111c0858ae30d2a1a1c2aa855f0ab6323463e81bd0a861424260404f8f6e1eec027805702da05bc3ac4057809e015c3db87bb02ca058c3ac405780f61ef43db8a91088e10ec219800f00da01bc02b81c1171e2fbc0b387b90f6e1ef464d83df0c6208ac3d6923503cd059e0d283c918d9024e4968878809f1114220843b0866013c91840578d1e111c21d806f238e07d2027c07b0f7a1edc54887b919361eec64c8695088e11040ce811b01260834007805500ae059c0278027181a1b845898bef15c60e6c6528d371a0e0c9c10481fd241e35340f58b8e841b111c2208695033a1ee43dd813502661cf2049c44708821a540ce811b0f6e1ef4343843300da08945f7809315b62e3a049c22900de01ec3dc87b70f7a326c3dd8c990f5a10ec31883df162e20843eb88870126309c1068c0d07360c84214840307fa030490f8c6c841b1edc3dd87bd1932018402d8c7d15c60c8c10640938f721edc3de8c9b0c6208a403d8b17104e1f7449388210fae1fdc1ef806d00761eb4222843b0866024c04c8ae3037a156c077831d064e30ec606830b051e0bac3748796841b1ef43db87b9193618c42af87ad0bce08ac46a867f0caa325444387f707be1a5422080ef01d600ec020820d163a))) (q (q (ReplayFast.packedGroup 6 0x88611882208e571ef439547298f7a1ca2393c7bd0e4d1c963de872496fb1ed48bb41a1846a06820cdc2350335067611a819c84db08ec1364271847609c2139c23b04e509d611d827484df08ec13742538472094a128c23904a1095e11c8256843f08c410f42238462088a262c237098905c611a8170911f0fbc924488580522df2431c4290cfe494c4474717910a10a22a5c4291122223a2a2c06d01e2029a18ac54b0d0a1512187c30f085e0c520e1c7170e861ef43dd86db10c6070a5ddd183106d1f2e3e58000971f00d40c14b8da56611a25b7c02308a92cfe3a191848fe723443f948ab804622aa3e0c7b90f6e10ec21987c096730a0c1304b1d8c3213aa589c02308ad2b8e17f91a095b714a45634ad984c61f3e00087cf10912af600d82488e8710cc3db869f0f721e143c1843b0e85013e3dd87b7009e2c4c55e86b919012b5630c8584958f11b444fc001113e246c3e14abd8f761edc5898c0e925b478c131491f967e020c55e490f891e114a473d1b3057522b600c808e91132b1c56c80b515690c4e357831288e311c422f488798e6306c3768c6e90f32e9456a487783fa1fc605c800123821fc240cc22b02420e640c846878d0e2062432c04106460204104471d8f6a0ca435c871c90c30cdc084419f80aa067a262c575067e042a261c4c30d261312427c56b0c6a1a7238dc7b50e35213611a816b044920ce18f871883f308cc0fc4829866e0bba413c3df0f2905c60b883a30fb9208634086850a45205e2f786650aca1a72409c6d10da6019a27ec44d0aae13f2408c2290a9e02d43fdc67f0ff6085a3ffc5df02a606323fec22f010618bc0f447e384560f6c04081e88f2f1ec431487968fc3044c90547dd8be606723ecc05b019d1f5e17e92008f8b212c1304425884a1152144c39b05111eb635691a68f2314243b2c07101491cf63ff8687912222b22f1c11902c515ee47d847d91ba1ff223bc32b0ac203aa239c0e90981111e07484be884f16b423043918226003a16bc5cd02f50976254845e841b08b41ce85eb031a30a43b241cf8c620f7c3cb81e5038f249c0dac8dd104d0586254806880af015c5c68b6f03562ce202bc057179e069c63540e388b2149a06fc11722fd03263f0883280b3239c38e4057835206945f6404f8f6e1ef4223804f0d1e10ec02b8b8f238e07e202bc1c10f721edc3de8c9b07be18c402787bb19321eb434c868f038e324c02b8b1d0bd60e7402c884d0192148a02cc22b0f721edc3de8c9b0c620f7c0e38c9302c201640f3804f088a10ec0448c2705de1edc3de87b9193618c41ef81c71926015c58e87bb193217ac1ce87ad01931ba4071879680b320843eb890d0f6e1ef40e38c9300ae2c743dd8c990bd60e74064405782c2070402b814f0f721edc3de8c9b07be18c4115804f0f7632643d686990d2a1a3c2238445088210ec0ce81410236310c0f28823104e1f643ee8877124e01643cb823d0dd20bcc06f416180ae053c3de87b70d2a1a1c22384410866068c1108bef034e325c0b081b4838f015c0a787b90f6e1ef464d83df0c621eec64c87ad0d2a111c22085e30f26248c3ec88c70b1e046c090819d163907063dc87b70c2e1b9c3c141b5836a2c720dec82302db1f64463858e82c31edc3de84330d0e015c0a7844704422fbc0a98579192903961ef86310f26038e920891e81c31a9c35240df8a46073c0de405780ae1f5c48f87b90f6e1ef464d83df0c621eb43c940c18b42149a02cc39706c1015e3dc87b70f7a326c1ef822b009e1eec64c87ad0d321a5422384451022243402b8c4300b22c742f5839d031e063401d8121021a324c571803f0082303463e80c1047a093c613808101be0b5c26440df8646112c22c81bd0ab62192060c7ad088a110416b82b280b31edc3de805718861eec3dc8695088e110402c819d02821ce202cc90d009e1edc3dd87bd19321eb434c8447088a037c64a85dd01822b8c086805900b630341cd876281831edc3dd87bd1932037c64a85dd00ae310c48688d510561ee464d86310456013c3d680e302da10841cd8391181a03040b0816903262fbc32a867f042e03940708cac82db1edc3de80df192a24343db87bb0f7a32642ee80c882c3111c2208695034200ec94287b70f761ef464c85dd11aa1fdc3dc8c9b0c6208ac54887ad00c231f42af867f24e603b432a8c97015a2fbc0b081c1038e003a071c7bd0f6e110421d8427064e0c8c6068c27049e0db43db87bb0f7a32643d6819301c61d9206fc7b70f7a015c621890d110e1ee464d83df0456013c3dd8c990f5a1a64223844502d605c45f780c10722100c21480df032605040868c9315c6178c19383230eca303461380e38d66300206fc7b70f7a015c621882b0456013c3dd8c990d321a5422384450882068406f80e315c6016c08480590dc202b46948ceb03ae083a071c04f0f7a1edc1938323181a48cc61340df8f7a1edc02e806115c60c9c6064057910e20ac40887b90f6e1ef464d83df0456013c3dd8c990f5a1a642238445072e015c58e816d0ce617742f38c9518fa08340b5817117de03042018429042e02b40848ae301be038a106c695088e11040dad1c70339037e3de87b70d2a1104211832701be303410b806117de05ac90b40e38f6e1ef43dd8c9902da179c63e85dd192a19cc4088057163a) (ReplayFast.packedGroup 6 0x4b145fe47a18f761ee439d87c1088a10ec375871518364b145fd47158f821a6434780e90a391c4e3e087bd0f761ee4222843b18f2307463f87130e2a0bbc375807b18e2028404f8b7515ae18c41ef8793123a249492187db0f4203ac3298b16809f1f043db84450876013c9628c209a4f36b40df8d270e861eec3db91d09b3b16bc2354d27913a46943dd87b9238e03a439c8d271b3a161c95e52cb807212128e4c40b0f4d31ae635888a837f1eb40df4c3d87be020c61e41bf8d6612243a187bb0f6e1d5c3aa8b3f01d2471c8e481bf02e24b26015828f00d14b1e11583db011230f2962c24f05d54b0e13f825ea5830aac03352bf851e094a95ec02108a911be011846e8f831b8c3e0520b84ee482a683cd0709a14aee0fe80b8a52b4a5422952b984fe098295bc02d09094ace016800e82e705cc110485790ae0aea957cc010af611da8dbd1b710b54ab63e78260a55700443e951d1a3a211aa953c38504e94a9614792a0a5471b8c48452a1805609c294fc48f08a64a769588468a537249c3ca529783e607dc1f58148a5230fbc177528b86661ca2944c61b0232160a943c89f08d14a163c992839aba496293fc4f308ae134c93ec5870c02160a93bd1e9057549ce0eb809124df1fb43e3526d854a12c48d3825309060ce468b5269822e40fa931c411079149762d792578b0e1602929c5870afd493e2d7924b8c3604642c24c95857e3252924c3c90f1549163e5881d035d49061f4832d089147f629991fd0e3548d68f482b884a309dc12852318ada1cb2917c4f709e63bc290cc001234a462a907c3390e51482e1a68254a3ff1aac8ff5207857e094a902c4911c5547fe1488270a39b127463051cb874e0ac2151c2a323830d8c12a51b38ade21828d4c2d1011d469e15284b10db9341e68388b8a34312ec23051858b9a2ffc24285652309461e22b85870b0546162428585095a34da8bfc7c71a4622cc606517b8b0616042dc8d36a2ef465c1244dbf8922318248dc53112351176276845c9b6715fc2d78461091211aa48dc91b08d136c630092189b3f16842304d918b0e360e65884568b3f044c2cf85829abf044c2d188750b0611742dc84a31a6d30362448c0c9aa318046a6c5af0b0934f613d92009a7309fc6ed4d378c16184434e4d2f803e3f3a694c0f301450d961b2873e9a4732c42294d1f80261f2a68bc5670e510a5614a827083df072c11981ef0d3934463f9885a9a1746d42684d078faa0ae267bc4a908c133d6251848298a709f46294cef8ac6117a675c0150fa1337e418842899b3180426a4cd3a49a24c2668c2ff04c533260c98068998b46a42684cb7804600547224cb1a34a0002656c0190fa1329e30084d2994b0b2c1264c9b85fe0ae264cc34d04ad325e24b846a99270afc6498c9584ee094a649c4ed0dde117c24486c0991b12747144c8b8a6246bc2684c8997b60a3c1b3827104e61054224415d82ba20243e54c8180261f4a1e2c3c51901321e1b1828d04a932162b7810a99030f1c2244c7d8bfe052263ac64307e607e2636c90d18d735743c945178a2e118a128c34d04a13186279801708a531761658c5498b70d3439f4c59892211aa62bce13002e404a606cc0d090531561428c53802a0922628cc3b0491312e13a827305ea09dc6254c4d85ea0ae2625c7c90571310e06e80110f8e1fb40474c41857230ee13b82f504e130c61a682bf04ad20462038810984f064c0a346f38f1a1c44379486990d21efa607c2d109ee1be2606c52909a12c5e298920708d5248603981152335246e268848909da117a488c7c3230611aa461c8c30a65242611c86a4920f01bc08881eb03a124162548903805a0192480c4f709a123e6298846c83c308ac0f048658abe2192072c7b101c923be3d8929091d31ecc61848dd845648120e7c22b039d0b663d882d891a349b493148198bca2062419c7b51065067e1d6819e841b1ecc10647ff845a1ffa27ec62709f9209e3d8882691231ecc94f488384562c5a065c06f01951d8e3d9876283cf08ac0f341e5845607920f1c22b03c507a611581e88f431ebc3d047a38f5e1e8a3b0c7b30ec103be11780ee81d708bc0754191845a06420c6c22d0319063e116818e8f271ec43c9478f8f621e3a3cac7b10f291c663da8718804b2244012488191222202418c8dd10611f4e44187d290e3220c438480d910620323f4c8830fd1207e468881e90172344405480591a220123f7c8d10fdd22f647c88bc90d323e443448d592222352466c9111199231e48888c69153244445448d79242235a467c921119d21f6490887c903b23bc40e480391de200a470c90911d11fb648487ec91bf246c47047e792361f9a397c9050e5d2366483872e91af240439748d592061cba33fc8df0cfd234e46c867e911b235c33f488b91aa19fa3efc8d30cfd10a644684288f7f222c21440258fbe0092000c7bf00011f4e3e980008f871f0c000421184520842109c229042508561148214841f08a410740ed845e03b210bc229042d1c762ae871c909b19a44264861846e21823eec2350fb91e5e1ec879688ef08bc23b4c018f6a4a825ffc03724f92fbe2fa8d1697db0e9c93b4bcf8ad649a2086c2370219041e11b8106820b08dc082410b846e042a0fac23303e9042611b810883e708cc0f941f7846607da112c2310449)) (q (ReplayFast.packedGroup 6 0x8c4119823515d2069c57b538987be0e742f5832b2712217c949854b040607fc9c5c47703ae0632428c32b10a14e2648b876095ff06943188bea95e308c4119823515fe069457848f78f660e742f588f6a70f1a6c22186d30e594e163ed87be99bf05441c78cdf042d30866108bcc826b04d40ce5383914e11a23d0c443087208cc11b87a0862710741894dc38c72370a9c0c2c904914c4e9bc9312a6ff0ea40a0937d8bf206829bdc1770cd20882086c337021916ae2d385ab08914de62428565090d47668ec82baa6ef0fa41b6537583fa05629b9c4e90ac613aa9b8c6e30f321e229b7c6350a454db62b3872aa56f12a495b52f5802e4bd29b5c58702954da617689e695ab046456a53678e720eac3a044e58a121392972c40d04ae4b9412a52858ac634dc2c292850b054d962ca846090770b248e7824d100620ea9b1c2910db94d7e34d86910a3a4d7a9b0c2d315794d7e11b823301494d7611b8231088610c406a80d100620c3257dc231046a2bec0aa8bdea6b7122413b86dea3e308dc11891f08a7708dc11880330a76034223fc5cb08fd47b68f68248a6b312449abc27d08dd0b5e1188235022e0b5a9aac7670e754a560119294a6a702fc063535189da348a9a7c3df0f254d363b1924d0ff14d2e8d2883508aa04941255349823e0d2a9a3c587088d4d162c3834d02994d0e35393418ece1b7a99fc7e70f854cf624e848f198d4cee1d18272a6730e9c1cf827281af0b9412b40d581aa000c06b5337896200b424142f180c601a42b9886085db0bb421b82f0a66b14c4563533380d2018c2f7857308914cc619585610e3505be1ce85eb031e05bc076532f815e101c10b532d87420cbc13282b0a6570e743b053298cde0892993c02903054c96284845ea64717d42f68484a6431a04346854685bb0b8c16e81c085c30b6c17081c0a63f1b94484531da6061cac2ba8066a6371aac36e5319806a0e0413a5317851e00ac35591ff04aa4afc98ac273082a0e7c027531389921212988cf83261f45242989142a61b107c33782228bef17ec2fb8460a6170ccc396530988c613a422f85f50cbe18cc2b28448a5d319749745307998a115a982c257074e094a969c03925a54c0e2b8872aa6030a3c97d52ffa27e124489b52fd8c76112297dc25307d2095297cc29104a54bde01c84868a4b158c2a345218a4a1a3429047e98fd2226a97ac49108a54bce0c3804ca5ab4b5436152f18dae0aca977c48f08a94bb630b8584a5d70a6c95052e98bde213a973c6350a3d4b961d092dea5c7105c0bb866904494b8629480db01a54b7e19a83e303814b7614886ab0dbd4b6611b823500564b6296dc1d719654b66147806297ff1ab45ff52d7846e08c411a8b19153e02c457e52d5914a238a969c6b109054b4634f870d0e1215b439552cf8226168c23184610b02160c25c865d109d4b362b88724a57b19a410f480d82be11b440688a682cf00a40b352858bda49063328448a3a3185c27451c789e61342212c023084946161bb92aca2f701b40788545014a370e1f781f49b7b01d437384e88cfb19dc33d867d07fe4a126d6c1170b9e16026d4c3f9071649626d2c63101121bc40f381c70f2936661cb87609ae30c9438c41e38106078a6b6c5ff07620682363c5ff033906060c086a50d8e1caa0c0c6fb0e5105f60be80050301358e35086da9abf185c27480090b05355628c845e9a6f18d431d85829a570a641be8272809f013c9204d27809e357a644c04f230931fe0278c8883df013c0f74c71809e45ea5e8c04f1a6d0f1602783c4909f013c4274817809e205a34ec04f17a11126027869c83831124027c1c1009d317e276852909cd30860d38b6c9127008c4498454982f14ec2754bd993b2275437689be8f4b196c20587a4974320240ac4aef965e05445774ae7964a054c5734b7996f22f640d28c5e973b046430d81ca968b305c5a081a5173d2cfe6388b408f832c7c5d081a917391ef605880af1a0d1eee351878303921e123d6c0f100c91d0e3758b448d33079c23b86958fb62092239c3df0c62079c0da89270f2511160c4886288830e7421dc5eb08671d8c38d820b1225013e3d6804f04b22cfa0e1c06d01d308e4007404f809e370c6de87430f7a1eec34c8695088a110421d84330db61b640748d6303860a9423941c38f8235c43de87430f761b6424486db04ee11142208d5505520b2c25d8c211ad903a607481c298f709dc12f4c7998a631ce00a919698d331a40d28b8a98e3069c5cf4c6f85963086279846e8e7b1cf42504c1f8046114a60ed24d1119306e46d89150ec12ff6011848908a92fee03781eb015104460f5811102952dd6013927a962f09f43e24ad78056003a05cc2bd1a2202e23dcc0710a12139a3dbc04104111e8617580a28e2b12240dfc5312411013e07487c1009e06fc3dd87b91b4a471c39c8d2b0e27161c347c021088f32c422a404f837e1acc3e087bd0f721a6434a868f009e03a428e84bf088e1bbc3788c7a888f1ef43dc8c6f0dda31ca027c6b30d321a5422381bf0f7a1eec3dc804f0e2631fc3d08c7a8e271eec0df8d270e261e84375871518e11c4e3e087bd0d321a3c074851d1b3213cc637404f837e1eec3dc873b009e349c38987a10f7a1c54637845f09e636a23d0c1bf0f761ee439d87c1088a10ec35b87a1183e) (q (ReplayFast.packedGroup 6 0x24ac42f929303ba2f2439693870da22e545de832707322cf20eec051046208cc0498b270c4a08dc5588af7065608c411b8ab104662c9c9a78bcd0e621ccc5e18bad072a0f5c59e85928127014457b82370462089c11981a70c9e2a9c04980570f5e05345b4856103ba077c5b587310e662d8c5a8861f0bca0494101c88b1256163a0efc69101261e2c373869f046e08cc02881a7154e05345b485610462015c3d7864f15ee1a6c1ce85eb040a081c35a8b5f040608cc02881a7029a077c5b44207844e36dc3b18603183908163af823704662a9c5b48561044e1a6c34886b30db21d8c48a88db0407188430f8b61233a2d8a0eec0930f0d031e1ce85eb0ec5024e1198051034e1a6c22180930e522da2049c051034e08cc0498b49046e2a9c3278af703ba2dac2f581df0c462db43b980c726561d3c3a8890b16ca2d545fb8157265d024e04980510c9e069c57b8233088607745b585eb03be188c5b68773018e4cac3a783130ea2242c5b280ad16aa2fdc0ab821683bf014457b85eb073a08dc11981a7154e15843da864f2719077611981a715ee08c411a87490e8e2d540be81511a75031e119898b0d49024e11b823300a2069c5538af70462108c205820303fe101c201805716922d540a6874916d22dac2b0816f007e2cec13287fc80a3014434d84430126031a0edc65b239107666368762812708d40288b150126319c2f5839d05e608cc5b3823715a608c45e382270872110c1958561271231a40ef81db07ae0f6c0ec81dd187e3064104803f258a2fe20efca3f046a2c5411b8ad304622f1c119840b040607fc203840300ae05bc6168c4506f600ec01f932d17f1076e10285610656218c21481db03be11f4611847703fa0632102c32b040e0814100842908fa308c9c5409385e6014411a8b15046608dc5698231178e0f440498399071e0e545fc8c45187e4e1c3a48c6500ae158432d8235162a08cc5b38231178e089c39a873318c631a431585e518d50bce028869b08861ed4063c72918c9024e028842107a2024c11a8b1504662d9c11b8ad304622f1c113842924b2308c6ae82f317f200fc40c80c718c50bce028842107a2024c11b8ad3270e0bcc2b08c64884308c45e382330816100c02b874918890f46119805116ce08c45e383d707be30fc3998c6885e708d458a823316ce08c45e38227085249646118d5d018e318c31585e50242218c100818c818f1cc463486310f25024e11b8ad3064e0cac5fc938718c9014611b8231044e2bc404981a507a22ae4028867b0cee17942f485eb17c62f545f480c705e610842a5832706562e6c5a18be6884308c41ca8735175d0bce11889290e622d4a063c23104660fe41ff8bb90e92015a028c2310126069411b8ab907a22bc41138233018e2e6c01f83270732108402b814d17ce1ed42b086cf07f22ee43a48be90d6e01449a680ee80a30e64193803f046208cc21c844300f602040eb87c103220bcc40a823d00a20a22367c399064e00fc214899708fa2cc2210caf1073208dc11881a515720c9c01f83d1044e1ebc1ff89970a9610a40eb893708fa03bc33a87a6818f08c404981a5046e2ae4578822704662aac0638421071e0e741ca8bb917d22ebc9c38be70ac21d2402b874d17ca194c3d3893511b61ccc57f40c78126069411889b50466031c1fd83f907fe2eac5dc80570d9e2fac118874901ca2fa23fec44308620c32367c265087e110c3b9837b05561d44484414d8d36110c39440c78126069411b823115721a6c22180c706561b3a063c093034a08c40a68baf15e208dc55c822715560f4406380bf085211f459e81b50a9623244948b590e6e2f8c3158592829b089c04981a515560f4406380bf15e2047c0a681908b2704840c887fd0b2600f46914b5981260f440d2823115fe2d4e3c98bea96871a6c22186d50e592cf6020855f03222cc60eb80ee955708c43da87b317ce4e1c5f4414d8462024c0d2869b088605343da86cf8e522f9a0a6c093046206945788237157201045ea803b023e26d41e88697044e08cc34d86910a9610a446481b50ffa2de40a68be308b2132428e86cf079f1b9c352414d8d361a4431581e900f6149c225859281272bc421f82370462089c1198443046a2cc455583fd01262e2c1e787330e622d4c0a68b81079a0e5409285e5193e265c59e9387170e0cac06380bf245a06441b0803b008208f49788b72932f00fc193935303210f3e1198093171608c459883fd15e21a6c2218b89073a17ac4cb872d170e2d641e783cd07722d0c5a98d31167a1adc6c74d318872110c9624b59846608dc555832b0bd60e743d982270a96245c995499784662e243d9843904622cc41fe82371556265c113869b08861acc3b18729122e2e1c195854b079e0f345a18b5306f61e2c34f92c50db50dee3b980e0812708c41198b3107fa2bc41e9809317120e742f5837a90a317ac995437b8f6208cc11b8aab044e1a6c1bd86b30ec6245c2a5832306562d0c9078b8686f71ec411982371556089c34d84430e5a21445c340938f1a1e1c1e987b1046208cc59883fd046e2aac57882270d36110c11a87490e8e2d640be8151071e1ca45c38d3106560efc38b809306f54e3e44688cd0b694e361138c1a979708dc1188ab106562f225b5c23104662f2c0d38b6a984308c41198c2095ef) (ReplayFast.packedGroup 6 0x484e9098468a71313b46c85387a16a007c7f25383804600847df5381803e0d5c125537b802a0d5c1bb936984fa4d9641f824aa69f19ac3aa534d85964d2e1df9276a447124491153378f1a20e2997c48f1a45322600a8c88a65b0d5c995c3bf26530b2c8ec52cb9646185c9655317803e0d5c8ca5309859620f442d8c41988246e297bc01f25e30d5c5f352cb89da13ac6c185290b0e2b1c2d7857e98bf123c453889b08d2317c49552c78b2e15fa962c2cb254f1f4442d8c9aa53b0b2c64d529b8ebe1b0a652c01f06ae3292942c39f0eb549c61bb92b8a4db03c40315259859649061df82baa473123c0108d22a44f06140975223a53a4bd28e9c48f1c75474603280632387122413b846e9b4b03c40028da4a37f124423451a7892e4a1a8cec42b085e3cc61758c449b53125c4884da58f5a265e4cb80669b1f1a0434685409abf17f40314d318012327a695c4912705337e247929d1255327e0788c670cc60342644d19718b92a9e19881c08fd3061c24e8aa70fd20132642c015003e381a633c0050012319a63fc7d111d531b600f8497050a4bca635c76b0ead31a66588aa698cf03c48df80d118cb106c1104c63891e32c449584ed09ce14a494345fd833206742fe8066988b028c053864103e9224e13b8892987f146c2244c2d88461b02610c27f04fa37d260ec4f322fd306e19c833f014d306629c8b6697f3028c64280a897d70014258806897d30fa41754be7859646525f2c3a90be6485a5f1c49d050a224a5eac233046e028a470c56f0a3920e612686f911c220e25e6c48f250d2f2e2488d22979307145e04bc797a215fa5e2c41d0ead2f0e20681c096cf140c5b34bc187ca07d25dfc4eb26e649025dec02b04e52ee601585e2975f3ce479b83bf1e612eb605283ef014d2eae11a823302892e6e2dc84ad15612e5644d845685cf0efc15e42df85ce0b7c0e04b8b8be601a25c4c6330c7613a25c3c11702263c625c0c48f08d52de62de858096e7185c591928509d52db601684b109092dae2768b1296d3124413e889296cf14342244b6586660c2a5b1c4ed16c312246914b5f845a337a02cc22f00b1024e1168092840b08bc102483b803220ea0c0c33303011e9611487a496b318bc9634b538d5249b25a8c6a919112d260158c7e83df01bc0f747fd87f21ff247bc22d11ed2d0e011934a967b0f346d44b3ba612139a432c5e910c923a611688e8922b158c48a44238656108a59ac31f0e352cce00d9380966308e49b44b2f821e474a0f1c62f03c52cb61ee8da4839f1ec40e741df8d4e077a0a6c6a702990abe318934e826b17e409a42ad855e10f41564b27896e4d92272c07109c92c963538d2a96471b9c8e84b1585a20ae257fc6e71abd2bde35491a6833f08d40cf4161805a0582413c631104d220e318888291b700d446d4af1882e4dea16bc03705ad14ee03a853a95a71aa499b4ab9883e4ca2558c6b125952aae96c93168d8f0ec436344d984721362553c017093a11524cbc3ad0339262e11d92269257123c60f49158aca117a46ec42f087a0e1a211c56101d615ec21148db8d5e4a9a440c5e70d6a1d8a40cc32d0615205617282528ffb0f341c587be8f8310f421b836c8ea31ab497b46cf8d5a12fa34ac01d1b0519f63a286a484cb0994186467b91b64a6a02cc32b0ac20162301c69b08861d9c39545df80e213a22c9c23b2471163e440892880a34dc40284477870e1d72214c5cb0b09108e19587188843071c0f343ff8dca01c428784e887a308cc11b87910d2e1a6c11a853b004e1eb403182a5097d0dee34a80ee862708dc119807101450bce1528252840f470c26842058732265a0efc7670db105363b386da81c7007c6894093873a17ac938405180a208c411981cd1aa5015e01980ce80a308c41198051012606ac0d4823515ca015c071874f0ea205f45978b2502aa34ea071d22300af038c1198051012606ac11b823103522a840a68b330ac20cac3da823515ca089c0ef8b370c460f4c3c9892711b617942ef85eb165a2cbc59a87350e8e2c8c02b83950cf9077e071823300a2024c0d58237046206a4550814d1666158419587b5046a2b944c0822703be1ccc39b8b35165a1a941ce85eb0c3e1dcc46d805707fe10a41dd8d8683bf038c1198051012606ac11b823103522a840a68b3306561ed411a8ae5044e2c8c1e6839503be015c1ff924683bf08cc118898103bb1dcc35240e380a2024c0d58233046206a44c086490c9a192c597805703ba2caa049c23704621a6c22180931562038c2b081de81c708c4049805115ee08cc59380e316d617ac1038625044e081402b864d11b62454995420580a22bdc0718b6b0bd60e7410382310466024c5938625044e306c0288231012619243258bc5178208c44d581dd8e9e0f3c344869b0b961502071c2070462024c0288233040a038c0ee86490c9a2f143a38056840f08c4049869b08861ed40efc7291791038e118809304662c9c0288af70bca177c2f48bc3178a2ef43a3805703be2f2c07187350e9a1cc45d68bb118420f6408f8395080a2372071c231046e2ac41198b270d361a4403d808301c62efa0efc69b0886077a102c231046e2ac434d84430ac2157c5e48bbd03bf1b4439641dd80a208c41198093164e189411b8ab115ee089c34d844311b6222c33f89272406))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c36c833d24b551869b9927909d5091639d87390eb60fac1cf8244874b0e7c1d2873aa8bf00342c1545da5d2141440b84eaa8b7199c3c5545988c64ba42c154578cbe1122a2ac6a1074e0eac36f5453942a28642338a1ca5fb118422f85ed25f9514611d90e095af08ec56b544f85fe444aa26c2c9254d512e03880771d7951263568908a88f0dac12a544580ee416258bc491162d345e3538d1696bf100c5af48118cb220429eac01327a930660388c18a71b00749c640598f6a01620c0c57103011e963d787a496a300dc5a85237847648da256c02b095904ce3548132a5e7004c9795009823240225b9c6e716e50f4603883d086131abc18454438dce44aa9f6c03327d912be35684aea73f00749cf4bb984762ee259ac55316691eb601387aca7c701dc9f14b1d80ee2c725b6c6a916d9510601087d0a87f1b8c4c5543d866a0fc4177543b87c60f22a1cc7990f0504b6401812ca86f15c490754358d5608ec1e74bbd8d560a6c5de5433854a095291ec799247950c61d3873ea85f1e64384542d89ea360a9f1c6e727c52c763738b1ca8571eac3c25429a15a12b47295427801a0382a12c25504ae0a34170430987060c2413a526d8bfa49b2a11c1df28431b7ca0fc33d0e51507600e87d2a62b1aac98a541b8ece1ce2136c36f04ee09b2a0cc7990e0d46ee8dd87c2a68309dc9a054178d1a45eaa09c33b02154fce01093f297d701a4032833b05551f3e3e78cd082cb1e643a0413382662db4152816517d54f663009370a753005c3e841b383fa06ca474c5eb11d145fe27a82c911cd41e646585b6889f003491242db8d5a113c16d4fb9866e2fa2662c4fb08a50b6e35693d922923ee400686a527b2044c16d8023000a172c2429379091241e42e5848509124de46be917f198941e601182cb26560d5c9d48d25113245fca0a4fb9a7b2044c08c82db1f72504c44d907923ba32929ecc6ad09e60b6c01193d8907f20fc9c04c0d913622e46065415a4a61152a09c11905b6008c002800d0b9612149bc86a509121154229858709e615fc6a4917ea4db0014936541183fa5036a0687caa7b707f49ed87caa66f0d3499b4d178ece077c36f833d1a2d503e00e87d098b71d7c62d540d9012057a9cbc6e709d512b696c84ac8fd300843f449378f4e085c064893699330afc64c8130a6031d9c39f52a58fa623925a9c01d272d04ce15284b102662d4c5f54133854a09540998bea96a71b1c36f42db8d5a00341e782da895b4c04952828f257e09cc12a832d082a4ce40e042db895a044c374940d002e0b6c0028fcd16a6384216dc4ad02260b6c801540d895a044c0028c1d200112b6356844f0d5a12b29a7c7670ea930362798c0c895b0b6ca0680050b96503c256848726f236ec3b3934f27e15036a079170a62b47fc1488255262a094a027d339009d4fee20c8386a7830d9c12b5347801a1a928f0c187093a4782606cc0d08a50b6e63d82da998b4d1c2bf4c7b8d5a113e00683ce85b70b6c63d86ad001a1a9408984f3000a172c242848726f2122429493c10afe161c662844ea783172c696917fa81a2f4263dc11320010b6e356940f05b645225e3cc7b04a50b6e8bf86ad281e0b6c9e04b4986ee2b6216dc6ad004200142e5848509120b6c0eb84fb08a6225c3f6809105a244aa16dc11720a23c4400686a50b96008435986e9000a0024225935f178e4404643940d26264afc16d8b48978f0014242848926f20ddc8c287d30fa20a0c44d93fb1caa11542578587178d503e279802127b145fe86784f300420014356917ea81b165c3b4857f28171de439c54098b961d42a03c11702263eaaa02c1170232402a9d1c1d72745403e08b8119201d500e8cb9380a803045c81a53ff877e47a48f953fd8226045c7d753fb90de216c42483bf24820d2c15f825104c121de17f8876a7f3005c24e8d22a7ef07f41df80b8987f145461f53f585960ae2454c8a910454fce24e92f2a7e311245e8859d0afd4fbe14293808a7f14fc29b8448a7db174429f8486a7d709fc8c253e98692476224dc49b0b1211529f3c42f05d54f9617f92c2989b0afc62653e38c3a13a29f0c2cb18814f7e3e792c2a55b0dbc95653dda7a636929edc81d03654f66002917e983313ac60c84e8895f16fc2578484895b12b49ebc5bf09094f5624b8187050601329e9c68b0d2614748bd53d182263f929e7c28304bd48e62799238a79b14c48fb53cb882208829e4c1131fd545de13f9176a36314c48d853c78b5e23e29e2c11702263e929e1c1172055402608b9008a783046484b53bf82263f629dec651271d4eee0638c29031d3eb608981171f594eae16593aa9f47044c08b8fa2a7731f4c29888b909a14ede247912698db008c00e8ed0906f31b414287e7106e4e02997c01d265d4ed69cf8ecca73700749cd53b385a202429d8c2d105754ebe00d82c923294eb600d82c927571f448ca93a990b60d1e1a382baa74f19b41104841a4e209fc420883527014e961699194a74713ec1698090a74309fc599539f803600647e251ed84fe47b4961539d85ea2c529cdc0211d3d4e662768d82a72f13ec6c153959d9600748554e9b9d36007400c8fa89d373ae40108e9aa72713ec6915293a52624a29c8cb7d11fb0a1c06288fca71b13ec487538ba1be0b4c76b4247906a091a9c3c113270d) (ReplayFast.packedGroup 6 0x150e344869b0a8608c45aa92d7189e05445ef4b0f85221aac13748798d2e1a2434d8465092e150c2638878918700245d5403d80da2eda012c03d004a0afc4614ac985fe361a461c003118600245648b0f1ae52b26344869b0a82110c218830d11862d546c38db51b6e000c11b8231046a0ae45858ac9174e21548c1846908da1224020815300ca32e25aacdb50a6236ea587c231046a05e41b78d87159b326c561d17d19a1230e11b82310d121a6c2a0844308620c3406a8d0e80af08c41198b4d015e2caa01ecd87013200f417286890d3600942a0935d088610c418682bf046e08cc6dd80571b6a35cc6878cf10a620bfc5a680831591015e9ab8db4807b10e422182ef046e08cc05284ed0d121a6c012854126ba0afc01e94b51af900f66da93571b75009621f843100ae0b5c1c3843907920144300844315860bbc03d8465013208f415f8237046208cc34d82351b76361c6b98d951aa634ec3948dc524820efc1bb885b10b22b3458788e717622d5462388b70fa221b42b0803d09e607f4100934909aa00944614ac3a3e2026202bc689087e08dc118869b0862015c05688191b0e35cc6ca854705fe2ffc1c38d3b06ee30ac56180b11745015e11b8231088610c41868d0f00e6015a933c23104662e728f8c6e328912ede95182ee95f708c457d8bb681330264221843905d20bac11b8233014a002c37186a523e21a6c221872b0f32527a8f8c44308720ba404c82370466029417586e3001603828f6c23500ca499c03151d78d5248928dbd1b70571365e37180e098ab465c62a46fd85fe47b226dc3b524ed026623c844308720bac174851901321bf427682bf0d2e08dc34d823509b6330c6cb802b00ca018c14d898b097d365e6cd8d7923ae009c0168d012636365a8ebc43f046e110c11a806500c6122415584b11b2e06fc9048d010a5247c226dc479088610e417582e90a32356400a8479057e13b421c844305d60ba428c8d9b1af21f4c3e888b910b6475a23cc44b046208cc21c869b0d2210c46b0851f08f2135c26d935ea67b072c1e446cb88620f2223cc4390886358417786fd0d221a6c225851f08f2137e00486ca88f311e421c84431ac21a4434d844b0a3e137c17446cb8c2e13aa23cc6cb088610e46b082ef0e061c1437e84ed08f136be00e8d2290f308dc118887888f3110c21c82e908961a5c34d8daf03be130423c89089b5f110c21c82e91b5e09541b5933d0b0e2b146c1533d800a4cf44844daf887e110c91b82b08d97112c6b0843908860bbc38286fd05d213b46d78cdb298a364411b82350d9652bc03546cb805a1a5c34d84bf12121b2c39c54c59ac210e422182ef05d21bf434d844b0d2e08dc11a806500c60a94a2484be89bf08e421c8431001e4aa426f94c38792014299ec7390e96160266dc021003a336a6d7c443087236bc1744d619ac202641188233087210c499e935f80a22e741e4533d85ca112c30b935e9b5f044c5d5c36b175535be3739236974b4cf466684911b5d2b1600b8021196521e65d28879158a02d45594879846e08c443c4d619ac213b421c844305d6143c37e87031add3586225869b0d22132c28e86fd246e35828ebc4d30576474630083b500a107be34b8689046210e434d843100a207bc1e44d618d221a6c22584cb0a3e026428e82e509da132c344823704621a6c2218431061a358406780d5006615026b0c2bf1ac247446c38d0f19aa35cc62991d71935474615f91d1005a009ca5acdb51b0e4d5e687931b8a62341c6dbc2ff1ae535be15f8d5b1afa36dc01191d10056009c6b792a71a05474611b823523a136de6ad93571316332c22586970d3613046d5849108de09dc142931b1b6d4d5e6658d5b087e110c1548d6f26ae122424e84911b6e52d46d554c1832a16a40a354bf875e0cd415854bd8952129c15854bb875a1f72a58d4b104ea106c0e054b9891e4ad2a5bc4f523554986930819ca96b1aa436e54b38c021f82159c27500560acaa58c273065e09d2950c293060e4a82a3ec5f928f952be12787408c7b17b431e8448a95b10b4215836ca957105c0bf821ea953195c3d7832b248d529e1108223005e05fa1afc38b06860d7aa52c02902f11cf62f380430d761cf40764607899a188444588cf0c0d528e23384a08a67119c29954a180e2003aa4cc7990e7506de0db8222a92f525ca4c800ea93f1a7c3834287850e03160628916a93b15b428f549b84760e1aa4cc963056a2592a4bc96b001d52561f782e8954f10545535493866e0ba2916c9ad001d0d86491922d06c152464d5800ea8ef0f941e4528d813a51da448c891251a1d8aa47c56f013a1904291548d870e1abc1384b438aea2d0a948c3352521522e35884aca91312a421354878b9e492aa42c59d0b0530561d18c14a907008c5e64833841620caa40c40704292f0e1cf8bc2a8ff0e1401a827292332ce4141891927e547be00a827d23dd51f60a0819ca8f700d40bc4edfa1fe43bc27d8edea74f033c9d380d2a8f315d439554778c8207daa3ac13d03e92d0e19f8108809b00843f2827d16860132a39c00528b21602133c7670d5e00c413482670eae053420e8333062151c60c38013025d51be2d08580a8db18cc2f6865d089151ae39c83ed06d95166a2c8460a8d300342c04c7d98fa1cfaa33c4f509a551960068584a8c7)) (q (ReplayFast.packedGroup 6 0x160a301c237046a001403242b983fe4d4403f42018402161c34d869100fe147437181ff08f21e6439c86030e11080615c820103fe2b149cc807e857301fc0ff86910d36147c119823517be002491442018d221a6c03f851f03fe2f7c34b8237046a000c03284791b2a14743718c49097e018c8f8843f088650fc15541ff80fe1a6c34882b90c0207fc48f851f004a2f54100806d1a021ef43f08d2087a3044c56b41ff87a214a43658b1d00fe08dc119869b0d2207fc28f46cb8572180402884390d950f46348869b00fe0f4428f891f85721804028843908622eaa1e8c3d11b361f1c8c082b90c0201441da8313057e0aec6bc43d180fe13b410342b9857233941e88d0117a6009469d43d1923e33cc05683d119720ed430b8050923f0f4403f84ed238a366a1e8c2b919ca08dc11983d11a02247c6a38cf303fd0f4615c8ce500da2f5401287651a42004c00f8cc307a2356248fcd3303fa1ef43b28d208f7b02b41188233088610c411a8013003e330c6ac92d91af20c2c6b482ff1642047457a4765846608d4089922885731a4434d807f00f62f4c28f42019a6608dc119925517aa351c0368b1e83ff009492a408d84ee47ea03fc23704660234100807f0eca339203fc20127c610e421881ff1a66023410093e31a8e0ae468081fd013210fc11884311b1a1ef400d80111ab2330c96c8d69070e0ddc03f8bb48f7b023415c820127c6351c65c83bf1af10ae615c8201804a0802043cd330f9620740434201811a2abc6728d8d046e08c41198439086235e455a82011a8e0f241df891f168908060468d9b155e339455a82011af208dc91e8da309ee2afc3de8bb71a012ad60468d7905a248f46d1408d811a008c00e8bd3155e336c671802509b12abe11b8233176502365e9808c888b09dc59942b980ea2c8a046c2370466023415c844517663382222c2b9046e08cc01280ab19ce08dc11980ab2512161c91e921919d90b566c8928885730ae427a84fb1b72009491e42b9811a08dc11882b9004a1f4c3e388b923022edc6a08d4909a248f42948d4f273a0352100c201155d0ae604682d50fa61f1c45c9181004a111491e80250f8e460400087eb156a35f46dc82d1057246a40578aae956b00943e988b9156a360426884d30a52180401e805105ea0ed48fa4ab58fa6226c8c584db8b0e4a22222c0251a823524268923d0a52353c9ce803c85ab340c0128cfd0fa622e4269923d0c02342402882d109b5021e0fe81ad23a2021a100c237046208cc1008b2901022ad2100c237046208cc0448085154102368be941d117208c41198025247a023426c82011afa36046ab84f505a62cfc269420189b2507445c82012966519a100c233046a36e46ad8b53268a4eba046c025046602341008d251b72075c27d82d116810806a0e88b9034610e4218946703ff1804a61408d804a34cc00087eb283a22e41188227046608d46508d7d1a32360427a81d716a62d04594808d15da16242c584d106460b5410081ff0aaa11128bec025046e08cc0558cf0973f01d49ae4b1f83fa3402557c237046208cc5cf8b1f01062aba552c237046208d405a80b3152d021e0fe924480ff08dc119808700fe2a926e2c58723553706372870c9b6f0b449a54db585fe2772679c11919e52d865b080649b2b002c5ea4d61804a110c21883111a7701b45ea4d33813234ea67dc113168d33ce11882330c3201dc0e54cd589121182663c3bf056d32e604c8d471a024f6c6994c4f887e08dc221823512060ac2624c23723d9311e11b823509760192609d33f008d2f5e99f804a9097212c1314b4b8b9e1612444ccfb003e33ca01ec237046208cc01e888917ae304c0408b4a97af02bc0598bd6985700843e94ac3958647ca5f7c02304952f7e11b823317aa35840524bd3887210c430b805117570f245d59266976f01cc9334bb3804a02aa5d5c439086201dc1e44b47846608d491d4ac1847648aa55dc01504fa466243cd25b0dbd1e0625384608e871e0435242d784ee12243e24099813208c411a811705ae1d0c43c8cc68e87045c04c8231046a1d0c6d685a1198621e62e7802902f51d0e6d68117013208c411a85a50b9e05ec2c2802f005218046578ac525da4f3466544478b5e244204cc099022e08c411a85cf1b5a05ec017858728de16942c2860125da111c6cd8d211a02004c9e6444780762b14248844681330b5c6da40578e862d1a01ec237046200f402b809901122abc05a8aba813308dc1188233154602d45504057846208cc04280b101062c7a01ec03d0106015a01ec23704662b040448aa8804b2eac01286af01324b6411c8689046e08cc21c869b088610c42a0803d06222ecc001800510f20a44587922505de1ca405286db26c61d345f7858090f3110c21886890d362eac2a0803d0622026401292d910f21a6c5d586890a8200f46874bb38132009496c8bab0d121a6c2a0803d088610c418891ff1a1e21e66da8cd510f2370201ec0250d5e026411b82310872110c018803d01a12eae01286af013208e421c8443086200e45d583c92546178c1774bab80a21a2434d80250b961d442a385290c0236ec26a88b90faa00e404c82bf046e08c45d58009019e0bd415c8d8697632ec4624815317652ec60aa815117a52eae01882390872110c358918d176d2e8e66581871a49) (q (ReplayFast.packedGroup 6 0x43c0c9817a85270a4c14b81c08c87190c1f981f490c7158c427c4b308bd205e2d080248f931f2415d47bd805a08e417982a5026623143d0c4b1005a019a012c0250b011e468f1825e8ecb29243524025804a5162027c025009d1b860128aa68d3b009497e463d804a18f234dc02528c11a5e0128bbe8d130094a394603804a51b22d5c0251785150e012945c8a7f0094a58453b804a5092296c025187d1386012931489bf00949f844dd804a14fa264c025183111e60128b7288e300945b342df804a0b7a224c0250b550b8601282e085bb009416e4443804a4cca21fc02525d110e601292e48863009496743c5804a4b7a189c02516750c060128d26859b00945a842c3804a31c215cc02517a108de01283c4846b00944274233804a205a118c0250d39089e01292788403009422441c1804a07020e6c48f2359062e00e94b8821b027c08641898e6a1b8206ec0250d5a18cc2e5937928ae121a03fc3a3034100f6012811709521734240848508e2118406f8d370ac61654a2b4025807a00940379266807b01fc11982350402002491d8025040201dc6968dbb1b0e0374012820100e61f4c45c87d110b600f467884ed046208cc26984d10c0207341da82bb057a0b341618d0f0c9601fc69982370462089c11982350a5a14c418080b501662a945508189030e062c31288631946241464e4201a4ce00920f7c187182504762e5924a81c72bbc5ab40998dce137c97640878a621342028c00300c900965e98099087e10c4012838700fe10e41e48051010e118c23084ed0912038c35685cb0eba16043be934681c710e421883c900a2180406e87d3114e22e407185af08d6134c6d540e3813210fc21883870d1208dc118869b08860c342a080d508f2343a01ed1a300fd009603f823b0d5e1a9406e8237046610e422184310792014401287910dca137427082ef173e0c44678803d19f233f46848db719fd009621c843107920144300807f0d5e026467d80dd1a661a2421f82310d3608d401280e3023a2abc5ea8d6100da13b40018275291a151c13b87d30f8622e43f384d31a06332c5d188d1008d047603f86af047610e421883c900a21a94371869b0239038e03f823b0d5e1a943718025087210c41e480510d36038c004857d17aa4dbc23140e380fe08ec34d86af0d4a1b8c21c843107920144071811da6de468a071c02b046a01fc11b8065004a2abc6b08d3b08b209d42c0836f0b5e343c06e8d332822354a06ec07f1a6608dc119823501ba1e4455784ed023a0ae4264836f0eca080418989050056019422c853b001201bc03680e3111207bc0fe85810c0216bc5aa84cf242a057a29dc0dd00fe08cc11b8791155e146408e87a0899308dc06e811d00fe08cc3c88aaf0a32132400487a088f32d54344869b0a8e34cc11a8afb0a86055c23c44c98572037403f8233046e1e44264820100561abc6b0827489932d1c03f447982a62c42189c11d00fe08cc11b80dd0f22356c00f8d2481c704740718d3e8573047406e807f046608dc3c88aaf0a321e8400182b919f6080215cc11d00fe10fc11b8443046a018c62382aa840304741008cbd003e32ca100c11d087e10e42218431002a004c68a411d81ba01fc11982370f2200945ea806d1a1e037403f8233046e1e440128bd500da0024001811d00fe110c21883111ae61abc91b827503de1de42d0946f0e9a1ce208ec07f19f6037411b82330f2200945ea925500da000c1298d330d1208c434d8443086208d412c830b0a8e2b241008b55174e2c2c5a681fd023a344a100c07f087e110c35685cb297a12120ffc5ad234103766788765003234b2043c5a100ff080467982010c060c4c37280870d521a9406e8603010e1aa4100807f087210c400383c90906135c02840dd840201fc189850f010e1ef45b181fe810f080403f83130a1e180c0ff808719d2007406e82b90912240a06ec1ff1a6611e410086030a76021c682807f0626143c674801d0f8e48340fe8697046e08c434d82350992333406e8ab3152e02dc0228529155a4b4c627408788f2080403f83130a1e180c29d81ff09da4fe443c8489120632a4657801d010e4b6c30188790912230c481c237046a240a461c1ff00fe13b49fc82010626143c1198235195200746c18587247d21e630188c3005a21e2461c1ff00fe13b49fc82010626143c6d78ca890f30804189807f0a1e07fc276887919b6348a43cc20100fe0c4c28781ff09da348c011801d19c6230c348c239072111e63018237046a11e465d802d00ca07fc100807f0626143c43c8ce088f30804301853b19f201fc189850f19c213b462186911a26080403f83130a1e33840ff847909b234fc1648d408d23180c0ff8d3300fe13b49fc8d4b0d52080429d8cf90626143c67080dd0dca08dc11a818712721a92189c20100fe07fc23c869b0d220c4a301c20100fe07fc23c869b0d22180c189c3130a4d2ad60c38d1f100604aa43cc01d16c5180e3018879040201fc28787bd03fe13b411b8235156a001c5b048798402180c3728697087e1a6c22184c10d4e03843b38878956b080448fc6e501c11ef603f81ff08f2008c00e801719c60bcc6544603840201fc28781ff08f2180c011801d19b61364671460380fe07fc2768d2303fe01fc2768ba51b06161c34d8697097e180c10086cb8c2e) (ReplayFast.packedGroup 6 0x1d460b50c38d5a41f62e5858520c3160424393790cbe18cc9918200967b0f341a18b3d10fa0f0282fc38f02aa063282cc3230c620dea2d5c3e10b5530f63d8854f1879412632f856304010d863cb812906c1402e332869c9f972db48d0825d15a617b431d866510c608027e4c23924553f1603884789f731a9c9a74d738a3222ea66ac42b086e0c2a3b8c4fb05a21be21b2c7710b520d925bcc25704a60d3413b947125e6161c66a45998b322de2135c4fb25e909a66b9825e809f09a4135804e9f6f0df41c182e09d8315ac2634ebd8ed60dfc3ad4381a6320e0420d947a991b32342479204991b32348484cc98052332274fc0290326390e03480630ae612fa41cc4fb05a620e270ac1cb173207426e2c601235536ee2d7925708a936e630091869b5f16043008dc491e7124413e88f29b5713cc0df4da389f60b4c94a4d9b84fe2fba6cac5a3251136362e585cf2091361e2d292889b034a5c0a34d7d97ca051a6bcc5f3028d35ce059804a960b121c9bc8226901f107c58247ff8ffe0ff432a8153101e2fdc1094d6982d208926b0c33d074207021bdc7e301020dea6adc2ef25460ba2274c6e709d135661128167044524de6ae82ae9207157c69645338aa214ca061c0c315710a1e35b8287120523f638e80430d7223f232dc65b016a24da6abc10f2335085e59a80b5080e085a669c55323f9193632684050f4e334c3b14d538c620f7c0f34d4f80820e3c2f4818e862310ac21b83109a97197c2a34d498b36118a6a3cfb72016417c8489083108241aa6a0c55f0bd201041ca811f041115ee998857b11110ebe1d781c09a7f169443a46d5867a1b549814d3b872e1d8a699c66304452c2e5858ebd20b20b448304d2d815e0c740764bf382a20e3c0c743b1876217fc90b4b99882208925c9c169160b19bc1104b018ad60802086c56f02192bce5798b93160a055c5804b9382a2054c5f94af397322bcc0aa8b928ab3156438c45338ca214ca444c5611111349e6968d2722460b4c7744d2da1923b3c16890ac9a4f0b2c1648f0883230e540c8416d8c521e4c0b68922824b0494692c55f072a1eda690c6e709c534661f0840f0381013e20a804e9a2b165410043138a120c4a344c5a10d11344e00b801d1b9d343e2fd85650401342612d89f8998731c466189389a0b0ca419089f09a070034003800b292d3406006800702f219a40bf4bd5945a096c50148f197aa25a210bc8f1042d33fe4a28a19000e08ec00589f901a6096c0598de899fb001c031857300d133ee4b88045149533e68828285215133ce0598f6899e324fc0038063139a25844e2800d001605e44d080d102a202c46f14cef87921dfc0d1860713a533b62b4856519d324fc673c041139133964e589d5127e002c35180a7137e1c2c04286ef1bb9338e1ab8e3a99c308ec11c8e1f1c2609fc70a4cdb850a408a666c5790e81332e5258573129d330e021896c997b3efc1418fc8997713b400586a304720afc11f80850de2029c3868ed2997328b450c8343147532ce13f8e38988708e46214caf808224fa654ce5d091e397a651c27f1c8a123c7234ca184fe380264ece3723a638d2621cc431c650d761ae8343188531c601f80451295313e3338782988708ec6214c49a5fe311e24b849d2265310e721827f1cc530fe4f4846713d9306660c8a2f02a226ca60cc15302aa26a260ad0412096127470d4c13931a2654233899097bf049408f899297ab258412d896497a7195432d8a8497a308e409e836c978716942c04bbf954a08ec11c94ad061916f62f685bd251208825dbc5970b012ed6164801b24691b5e36b82ac8ab7156c31680eb0f2a35743fb442385fe108a5d9c00d001602945d5c13f0b012e9e094812512b92e9611c83a928d52e8e350856b0ada1b625cfc23b04723efc7e28dff1f92127414189c896e708e42618b67173e38d471b848f16e52e7e11d823916ce0a0c84f849d16e7294c35b8a5096cf27544eb86b513912d8e0038065047225ec4b689610d7638ec021893896c30cd492d4b5784722fa41758b5587e21cea5a8ca6f08ce294a5a3d4ab04452d167e582d11d3d2d06005823905da0f8c5a041c7838e0792594c6e905a613dc598460d8c7e2ca2274c60d09d12d06052833705d52cfe0448eec91df17941ce88ee967708e41f182e896671c0c1764191824a0642448c39711212ca631d87408e030fc411c870106720baa58fc23b065a0c3258ec2c91dc118de0068d370c6d2afe89c84f5228d2ace11c8ab305963b9c2798eea95673b342798ed08c8b3be41df8eec8c731bc40e746378c6e2afc31c860b0c8918e655f863928bd18de31b8ab29623264c226898e96172c2c16982c920f92c2e76382cb1d812bee030925a94b7296c090896e95eb020404189e695df008c41c4aed930624ec4cc800704761a8424480430d72019c36e8e4b182a096c4c44ac98d4608e4176870706720ba2303c64b0a9e181a562c00b047202947dc80a8957f18cc559c00d29092a9e11c8aa705922abe89484f522352a9e86184f521992a9611c87c0920b1044935490387361adc3b148c58b7e1522461c11903a1222619580ec804b044c2d180248ea31ac43a893790cbe0802118c65f0c66165426e8201046233ba03fc17b030617e403f4879805e08640bd426386ee098c8fc815e852f)))) (q (q (ReplayFast.packedGroup 6 0x1e3a33ec22f0bb62dda33bc5d920bd19ce1c6825b11f9196e3718799067208dca1581c08bf718d432e82008b2317ec25f4409881216445ee80af1865164605880b31751102656e8409159505564688a9b152e02d454c40e381c62b9c0ab815515c910165bf8b91166e2d3c5ad84050cb505b691e86e30f321c242b687390b221a9431b816d0baa17963d4923e82db1b8c2c886a50c6e05b42d7844f247a1e64384856d0e7205941d585e50f0a0f843398677243e1d7233bc615038a08042ff81468bcb1b8c91e87990e1215b439c8661247d164637187990e7216443a287848b2305b42d7887502ca1e6439c85910ed248f431a816507c21e6439c86e30e121b142b682010c2a29d20b6d23d0dc61e64384856d0e7205941d5816d0b2218d42f282010c2a19843c283e125d219ce951836c8bcb1e643b487388b230eac37185d526e2104c1f081c1154a19f20b6d23d0dc61e64384856d0e7205b42eb85910baa1ea410087450c6e1a922c8c16d0cee19cc2eb816506d2046c91e86e30f321c242b687390dd218d410086610cc619742c88c8f17c232443c7891d248647222c8c56d0bae18d410086130cba198c30a90490cf219dc2f085e515c21e3c4918925124e231c3ed81b50b22112c28f807b11061b3ca3a928d16122bf458c8a9f01620c8c07546cf932a2dc435286d10d9d2b8663b8c2515062c6c8f6947500ba00ec5c2837b15c105b60b2836902364bd491e86e30f321c242b6873902da18d491f416d82361b8c3cc87390baa1d1c3a2816d0d494bd697a92fd8f52175297ad23d0dc61e64384856d0e721854330865d0f0a05b435292e98d8a29d6395842f079105b653a8a8313da0f740b64c29960639b413f8e44818f031c2f5818d98520632379d41b0de6077a23fc6ad08fd4b9625c84610bf201921bec38306fa070296fc005002e36ee24887d31222226c6dd52db8dce185c27152d99d120b447ae4fa5875251f275ac5a118fb145c23084b5097208040cfc5c7238903a600e802100463ad48088fa506d64f142d2839104aa31f40a4819f01d14b5e1b5814a9a5f4e0c697909ea5a71ae49c852cf804e01b407893a692330ddc48c4265865e1054132529b875a066255ac01315694a5e0e0833902994a563b386a71f724fec3ad48638f321e6c29144a7894e218a949c7d1261101460c980509fa72c8c373861709da13ac294929e98cb034463280d29907002440b4c158fd64694048845703aa4daa5c1c27d050a3f4a2dbc931119a16da5bdc17d02fe04541114b778abe222a3cbc46718290ace15982aa8323064494987968c572e0c5bb86290c562dea5bbcb8316ee18c46414b838c4e18b43178b828dff18fc37f851ca4f3101c32d52678e8e160292ac23f1809491e3988580a48b08ec11c8c7115bd33c608f8121143533a60c28ce919e1340631b8d01247f1da41004dd9867a0aaa650c73128d113f62a887af0cae13f2602cb03193a127424890c6832317940c84b039c6a4304141909e95bf38346508dfe9317373c6ed8dd704fe123c6e8898b1bb12b3e3d79246956f19443298c04917b17842f48b0289fb189c2f088d3117a13f254ec48f1c31102656f8ab7153a2b3c20481510cb548ee13e827f1cad48d69158cf91c9948ae13e827f1d01417e090905e9da33bac78782cb1da148a61a293e8a42b08d43098820a35f15b410044cfa35e133a240c5370066128c24051d18dc61e6422787850e8a1ce25ffc4ff04010c4e37383128bab1b8ca1c423197fe17543568dad01be08c48e8520586d61364a2394bf0e7d47fe03a84789b8716142c185c50b3608021bdc32306f533360528dc3014d1dee3bd8ccc8f831f042d551fd89da48f2470c0090146238405451f98aca15cc06851f188c2077c2b68448a3db038435286ad098d479e2478dbb1701474e29a84e690c7121424188632015474601b932326260b3608b82cca38b0ae42bf4d4d9a9a20328d5c669173146260c994a49c7b4cfc0244e3780321f2a712c02f231935f694d875a85131a9c9a040c58d76179c69d80c50511228e1bb83bf231120262dc8200839b09cc12a8271009e094a088c111039a461c357839109b20daca2385a5254650f43a04391801213641b585a5012a052a0e6c023002e044468980711c7201b46f380090476461c0e686ab072238dc5e185af191613cc4044391822200241c891869013489471e41cd8046005c0888009230e38ec0e68e370723172c5e141cd8046005c0888d1300e238e40368de7230e52cc0e641118476461c011801723560e4471b81130222003c0188de71012050c43a85830b5e18048d884791c712026088823b230e044c00780350b4a35f45e14111a30e044c11d8111001d056e1df91e68223461c08981110b5e2f0a088d1ab002e008c71981111c4a00d470980311bce07f48c381131a260e4471b8fc51c7223e445088a3103620240ad8185028a07540d683bf1c61044601191ab230e344c2d28110872308ec01c8390861300c418451ad8d5e4a8a0e6c531039937062878dc0a357461c08991ab006a0dac2d2873f076205228d5d187022608ec007519b8d5e0a341be826e9a5301b469451878042005c708517da2fa008400e80171b9545f68668e0700223a9a866c0190026375a864c4f7191522fe34988be9237229445b891a982f) (ReplayFast.packedGroup 6 0x16465d2873e869f0d3c1a98ace85b31a843aa8ca105b1116638280a105d90e4e3b382ac86c308ec11c86d686431cc40a542d98d421d543b5875d0c6e003400386a30f0a1e0c206949b029e05ec2ff82d92092121c1b081c507260c842c8845914aa2a0c4dd8a710bb6119c2db91c88b2326044ca8321182626348e485db0b6d07160e29476864319c4190445986c21a8400386370d461e0c3aa800d0eba1dac3c2840d293605ec2ff82d92092121c0ea863107261164190c6750ca6195c1908a4c88b31a843aa86a30f0a1e0c3ae840d000e00343b5949b02f617fc16c86372092121c0ea83930c6208ac1b087af029e11648e48937125d11664d989b10c5e26b21c9c637209215ac11a86150c260f24a1d843707c20e4c2c884590e810e4e2b58637000e08ec00586a30da21c24186936f0a3a036422c91a117f10d8635080070c6e1a8c3c18755001a1d743b58785081a526c0bd85ff05b24124243814f150a26f454a8a730caa08a43d8865b079250ec21b83cb07c20f944fb8a27133e18c43178a570ad62bec4ed8393047e197c1b08a7b08b23ee42c8465f8dd21bb454886d1246118be2ed84670aa218ba32dc7b10c6e41245398615038a08d4100899f14ae153431885db08ce18be83c87de8aaf1bbc3788a8e8927124c500445b847608e44ea8a5113e24954510432194d226c453985db0f490b6635186a10eaa1dac3c287830eba1034280870d2936053c00582d90642186c1e483e50152116a249c9c113f227744a18cbb141d116e35187850d421d7420687830c360f2421b86110eaa001c006876b293605ec2ff82b91b5a053c31b823b001608e47dc85a117860aac6b6830d08b6019c0678d0f09fa124c4d289430162280a249c493015e02cc4d844fd9f423a6427d8f8c892724f44ad92791995116e06d85690ae6332c4d68a5724f227fa190c9af17a618ba16cc4931f721a8c35087550ed61e143c1875d081a14043868007001a526c0bd85ff0c6e08ec00582390c3636b45e182b907921cd45e4854d086e0f2c054872705560c8422d840509fa268c4dd89a11302269c4db8089047e1ae416c44938d421d543b586a30f0a1e0c3ae840d0a02001c006949b02f6053c7dc84928a0350ec1f181c515920b7c5a04493800e1a84244848508be1a8c3c18785247a14045e9862f0aae176c54189ed0de24554249915e8c5f299c532840b03b624bc49a8d5d10620abc109898f034651da2abc63709fa189c316840514f204fc5e445018912117c4d189bb136626f44d786f10bb6194c6d0888289fb155c1148bd30f4a27dc54a86f11105116e00386a10912121411c848d0bb6349c4f644058c5a18bc4ce4321935e299c4e58a1713ce08a45e9840b07260c8456743c7847608e401d82ad0762330c6768960875729944f39059131d05e64aa86b512ad05b63da87b31519059611c823b180a0594142827d21e1059611d823901c639b2035c79902ca1b8c39c83ab02da0fa41e38339038205e420985d500d6197c2b384050d4a18dc91f44058d8a4db2035c3c702ca05b419c87990e720eac1f481c102f216ac208840500d6506ca3c440582da1e6439c83c706721b44981406b8f321b8c0b2816d07d21ce41d583c7067207040aa806b09fa05e420985d507ee1c0c374872b0d1a153491b928f0cee116c3a5887517922a7c57988e7080a1e8c6058c11156e1b3a22dc6a508b6356a27ec16502da0fa43cc873907560f1c19c81c102f2104c2ea87030dd21b1436987431ab619dc22dc9cb139a273c4e489db00f613f20bcc6e30f3250aa0aac41d081e1e12035c2770f321ce40b283ab02da0fa41e3870300d61a8400580071592120c03380a517a2330c003800d02f208ec005823902da0f1c381845b0f32506c6708e8101c648b4514815112d9038e6518c9c80d7035413b816d078e1c0c22d816507d21e6439c83ab0672070432d86e30d4a1b14395868d0f561ab43a587850baa0ed4300887511162f2454f806b02fa45f496d80e31f5e05542808f291d0a13d4792415584ee01ac0aa93db17622a846468e26954301145d843c78f32506c1e34a9f8d8e35b401480669537198c20881c9044524c60598f2e91a31e2433087848f1f158c82482270ba919de114822f1559142e6ed81d71c5510266618ce0878f1e64371870709da05940b683e90e720eac91b8769081223440e087ab0f0a17541da83c70b56346420886010c6a4124447928f0a1608d429682011b5a11fc23082e91ab615bc1b5874b0d8e01ac071850122fa3ebc0aa93db176232347da4673865619ca202c92f1262357405f878f18121014583867717e9239e6038b9717e249e4601450b82ca1e6439c816d07d20eac46881c10f5618442ea450181aa05f41da82bf1116038c79488e71e411026280850b0402184c97e40e381aa038c7a2815508122a8c0908a9b1541038e06a80e3153e3d440eb8e9895470554204812116562aa40578b4c95432c840588aa2953f055409084089537055420480b5016604845504a9995be2e0c65e48d18f321ce437188d10f0a47449334a979332304c4c686b922d51b3e2ec86ce94eb02bc7cf48d1a5122342491c1fb0b5e30640ab89688f1f18a43c746cf8f6218a436748d182da10bca1d48c786721caa445c3e905ca0db2441c7b10aae18b4367c88b1aba)) (q (ReplayFast.packedGroup 6 0x32611d830f01920504107809305b21a843d5875b29360e841c4839f0746197c67e831b134225844e389c3138240d411d8239072e0ad41df87ff06ae048c80892a71e6503260a0820f05b21a84209821301921d6ca4d83a10746197c4eb8cfd0635084e10782d9082605040d2821184761a8418688dd0eb50696003800b019e15a406c40c984760c3c04980c90c92083c351800b05b21dfc9b984130eee0504350800726f215340d282110ac615ac2b68ba3042e188c3ad949b07420e8c67e83d912c22d9c47b42118bba1ecc3248a65135e28043118229080e0c543fd80b514b1069604985dd0f66032410786a300160b643bf937308260504350800726f218843ad831529360e841d1865f19fa0c6c4d089cd10222702064c2d90efe104c3bb820f0a9a024c006800b136a2a2454582290caa1ecc2ee81a514be18b433f888d019249346cc8a1f07c20f240d181cb042608443388407080602b41cf917913f5069604982d90efe26d432a8a89041e104c2b1856b0ada163c0d24141801a05042c245e5810a16d6021898a87fb17742ed8a52834b26d45358a4f150e06945044245952e260a10bc9bb152629545388a8f141e069635a82168307195432889b082830b643bf8775001a001c0c1817b07461d240a7820f0126492c9768dad034a0ff41228981133a08a432a899b0f661a4c342854d000e08ec11c85b51196242c6cc87df130e18b49bf8141154a263c11a856f17464b02122c2390d4209121fec637001617742ed899b14a604fc2b9856b199a07ca0d2c14f0d42001c9bc854d0bca17e432a81a507fa084c415882d1aba23342da85dd055e2a4a2fcc22b0a9a26e44dd87b30bba18c49c786511362158c2b385650ad20c544d789b7135a24f405686eb0d6a020c95745e5845626ac5218a450caa1ecc2ee8631271d16de35185630ace1c1a2c8c0af175d0c2e198830a8b1f001c11d800b061a0c3c19880d0841f0b6431b85e5041d0f0e003823b04722faa107c20f0ce90c6e11d8ce10b1e0f0a143c9231832257a107c09305b218dc0068007041e10f41c4876b07420e7c1d1817b0f520804350828706361b7a143c0070e560a1c1ec831b00d10f6611d8239246a0f622c7c27d19b510664d2815312c90f6611c83c30832054c4dc83d9136d106611c897b12f20f6635b90d2878708ec11c8ce120220a0c80c4287847226844b08153203625844e189d7050e2d9c18dc5f50e7d0a1e81d8357018d083e16c84190c6e0034003823b070e05ec3d48749040206542fc859081270b6431b80930f52083c2db8200841f0b6400680070126060c20c817b07461d24540820f050e0c6c1e1865f0b1e496a1e1d451047608e415689d1247638c414190b0863726cc20c823b0e922a041438a07080e15343d98229000e002c11c83d903820aa41e589d107360c6c3df854b0fb6245c32f86d114fe0f0c44086cf23f22932368d4792606254452680431a59197e35086df0ae2358a1ecca0707b2163c4e8865f0d9e1c8c6b146cf847608e42ff82ff19f117fe11d82390bfe0a0c1428f528cbf001c00580fb019d195e17f91048bff08ec11c8f5b04fa3d922c7c437140e26cc003823b00161a8c11c8d6106760cd41568a7f12a2033c4f68ba3015e297438580a70dde021474b43d9886e281c350800726f20dbc4d9823b001608e41ec82771ac20cec1568951019e1b6405784891bd21f146f843d9940e1a840039379136608ec005823913a20f0c3918721259a159c2b68a4d14d2036422f80e3016a37d21e1c9d115021a8453f86db0d6e3a02143c54d06de001c11d800b05ea0c3c132830d06620ccc05691f901a2274418b895114fe2934294839b0e7a179c021892d050d083e16c800d000e024c0c1841902a2281c10782f905f70bec1cbcf8304760bfc87542fb8e86514217cc00700161d2a107c2d9001a001c0498183083205ec1d18151140e0a5c3a48a81029e26cc11c86a105f20f6451e820f034606944ca86430489083ea2884070472083c50e836d07d60f2c1f6899507862a0c2c782ae841f101c3d98229072e0f341e1887f10f620c438b82fb041d0f6611c87770f821cea17cc9b305b200340038093030610640bd83a302a2281c20382970e922a0411c85ff147a1ddc3bf87c1150629f450e862307b2193c32b839705f117fe01d854d15021ecc4d9822904720ff41db82b513da4ddc50e839716aa070418b81030f7e25443ed8d2c82a308ec368830c812726cc16c86370d42197c51e80930f521eaca4d8a2f0eb61b3c0a889750bfe0ec4100834904761b5c875474b81f2033a36bc9b302a225d436b91128e87513c7b546d7800e08ec00586d7061a281c12d82ff13a21f647c146d7800e002c08186d1140e033c17f8f828da3040c003823b00160c3c19791f900cd1b3e81f865f147a024c16c87ab29360d24517467184720fac568836c81271a843b58093250a287218dc23b06360c3450340938ce225d43b58a810f6610f421689b30cbe28f41fe823b079a1a341d089d1061a281c18d80930d661adc35d8a7f26062932346c76b0ceb1a843ad46718ed61a8430ac3a30eb50be63d8822904761e4c48e892917ee152c10a8317015a0be430a465f85b2196e3bf94648caf068c0d383c907ca265230ac1c119aa281a2dbc00d000e05ec0ca85f90bfe) (q (ReplayFast.packedGroup 6 0x1a84003937900c2107c09c82d90016034c98681a300c2002c00386a126f2107c09c82d901a62ae43428b7b0eb61dac11d8239034e019c0c9821307271d9c155435f81de0cac18e8a0a8427001c03386a126f2002c3518317066a2a9438480a306be08bc10981ed0f620be42398631055e02046ae89ed06bb2794328867c85f308e44c28c131a4d0b6611d86a3061a0c3c58f832f1a521c2420e41a78d421d6c3b58061083e001c34986850476002c11c80d315722dec0d0811b0726069a0f6c239150627d41cb8a54834f260c4ec83df012504e6030841f0d42001c3498685001a002c2b3856d0aea15c419980d3261a068c55c83d90c72070411b82f90eb62dec09c8157034207b40e8877505b2274449f89cb139a27244c189d90bb608bc20281a685b3002c03085750ace001c20f833301a64c341ec8ab90c7208dc00681c10d420be43ad81390d261a145bd81a103da07443ba86010ada02941e581a30ae2117c35184e7047218841f482ed0e3e0b6217cc00b0aea159c003841f0666034c34287491ad2106216cc6390016001c06986a126f21a4c3428b7b0342046c16c828706ba28dc17c8a1486bb0c9c117823b0d4608e40218165180a328c4c58ccf1cf2395c67f835d22fd18e63508ebc8c4315b491e827700c2107c19983d90e4e1d9c32f45f98d461a844f28765131a2cb452a43d9801615d42b3800701a615b42b8845f0d46139c350937918360ce4390833d0e460f340a9841d0b2227943b28a4b07b227fa2c8c23b047248d46024559847608e435d8c051cfe0b2c72b441d847227444df89cd072e272220cc0070aea15c4032856d0d46070492d865f0e4e1e7c38683e90e750cce11d833306190dfe20f80070476002c21e837f061a034c55c4407800e08ec11c8406881306e43c44407875a100e03282ac87eb27c437589f487b302140598ab31d2d0f3611c89511282253c4a5839788ce349a1afc6a30e1225444a3895512b2253c4a4894b1282251423386ed0686450218fc93b08e62562143c947128a25241e68286841f28ac5308a39041e285a17cc28705b326240498a32850f0fe41af834310e621ec1e04213945a29b451d8a19041f1ed40e3c3f91679069e3288c3c82a329341fe8a4b149226344f2865116b10506195825b071a010c96940c986ea4e12049c2af0c62071a030c0c90ed605043508007041e4de404982d904761eac3a48061050e05440d3821305670cbc18642138ad215942b1854d001a001c00586a3034a0c549b993e30eea1dfc3838213136e26bc4dd94910dd640f480683bf2065084e17c831f04260acc4fe42138caa08a45d780af13fe280450785db07a6084a18fca410b22282a17cc655045225344a589591292176c1e98955042718b43da86eb0cf5069e2c781a5034e26c45018a6d0f6a0c7c109894f056702bc7a24213945a280c2008229000e08e406d833b1996497c0e085db0076016c1e5897117e60e3c9a941a78b1e06942a6800704721a847a281830ae60cec92f82b3038200ec02d86b30796069c05a89fb13fe25942ed94a30d0e2fca0d3c9a9134a26dc4af8401063e08b41c7920083070fd44d280b31279054610786a1000e4de40a080c905b21eac3a48061050e024c11d800b0d4608e4109815105f2060c03385650ad612f41cb84e70422100c0d383d907ea3ccc13f8f4087eb02d4058894287b340842988f34834f08ec4a78a0317aa02bc79a41838282032410780930d42001c9bc82d90e9201843d58287042633f4363811b02a20be43b5823b0d4608e42b9856f0ad2040c07f86dd030607043ce83690e0e1d04176813f07ea09143bf822b07b208442019453034e119c61f8bd5047e40420d3c6a30d42293c52a876513ca069c31c4403847608e480f901504fe412a1ecc9c913aa27344e587b5080a18ba109c6a10762084c2b9856f0ad21b7422f831b13921e5c4e64213800e002c10991f90aca0e5c11d8239204e406c13e8e22872f268449f89cd01623d12109c6a10dba10244b0893f1392084c02085631c3e386c22f8a9c850f159c2ba857102720ec40ab82131986388a109cce912c1055e3b5823b0472084a09cc5750ed6001c11d823902a6204c6ec406185b203243a487ab0ed605043508007041e4de4049823b04720a1c1d8803b02a20be409c806100b6055c109c6d31bb1055e0ab89a5135a24f44db82131362119c0598f9484270c74006800700161a8c2b18315135e4dcc3ba877f1376524431686eb07a61e54492820b0ab1055e2a6800b0d4608a432a815713f628c451489470f6a176c05789030fea1f6c46088d30a6628b42b1831514564dcc3168775146504e617c803b0a9a001c10981530422055c4fd8a31072e019c51485690bb61ae451694a302722cd21cbc23b047215cc4a380af0af63da410bc27f1ebd084611d89a9134a096c10885730aca24f467989b0842326dca28823b0d4226b436e86b90cae3d920a9c0070aea15c403340c982821a84003820f26f2024c16c823b019208443d5875b061e526c1d083a30cbe106467e821702a626841ec85670aea15c44d88cc3127a26b423380b31be1085e67e865f047625841ec85670ada15d42b8897108be330c5b1896d08ce328c73942118282083c10882d8842727140ab89a08193050410782d9019208460d2841d0421) (ReplayFast.packedGroup 6 0x26fa1aecec7075619144e342d98d461c2c0d383dd063e0b641d5893e81cb024c02b8061083e1a840039379001603942b284c306fe526c0b48cfd04ca034c1ae431f8a660da44c241e39f323e2c27a8e9682a3069c16c81e281cb041404980570e9204e4030841f001a001c11d86a30472492c9768585101e4c345c987750efe18e40568065055a2f0c39d9377177e1c24290839714c6272c4c78a4914ca0e6c2f380e4820b024c030841f000e002c05180a5163e158c8de835c8127015c3a4813900c2024c3ba873b0d4615bc2b487070d42001c9bc857308be1b640b6841f0a9a003411d8239073e2b14a4d81ed05da053c0b482f9078608ac31882ad083a04140a8831f17862a640eb83ab13160f74022896e863f29345298a4b0bba4ef20a8c45f0d42001c9bc854d02a232340b241058ad215bc2b981a304320414552831f08e5024e09c80570e921a842b9856f0ad2018420f800726f2002c35182390b6a1c1c3c48b4101520be40f683df0e761f041f0811b0792068c04945b5801a018420f800b0eee0744407930d0c7203ec3ce81c08aaf297c51f8a870dde1912299c557010214ca2abc93b010a263a22ccb4505920b2c7574409928e0d0c4a44405845e181a1ecc23908b10a9e18a8a6d1462290451083432621015e02b81f38eea51920dac49104fa43da02bc6a10eb61dac030841f0d0a003402b81a1261a529c0da8637001a0a9c07a81f2854f18dc006800b054e029c0f9cbab03e50a9e31b800d000e08ec005856301a60c3421b81cf975607d20dac0610342107c31b83ef03820cdc0fa888f17662b220d0c6a3037610220a0d169092239fa02bc6a10eb61dac09c8061000e4de4006800b0472015c13b81cf02820684176807b014a15cc2b480f50dba2a5c55c822b029e06d45418a8f14ca29c452a87b5080a0f620d0c06102721a843ad80570282073c13b800b015206842b285690dba0a9c1fa8af50a670da44a643f5800e09dc03386a10dba117c351823907560f7444385b512990f762ab83f4875708ec11c8ee11da609f46ee42a7800e09dc033845f001602a43518239127626144c785e51319068603081390d421d6c02b8141001602a40e7800726f21a8c11c84e7034215cc0d383ab127626144c8899d1a4e02141ee8ed10a620a9a1d5c00b034e02a41b483ab0016069c1b480a90a661bc478b45338d46002c27381a7015225044f889e905b21bac3bf8f0f083313344f7436995ea02244a041a180c204e4350875b00ae05042bb81a101f20d76925930c8343003403086a10eb61dac09c8057028215dc0039379039e002c05481ed05f21a4c0da841f0d0a0c7c0d0924b294d0c7e31883df0f262494105891d11821a8413b86dd08be15dc20f800726f2046c04981a3261a02b407d81c106d2116c18f89ed13d214cc4f2431f81121bb438e8a48836b18c41ef8793124e06d420f86930d0a11cc0f481a302364c34a5380f9034105060e782770ed61a8400393790d26153400585630ad615bc03381411a0a028c1e682f903da1ec431882af124a249c6ae87db036a0c7c04087e301de046c0d08cc2863f27b41ae89e882831a8413b86dd083e001c0058239163e0bb40698a9700f64c340d18473063e2a3c52a8a330282283a0e7c2770ed6107c350800726f21a4c342800b0d461ba42db87070e1215ac2b78b1f0dba019c0698a97261a2ae45bd81a30342046c0e78a8f12b229545198673141d015e32d805687971a8400393790a9a08e417682f9079a08ac0f687b10c620f2c4f689e913ca0f66328862e879708e4693808107963b420f6c23905da07b453843cb8102354c41281b50fb6249c07588270a621bb4536437b95ea0dec4f889f506561bac1ef855a80af04e4030841f0476002c35180570ae615942b58707014a069c16c893f0566078a16cc6a30e0e08e417682d9130a155c0428f1685b31a8c383823905da2bd416c83ab93ea0dee2ab8f1685b31a8c383823905da08ec1bd80ad061e4c340d18b2d13d202cc4ee41a78d461c1c11c800b014a0bb44a68a6114ca263c59886ed15ea3c5a02bc6a30f1204e4350800726f201840058239034e158c2b485b7014a0bb416c80ad019a015c1cb894d14c2299451c898f14022cc43768af5056a3bb21cbc2390016029417681e3072e261493a899d010a0a9a1cbc23905da2bd41bd89f5148a155c3228b0a86f708e41768af5080a0f7c15389f113c610643758644854f0c8c2ab855a83c708e41768955128625644a4893b12820ad43758b3e80af01840d386a1000e4de4351878905b202b42db8239001615a42b180a505da1d6c09c841f0a9a068c10c839707b200ec03286c702360eac02b895912762cb44a04057880a00ec3b5854d047608e402b82ab062e03b43fb8d5d2406078c93a87931339015e202803b0d660a9c0e083cb00ae1064042837b255e266220cc9f10832261202bc4050aae015c4f8841995ea1a621d5c3ab12990f6611c86a10eb61dac11d929505590f1e4a0804112c50e5e2b48563000e1a8436e8067078e339216cd30d0c3a0c520d3c6a10eb61dac09c8061083e1a1400386a3034e15bc383821315722dec0a7805b13aa27444e589cd1392260c3da8651080a08ac317405b847608e419d805b0551084e350800726f208e407d80f901ea496c176841c834f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a467d823f01890be61c48553086509163b5838912c227344df89d713aa2d9c2a983250875024e01f80610c6e17d425f82010b5a19bc04942198ed61cfc01f80610c6e19b42cb8200842725e44b186ed12f9078e1b489ca80af10d4216806100ae498c0ec86390441076635186630cde1e2a0e7c76b0712264c53c8a770c6207620b4cba717be25ca02bc68d073e1dac350875501ca1cea021cdd11a72373a01fc0430ace15d401f80610432015a02dc7330641015e351878508220e62021c6a1000e1a14030800d047608e402b876b008615cc0b486dd00b60cec15480f924962d1a0b4c1e3007e018402b80430ad215cc3b586a1000e4de411d82390eba073c3ce8417293605a40e083c3066e040419d816f0839078e01f806100ae010c2b4856f0ae61dac11d86a304721a843c287830e0e2a6c10980f904ee1b740b7d23501da42a414190d28087018401f80570ed608ec00586a304721a840b786b30eba105ca4d8169039e010c10c87850f060e640e285010aca029418f83c307ea0ab40f189608433328402b4093834e190a021c061007e015c3b5816f0d66073c350875d082e526c0b4800726f2003411d800b0472158c2b583c3055a0e6439987310f3a11840a481c104320cb41ec80d3048a024c678896d1272258402180e2843300340a4846104761acc11c82ad0016116c1a0830f04323114321841d05f22a6435c8cf112d90e66003823b00161a8c3c2878303922a6c93180d3086e0c320e7c6a3073207ca0b7c061007e1a8c0b781cf073350bc1b0c6a30e0a1e143c18411039250ea0e7c16f0ad6158c276803f00ae1dac350800726f2002c1b08503039e028c15f8265072e2c7c36e80d306fd0e5e35183c5066a1e141f881c086ff08ec7cf9171225e45ac29886571a0d099611c842b27cd073e2b1803f0d0a018431b800d000e002c0d3826501a6088c5a3842b039d0996030803f034e18dc006823b08360c3421b826486c305bc2b5856300c200fc02b876b0d42001c9bc823905da0d8420d80c70dba019c20e875d293605a46618e8086c30184350800726f200fc0b785630ad60d8411c82ed079a1a1431b800b01a60dfc04082f9034e07dc215822286ff27dc4f689f113d227944ee8653065630fc0598cd286c308e41768f0b07960ca611c832882df00fc350816f0eb90ca676a8eef05963c5a18fc533063e279a16cc23908b23a8a159c6370d46069c0fb879d07ca1e120b7c03f00c218dc006800b047205bc0f982ed014a0fbc0d38265978607d20f9c6a3283107b62989286834f1a8c0dd81b90f1505be02b876b00c2105ca4d803f001a001c11d800b0d4605bc0d380d304320c3421b921f248e1e120d3c6a3001605bc27385770e16029c11c81a7097a45c48ba90d316523c520d3c061082e1a14111803f0476015c187876b0d460d841a081c1046e1e743c2416f80c2105c350800726f21a140b7831527c6088a0b7c06100ae1dac20b949b02d200fc29a8fb9000e159403286a30e16002c053823b04720ab409c8cc302de38ec6ed8b291cfd04e600385650ad2019c0f6896080af00fc02b40cd847608e491a823916e6434a063c23b08360aca05fc0bf151a1ae452940bf8d6e1aec52840578d421d5201fc00700c218dc11d800b083e04e402b8749007e492c407930d1726053c31c80c71ac633f405f8529019a034c1868b1f086e07dc0fa80a7023615ac0bc89d712c22d9c1064179998603b20b7c23b047239e46598e4881db08ec11c8e3f24563932066c63701ea07dc1f583f30e75031e11d82390d420994063857306762d72063c0070476002c11c86a101a6159436c8402817f07cc05686a1000e4de42a6800b19fa03b406380d3017e275c49f89d519da0cac0b740c78c6e08ec18680cd086e031c08d81f4817f02b4003854d0016034c2b28c71017e255c4aa894b02f20ca422040ed847203d407d9495034d02fe1cc832701da05bc3fc8a81017e0ff40c741f3800e08ec11c86a112e215942b486d900ca0ab44b0923516c507b62b181e399da33920d3cd630d46036c2b9856f0ad2332c22f870b14de27344f48151808a1562063ca6f12e229b44e6839b0d6e031a082c9d7127e25844e589d30bd61012049c23b061e08e454c893f138224c44e6403f80ae1d241b781390d42001c030823b00161a8c0498105007e2e8c32f86d9097a0e84132856509662d8427380d30e164c3407281a702a20f7418f83b503c63b845618eec81cb003400582d8807f0414049813900c2107c006800700161a8c11c80e5007e2c7c17685110e0e117c3ba87770aca0744069930c807f0394082809300ae04e4030841f0d42001c9bc854d047608e401f85630ad613fc288837f05f20f34a4d816900ca0ab420e8d0519860e5c98680ad01da1fdc6ae81f3055e07b21e5cc3f13c90e5e02b8061083e024c1bf949b029e041409c800d0016068c1e582d98eea1ddc0e8403f8e92107c2a6800d000e08ec00586a308be1c2c2b284b506fe526c01f830d01a64c3411b81d10eea054201fc169029e08ec11c82ad08c60c5c21b8341061e02b410c921f05b21dd439b85ad072e298c4a689cb12de00fc0b74397847608e415686a30e160c7c1ae836915320e5c2abc98513be047c4b143978d46002c27382391616155c76886ef099a29b21b4c9d50dde) (ReplayFast.packedGroup 6 0x8943dd873100c208ec11c87990ece0bb41569245137d05a601f87330e8e1eea08fc6690c6e17c4100854d0ed6001c032822d023e28545098987128a0d041c78081019332ac064411f8ed6068c003806502d2047c4c680811295047e33486370be2080415f831f0ac615b41ea8395001a05142a6822d07fa17a408f804101020f6c1ee899113320dd43a394a9133d047e1ea81a3127625544a7811f0f6a100c20481c912a618943258d6503c905a61ea8395001a05140038065047608e40c783fd041a0114020893f12760aa408f831702d1083611c83db1b9e0d5c6e5418f87aa0e5411d8a29131a252c08f832302d333742018ea106ea0782041c1a3000e04140328057001a08ec11c86a102d2063c0418365055a0cf421a83a70d66356c0a28361045e294c4b68a29131a252c50a8081023e100c1068ea0845f015c08281a302d2063c041800700ca0d941d3823b04720ab4359833d0d4210d46ad8361045e25ec4ab899b04c6288c1918d40845f015c003810500ca068c0b4818f01060d941c483a7047608e415686b3067a1a8421a8d5b06c20ff40068145045a1ecc2f3839d080a24e411789670646071c4b581c912ee19344bf80e5043d101611d8239008224ec4a2811f08060834a288ea105923efa201c2391d4a3f0c1648fd687fb25a44a389891426047c432439d87ba0f6c2f387b3045a0e7449c895d0abe03221eec23b0472514471782c91ba10f6e11c8e331c9e0b246ea439d86ee4eea1b0c00d028a001c032823b13c227cc4f2855712c60f1c7008e05041b0ddc1064083800e0194116823913ae27144e48961127e260c3d9839d0082157c06489bf01060bb2064c23b07b60c8c04080ef1ba203246ea40838dd21c0438189d9139618b41ef882701061082131c23912ae266c041808114c62ccc4f9418f800e041403286a104ee1b7c0bc4169800e04140328057007e07ec2d7823b04721a8436c816907461ba41ee8cc3017e310c0218e4b1cae38ec13d82c90806098c38e818f11ea25ec926888084c708ec72580571452279412d836107fa27fa0c7c5e90e3a098c47d894718460ddc0c744038476392c02b8a3113e2096c1b08a0b07fb107c58f42638bd21c7447d847d184622240c782ff04c50f7611d800700ca08e435086d9055a27144e48961127e2d9c4ea80411802392c73188fb06ee308c6a743a38476001c03282390d421b6415682ed074627244b089bf127e2d9c4c180410102376a1d1c23905da1a8436c800700ca330c6218043017e395c73f82d113c238ec168801b2451010e11d8239008505a611d800700ca08e435086d9055a1a8c9f1845f03e60bb40b4831f0746330c1d5898b1b9e374c16589e4874727246578ce486371a843ab42878af21e2a112c747007d083e11c82ed04763a6477783291b6a3b8a0ddc7470f0905de39b8146820b04142e7803e82d308e4176896312c225bc1ec8938820b00fc334823902ee10bc21b843d044204146c3836c820b00fc3348177085e088408287470f761cc4944406182d201844c34105801600fc334863702ee08cc2178225000e034c0638221087a04142218d870fb9041601f86690c6e17bc100857102da002c2b58177046610bc1128219014e1a8c385800701a6031c11081a3087a10dc18b84e700ae003490b822d0636083c1d181bb03f2041408d8149050e16b41ec89df13c6071c4f043d9810a2acc1d543a38016003430d81d08637015c35087570eee1cea122c98f08e62992082c1051399087e4be847312b9066e09f819a82ef00fc33486370466001c00586a30272034c10f8ab91732186c3c541398476106c1864057807e19a431b80070476002c0bb92e3082e237402b82330bde08042b9830d01a5015e01f8af102ee08ec3a981a7082e0e1c1d1839f24ca001c33483a10c6e110c21a874d03462374971800d001608e435086df00ae08041e584790c364a24a4c85a105d60f3405482450ace15a409c831f0635091635086df07b215d4066824487b3002c05486a10dbe0c7c18d89cd24a2041218dc23b04720c6c6618a991886376c6e888411b9d0f36005856f014614821e5c0070d4214dc24140578bda1cfa01fc03f0c6e015c100800d176d0f1600683c907ca0f840a2439b823618dc1f98143038207dc511831701e601ec6928956831b0e740c68850873308e46718c4286cb08ec11c86a124b60ab419e86d8868300ec02280411386251419d925a85f31c040f9422f92ba258c0408938845b08bc116893884370fcc0d04219800e002c19b832d01a507665498473133505fe19f947880c305a4678896680af015c030823b0d461a84331866f03b21e0c20883e70792086c23b40578d421dac30a80568277330c49f8ce712c103165118967144a286c477898680af1dac02b868d073e5262049c98308e6276202bc43d007e1ca402b8435085a01840068093074203140d3926303b2529a062c76b074e1cfc0068007074205fc21a803f00c218dc11d82390d4219bc55c820106ca17d40fc86d90f5a0ab2049c76b0d424a143b58d6300ae08e421a843d05d6001c350873b0e7e0864243809300d2091405f8d050ed60e2417c8341018a1d8c53f8a5114da25e448980450aa204eca5143418bba179c52642f98d42001c2438a8114a625ec5a880451ce5031617c8a4b1432)) (q (ReplayFast.packedGroup 6 0x1f42f880570ead01f602c8057007e19a431b800d04761a8c11c86a1040215cc2b7857501f603d407c845f00fa0c6c3b5925b05661b7404081c1082208743c283b10e661cc40a2806122fa3fbc7ea8faf15324612040c03f0d461e743c2878307c21dea03ec059007e19a431b82010ae60f2c07c80f501f6173c11d823900b200fc3348637040215cc2ba86a1083e1d1c36c82ad00ae203c944861b00fa02040cd81430765020611c84352926068c2b9856f007e03942fc804317ca1cea021c5750ade1a8c385823b047215cc35086d9055a117c0218081018e260c4e58089137d031e35086d9017e05040b24081847608e42b985750d421b64156821317b201140764043847608e435086d9055a02041098bd9008a010a040c23b04721a8436c82ad07562d9c789407d801a002c0e082370436074202cc057007e19a431b800700161a84082805902d617cc100808102d202b43ab841f101e4a2403e80c701a6158c09c8d87297504e67d281a3007e17cc003800b0d461a840339217033610f421a80a501ca356c3868493063e17e4576824507ea0dec49f40c7800e04e4063843d00ce485a03ec0070016159c03e4169810200fc02c816b00ae1a8455c8756810300fc334805902d60414003823b04721dac1d88067010208842178392810300fc02c816b0e8e020439986c7001a069c19040818f7600fc33486a3101e4f2c3c24059807e1a8c02c8081028605dc0b48733120a06ea0a1c3eb0c6e050c0fa8737034105de02b86a10eae00342c187750e71055e350945528c5033611c8e571c7639b473f802310724cac6ed81eb1c55020602c803f0102069c06687470e7d033601f8059010219a4066863d034e107c0dc83f3020a015c31b87990e62055c6c381f882af068c1f9800700ca08b411d800b047207ac0bb80a70ada2e8c0b682ad0766070418b817902ad05de0038065045a08ec11c86a10e020bac196816d0db20c5c19a815719862a6405f83991c9634245094157938a270c0e389c681030164066803f001a1a8c32180810292055c20f828682af00fc33480cd001a01643218149020a088c110814f0102001c03280570476002c11c87990e62055c15680c71a2e034a0abc00d0c86052408d800700ca1a841d986df02ae330c621817712d225ac1a1896682ef190c08d88e914a617a41cd415792c206344eb40cd80b200fc35181a10e7606ec040c63708220f145e04059810201643a0803f0d461cec041c57901050166040800b00b2028c15f80a509da01ec003810500ca015c01f866904721a8438083f10e0a0bac18b83350dba055c2f6863d0e6211c42898563090608640668b6706fd055e35086dd001a05140038065047608e40308a9912c227144ea89c9127e22f41c7855d0f6d020600580590146029400680810e661c145ab81771549020603d803f0cd218dc11c8157034605a43dd87390bda0804296808117d22ae4552814f0236087c0ec818d8bd606320abc03f0cd218dc35189050f0a1e2498680810402180c08fc5f10e71020611c85150ac608645f4407d8666034a02cc05901022414082800700ca047c03e82bf00ae00fc334800d00161a8c35080c902ae1ccc39b83a30dbe11840a38aa524621cb418f856705b20d742738ab314b6263a0abc03f00b2020448286a30f0a1e243a3919e810301f40068239028a0204030806b05b211647f082d31f81020601f8669010201f415f810500ae1a8c06483a30e621d1c3c2877b0f05020602c803f0d4602042bc81570e761e74931878b0b9e203a0abc03f0d4615e439880838e8e1e0a040c00d028a01f415f803f0cd218dc030806b0e7e0b642f891af063d01f602c803f0cd208e403e82ed010610bc19c8223043202042f6806a810318dc100856303e501f60408059000e04140328057007e19a431b800d13c227944a08985078e0e3c2f4855f0192055c08f89bf064e01f408d8d81041217b418f82010ada1cd41d1407d937e0d344f286a100fa04844f587350dbe27cc35d850a80fb08e46fe8dcb1c0a37fc7018e0f00fa4caa0abc985001a08ec11c81450aae277c6e58e011c0a37fc7018cb507ae01f41ba8343040a1f22064c03f0c6e1a8c3cc806b247a1c242f691ae8107016435182390d420bb40418d5b16761e7c3c2803f0e8e5262040c059000e0414032822d00ae00fc334823b04721a844b4896d12722574040896305da1ba4041896707160f5c0648d5b167610d43cf896b055225f41fc89610f62209c193928281930c5c19a832d0672258447888fd12f1020e11c82ed007e19a431b800700160fa493182e9085e0cb45528339044601ac9b881f301a616a4824408192da24e42af895d000e019411680810106047c4b08cc3071a032208fc637001a08ec11c83a706ca0aa455287351b01020e49c895d01020c8c15f896d0abe001c032822d001a05144b3820d19862584041925b085a10d43b5822324c625ec056896b0f6603ac3ed87fc810710dc19792631a0625ac1a18ee480b3001c082806500ae003411d82390346020c3b58169028a047c4b4893912ba259c1c583d7031e0afc1918081041a330c4b0815705520ab419789790d6625943da840103c2016403087310425063e08f80830472258c11282ed0f321eea08fc00d020a020c0b48145007e001c0328057023e) (q (ReplayFast.packedGroup 6 0x120c05f89ff1416270460286b902ca06d408040bf8186024e4e680b51341020e06980410136027c19b807b008600fc31b800d000e08ec00582390d42069406c8665040217b42f885f3028e020c36f80931532018439c82f91589024e006814708be260c4e789611392272c090844d1fed020e00685f30bda051c2f885d708be08ec11c82ad16c22fb402c86b300c21c04394862b0dd203147fb808314a6224452a40838c562c441eb81e9039e208c226924d1a76298a040c09f08be0cdc15f8007047608e4350810b0ad2120c02b4059847608e435082ad16c21dac36c40579bf23d7c7b48f8d1f2a09f48dc8bbb18b10106021803f000e015c34985ed0be217cc2f780650082020417a823b04720ab446380588083001c01f80570bde17cc03286830d261a742f885ed0bae034c03d823b04721a840418335055a2d845f686d9085a1c043948333141e1ba44a189ff140a25944fc80410321020e0038065057e08e435086df0276020c71d8e6d0046024c58f84151789020e35086df01060cb439580a1817e2d9a049c2390d421b7c09d800700ca38ec4a189ff140a25944e08327024a4652041c9ff141a1aec4e0405780ae020c1f887010472024c17583350299024e3cc808280af020c1f8823900ae0cd40724057810603ec049808307e2034c021803f001a001c00586a30186019c0318057019e028421f81cb2491033e58f80830e02024c08280d307e2010c061800700ce018c02b800b00f600fc31b86a3014a041c10086470cba1e2ca1d81a303d605c4061803b021a047c3fa8bf7019e280c4d880af2901033e003800b019e08ec11c81831ed2085c7cf410d800e002c067823b128604344a7411f86be15542b08a6c820f002c06980a5163e020c38083f1000e019c0318057007e1a84083813f02e21cc43ab410d928e096c0c18f68820f001c03384ab0a9a1a8c00584e7014a1224031803b0086033c03d8637001a08ec944858307923334a3a8197032607041c3831704220a9c11487b5020e0d7c3fa87db2486076c51a8a270ffa291a083c945199610249884057807e18dc006800b0cce1dd402b82010ad602940fa813f0b050416003803f0c6e08cc03380c2820308ec11c807d1cae38ec7258e6d00464a9a07dc79904c9024e04183f10e02034c03d8239127e024c19680e58f320baa049c9d50ac20cac02189a1138202bc07587f524862fdc04987770eea271c4e9864f03565202049c1db13b5020e069807b008618dc003823b001608e40818201012615b460d85670ae2029406883ef05d61ba438f830f01060394216840702024c74061867713b2272c4eb89c9139a03ec3d885e719dd03ee4d0893f138227644e589c7063a02bc1e9855a81cb024c069800b0c6e040c100856d014a0fbc041823918360bac16f87ab01a6002c60d8239014a0fbc17582df0d461a843c2840d0ead020e31b8103040208e4069800b0ada306c17586a3010600fa049c63702060804069807b008600fc003823b00161a8c35080fb04ca041405080e50ac6034440c81070ed61d1c3c283972876019c36e81a30186024a083c23b04722e8c02c8335080e0aaa082c0d3020603ec132803f001608e405283ef05d610f408087470ce21cea080c6a30f0607143c240fb8d4614b438340d381a608e4176870501ca00fc00380fb020a04345c58100820b03ec069823905da1c140728103008600fc31b800700161a8c0838563020a135c3c1878908262c7c06780ec81f748cc07d41078476002c021800701a20c3c069823905da1c14072870300b201ac39a80fa81cb00fc2f780e481db158c07641058d3a147a081c03f0d461974627410184720bb406987050c6e1a8c19b856f1676234410040fb81a608e41768705007e1a8ca4c8083810601aa072c03f0c6e1a8c2b5843f189e0802069c23905da034c380833916761a8c072878881db231410040e5807e15e403540d3847207cc17640c7830626c44a780af1405030e11d823902dd01f62ff8df480b31a8436e800700ce08ec11c8059017e48d486940598d421b74003800b019e268449f89c116ce29d202bc043001a002c3bb877503a5010e01f807d0086186c2e792bc808701f402c803f0cd218dc00680430ad208042f685f10be6015c0a380c702162a9439f4057800e18dc01f866900b201f4021856900ae080406986a3034e027406185df0b8222fa063c0070c6e00fc334805900fa010c2b4805701fa08042f984430be217b4069800d00160744a1882368113031c1004057840217cc07d404381a6068c03e8059007e19a431b800d000e002c35186a100ae06843dd87891c2a05ac04482010ae615bc2ba84830e0e1d1c5a086d9015217e4021844307860e9c39d408980ae031c01f4057807e015c03e85cf1571015e351800b09d6034c02c8057007e19a431b878b01ca08040448101046e1dac18d408980b201f420880ed0aea15bc35086a3007e21340d3805701121c2c107810318d608da081c5750ade1a8c044870b0ae6117c350800d02060cec18d86dd0e661cc40a48061200a2e7c594900081f70424083833b088503b611d830a81cb01f401f86a30f1619a42e18b9881a701f401f86690d46088c98684110f1502060ab873e80fb00fc03e80810cd2107c2de40c78bda047a044c23907e2524a040c6a1007e) (ReplayFast.packedGroup 6 0x16c32e86670112175404d80d9081e163a04dc23b04720c3c09c89dc80b7015c04e8041008600fc31b80070476002c35082010192016c2b5856f00ce1b7406880c3061e270202dc00700161a8402d80d123f20f2c07c80f50dba026c06189be81371a8c00584e70d421b7422f809b0186272a04dc6a10dba026c1b486ef1566294427d816481372a9c78b405b8d46002c2738637000e08ec350830f13ba280c5008a0b0dde04fc67a84830956026c02d408380ae027402080430c6e001c11d800b0d46020c10080c90aea054c2b8856d01a2117c273830f00b5020e02b8041008600fc31b800700161a8c11c86850c8e197433381030112040434b85d525161ca44ee89a501b2280c508842f062e0cfc20583c91286068c2aa8215105e1f6c075807b10c602bc04140c5881e2d92057d2d901f60b2c74b4093847608e44df89e500fa17fc071405b8016029c4e089dd14020f644a140578016010c17a80070126036402d8041007e18dc35180c500ae080432e86670d2e17540578f9b1f423ddc16589e90832279a057c5d50c6e003490e851c80af002c02182f5000e024c06c805b018a0274020803f0b5e1a8434280c900ae15b42b5856f0dba019c0618125137d015e06280070476002c35182390d42139c07780a701fe15cc241845f1f423ddc16580568127016c17a8041008600fc31b800d0016199410080c9034a15a42b180a708f203ba041c2391eaa3dc47ba8b291d15016e020803f0c6e002c351805b0106199432e86670d2e17542e881208107016c17f80d30082010c31b823b0402032488382cb134602bc05a856913d1016e06980ad05ea027402080430c6e002c02d82010192020c2b48563014e02bc067820e8107514406982f50d42031c04985730aea09fc36e912e80b7514406982f50082010c01f86650cba199c04485d50126096c13e805b1cb6020c4d180b513d1020e06380ad019e083c11f808301fa16aa04ec041008600fc2d78637000e002c35186a104ee027417a80e50d0a191c332865d0cce022406c86970baa0ed4a0f811f018e0cec085805f090604848959131224a14c453689e90dde322a090c0d304760bfc883910121f60b2c29889e8823f0bec11d80c51f423ddc7b48d0d05960bf417b82bb13ee214c1a7824681cb0034005847901c9034e11d823901a50396021809d05ea18dc10081a500820324005823901ca15a42b180a701de02bc19480cf21aa0b4485940ef85ea03ba07dc2c905a63dd2072c043013a0bd431b8201034a0104064803f0016039404d856b018e029c077c0c51f423e6c594820e81cb0394021809d05ea18dc10081a50082032400386a1090603ec08f813f0dde03bc17a80c7016a15bc4d7411f8086010404e86370402032407280fb05ea08ec08f80c70ade2964377913105fe441a08fc0430082027431b82010192039407d82f5034a047c2b78a590dde3e8208fc043013a0bd431b8201034a001c01f8041019203946cf871105f608ec11c8577079a148409082ad080e047c03282ab1b0e064c09e81f1085e0f2446e8cb882431c440ef411f800e08ec11c82ad00ca173ca5d40fb8d42001c24182f5034a268c4f289e9016a3e6c7d08f9501f615bc4a0811f1b3e3e3208fc491091e15ea07dc45f13ce13cc7c640e58086027417a86370402069402080c90016039407d811f0daa159c2ba845f018e029c062812509fa279a08fc2f5034a002c4db89f114c204842b480a7023e2552090ca6d016a03ba07dc2f5034a14942b6856f13e2031c077c12501890396006800b08f10276006800b08f2010c07289a50082277401f81210d0a191c332865d0cce280c2ea8a110816507c50583250aa61e9c49987db04161c6c359809d1ae21bbc500409d847608e4156803b0202040c342886300f603bc4a1833b013a0aac21680fa8243010407289dd008618dc00386a1040203240d281210ae615bc2ba85691402282c50184830dde04fe09f916d028314c48b9413f847204947ae4121834a277411c81210a4a031c09ccf5f024b3e841658f768243250c4ee800b014e280408fc085065103960218637000e08ec00586a304720c3c19780e5061a10b42078155055602243cc820123f203e468b80d0821b0efc8fa4107803e00849da41058bda35e207dc043007e0034005865d01f5040608183e7011103ee99e808881cb08ec11c832f055210b418640d3a1660bfc85440cf85a60b2489840af934602bc4a040c584723d7a04dc5ef0ae60802044c03f0d461974a2d408393f2286405a89a680c300340a587dd00c23fbc11d8fd51fc63ebc797805986ee2b0a020c03f0c6e1a8c0698041013e026c02c85ef0ae6022202dc9a9145a02d44fd405981a6010404d8337000e08e402c80ff0106016c06283c300d210d41d3949905d5031606980410136016407f808300b6010c01f8637001a002c35186a10be6080432e866702061e2c0e583f1243e1d5a02dc03f0c6e00343b585f1078608042e9810300b61f72041c0d30082016407f809f013600fc31b86a30d42020c36c85f10113080432e866702061e2c3cc8b408107034c020805901fe00fc31b87010206022202cc0590d462c7c132879902a9020611d830e80b3034c020809f08be0cdc15f8043007e16bc003823b04721a8404184c50216020402c86dd0ad2)))) (q (q (ReplayFast.packedGroup 6 0x7ec05c42878ad612fa137c7e11fe1099e119932481ab07ec06a425d8ade0972132c2450401098e122822f08c1092e2d091a3048a2c0423042478b36160a122c59b0a2d08ee16591fa8473128c23042378ba22022117c4b5040108b6209943a8457320c8d185431b3d08a62828bfe844b001c8eb422380ea474a110c5a100d5087e10082b90b92161210ecdad0b9e161c6e28584833322e40cc421b8b9636bc21440d38d5e10a42e580d30b01086600e80171b99085e01180171c2508366148b03041a0a14878421585a24902090c60f0241084e7df801b1d41084600e9392841f083c00d80111c69083e76680151bad083613e8b02841344247bc82ff21c5081613e8bee83f30d5c9d741f385160a340e041e985160a3429d81e386ce07020f0c2c923ba1f5462041dfa6024cdca0d41db8f3a1cea0ecc335075d073e165885681a700e406940fb81f62eec64b41c9850a125c96a8c96836f16bc97641458b5e35f205dc19300520144034833b01760aac21683a7036e05120e2c34504c106ee03b811908f106e6a37921d036b16bc30091b08367186c21441a781863a7a0d2c229045606ba055c0db0155068630081b083371f1c3e988b30333226c93f4197881e0c441e44191813e46ca0c0c69f05321db436d86a325f2466c0c092dc831f0bfc8dd40b5a81a1f4c453846d016a2b620c6c4f703ae00649d941838012476c99287b9171217d40bcc53d040105de23085430afd05ce35390d282e3165c0b7c5bb0afd05b60a9819882d70ddc0af4169888a09c20b2d3f51a224aea0abc015003637520aac4a527ad054e1d6933a82a309fc00f940282970efc0d94147859245da0a1c0151c3104fe62893f4827b31cc07d413b86ae20ea09ccd1f100651c2092cf8d223a0bfc87a41218c12080208fc4f32316114c2c384890de5046e2c3806a822b00549b4410b882e05ca083c32d06623112082c385171d034e319932301a5040e3b386a7029a1b7c2b884c08203040480584828203245467a40fd960a1d7207dc285002a092a07cc071062503be11e923481cb005c5e540e3988e32a2069c0390ea1033608794c081931aac9b140c78236041a062c0212199030e0898598817f008c68940b1822a21e2057c029052d00f6016803c814f008424d40a18c6a412204ec6ab25d5026e35693ec812700b42574089802e31a2042c7670e720fb498040838d4e09cc133826e80c31464172806101ad02061df834a80fb15cc02f941280cf0bfc298825f24221342030c25308c6117c39b86d50e1d016e01081871c79015e00280438d52129a020c45f0d4e47c40ef87670d0a508201fc3571ebd00361698c5280170e7c3ab4007807e015c2df800d0016015c3498683000e11e42a04007807e015c2f880410d0603242f786930d3a17cc0218637000e1a84241806100ce016c36f8443017e1a8436f89dd141a25944ff81511381016e01f80430082015c34180c90be217b439f87390f1a1e7402d85ef0d2608ec11c86a1074e0cec155941f0db1019e03080ad0101018601f80430082015c34180c90be217b439f87390f1a1e7402d85ef0d421a4c2f99423069a1a742d78637000e018422183a7078501863508007090608ec0058239055a018406c82f5261605b405080671cfe440c8f790d080cf08ec11c82ad0d42001c2418067137e27944f58165180a1134577406784721a8400384830476019c8638e3b214a42c486082cf058a12444d68a4b12da212c32c8b5e80cf0b2ca2891ef1cad018611d8239055a131404980a11ee63e741658f5a80b717bc350800709061a0c349869d0be617c411d800b047203440328157055a04ec02d80c7012637dc6f582cb1bcd016e11d82390bde17c40ab82ad069a1a0c349869d001a4c2c8bc80a106da398c066810480af0104021803f0b5e001c00586a304721a8404e807d00ce015c02d84e7247a01842ba81530ae2029c241845f010a349c0418089154e3b441d585311399022652c89af01622532041c2391a4e1a8c00584e701060b4c16890c9215d02164d189e901622502041c6a30016139c11c8d2715663b442988a5880c3010402d923d00ae019c03e80ad008618dc100808900c2031c19f872880c308ec062405b80ae019c03e80ad013a010c01f86370476002c35186a10ada17ec10086970cce040c04485d50dfe1c9402d84c5018a031a02dd1a109761cc436f405780ce01f40568057013a0104021803f0c6e08ec00586a300b6080432e86670206022434b85d5076a0c3c4e089dd134a280c50580c7142234142a981db1266082c5be87190e3627fc37786b30d6e28040618a0d291e01743b5874d0e621ccc680806080b7019c342805a80cf01f40568057013a010401f8637000e08ec00582330cca080406485690ace158c0538067061e27044ee8a011416250c3778085075501f602b809d008200fc31b80830466199410080c90d42159c36e80070ad2019c11d809b061e270450589ff0d7201f204dc56308be1a842b386dd000e15a403386370a6a137404d89bf0b22279204dc6a10dba001c033800b014e08e469380af013627544e4893f1396339424b8085255d026e22f83ab154e026a057c45f0d421b7400380670016029c0f1809b07b21bbc4aa409b88be1a8c35085910ec9020e02b8041008600fc003800b0106) (ReplayFast.packedGroup 6 0x9fc3e88151107a3c849b083e71ee911367c48f6d1d1e11269d0801b232d0fa620e843f07d2110e373844287d311241f48ef1077e185c56184010b0a0ddc2e78eb8889344241fa838f22310fa617f801b07d20b243e8913710b6331a222c6171169110e30b822a818313fc31d85070181110662c92b1067109a6011827d237e124413444198832465221fc0230896083421984018c2e1b9c0048401268d10ee2d78587297110ce97686cb0b5e161c5638d830a5213b496d44278b0e2d4a210c58700d6452a20fccd1225d1076373834488330d3460a440f8236360a04fc09f18c9103635683a284470b2c37e41838a12088c0c1440b84fe08ea02cc3bf00b1102689f8f7b2216101e13f818e8807008c9c343ed804e003a106c3a307da185c06f86e7182e1aa43f0822b08061324202800300124bb4365832908ea17142c3820108f6138c276856f05f645f412c87d30f86226c4218b13024a083412f44058c2e100c37384eb26e611ec29c84de880716e496343ed8c2e1b9c3f0822b07da3f1408b86a722863ffc827884122d508ae115828c87db185c37383ed0012100659183fd89d64dcc1fcc17107f21a043cd84df0e9e1e0a1fcc78f0a4d0fb68ff86a707da45aa1fac02300363b9a1f9c61708510fb67ca8f0b224a0fa600d82c90df90f9e2d6806a87c33ed4420900887b316bca3743cf8b4a01aa1e6c3cd032a418c1e783d907ae4224847802502a23ef21eec117000d0f6e35786ad20d5087e08b821e87b3423483d9085004a3eec1ab801f232a07e41658ec5213214648d143cf879e0f5e3579070879f426c011827f038a42221e6c6a703290f2e014800e809b12448df804d11390f2627691a2878f460c9e341dd8c020a320cad08903ba418c0ca907e86c316b4213846303e312242769208832b06541658025262e3ef20cac31b2139043e28980cda38a171c1254097884e16b4087800f06c2118c2b584c70d1606540668d8103e2025a183c031072d0a56018830705290ec65c684690b0e22842c188b319b10cb625e832c87272b1c6a891f683bb423c0ee90630726425c011831b07620f1c00283c921324a4c83d43c7a12e0ec418d8023078e0f2684b909d09e60c9c4958897113646048ee8f5120fe00c49f043b1a12a172ca0483b115610f1e0cd90988727418c84b831b07250ece6a884d4869f173c1a7438d85b6034a1bdc60b0b3d071e1a18d451a86071a0eec1dd20ae0dec832831b20de0b2c0128fb3262e419a1bdc1dd20ae0ecc834909706f64194279838d20ce41ac1e2c92b068e226a1d9c1dd20da415c1d9800b20d10ece84b831b20de077c832438b872a1d543d48773066f112439c426388c2169c6d241dd87660e2c0ee80250b420e541e18337234611842b582b9238a171c13188630e821ce49b3836d86da1d1c1f08786878705c43b4940a876702841c541dd8716002e01287670b420214a0d930106da07740054347859647743ea834723bd0ec6294848900461f4c8fb889b0c025052003c0071c490ebe0038d5683bb001c0ee43ad800e2dd21d5c00725510e9e0038dc6874b001c95943a3800e0f3a1d0c007231d0e7e0038b2e82cf001c0b3439d800e178a1cdc00724f5058e00381628733001c49040cb800e032a1cbc0072319003e003800e872b001c3524393a0fe077c84e438f84fe07121c5c38b212e418c1c78392838b1f448cc884903890e4e00386a50dc6423c84e84f3213609fc83f82cb08de123c84a438fa12e418c00386a50dc6423c84e838d8046086e27982db043508161b782048717001c84b922520c6427483f908f03bf0b2c01184f31b22077a1c4c2cb18f10d062e7834081c3001c07085a50fc21de4a0d42ab800e03843b382cd0b963ee43ad87ab0ee60e941c340bb855646244428669017508e62d082390585021e279808687030afc8ef437f89ea4cba11bc033046e12121bdc31b20dd0dd601b85cd01be045c830436989ea1a521b2c0070d5e2cbc0c98885021e01b41c0947b0ba635621b0c00703262cbc08785ad08c6309c0a483eb012d040635684a9005a040424240bd854a2b4c3de8af70f4202f45a142ab80a2332419d83a105550d7e35784ac86bb1c4c0354341822e0d021a7c0070d5e045c1c285850eba1df43524345800e03821a0c33f0b0908d61468d9f23463ee43308234866b2c9419a433f800e03843be8fb8867312445b741c98d5e12b414881030d12138207dc1c918b603ea19bc5a123463b042304335810a0db498043338b0e4ad2102d183108611ac9ad826082ab31645dd82048143172c344828d234605540508486846f08dc241433180721382197c007123d0cb6138928b02990cae0038d968653182ca424327891e36aa192c007294108be25c822e864700845e6432189f64cba18fc75d0efa161218dc00724490c5e2448d9e8627004c940430b8592006c8ec42fb932e019204bc641012e07da17cc023091e07b2176cf9f22e214c48b5403f807e3cba175c2c9003649da11bc537046d0ba61bb91e304c10b7e2d28d8085b30b2c1648ef8859f14648bd417b968e05ea0d4c4f705a22af400d883d0f921fbc45b80910352134a162c07119990ace2b2822682f314d40bc42ad80124bb2154c6ad0b0a1d540028b04854f18ec68a42998b2a048214bc3e905dd0a362d0857e8173)) (q (ReplayFast.packedGroup 6 0xe7c05d83e100f20164298801f004610c47ef8fd91f4e09fc1ec82e8886300a40078c831fb1016600f80230862126c02c80dd1fb510c621882ff077e0af442a884325863fd401e8ffa88633f6401e8fda80f30f8400f8023073e02ec03c83411fc6007c01182ff0832228c300921d1f5101e60d1807708620bfc4518079093703747d54079859a01e47f844319fb63f2c7ec43e1873e02ec1f084090f86210c21880dd22d649c40a88faa88634ffc01487cb1006068c2e78dad0b0a161c7f1861106ae489c0bd43e188121f1c8c086a7063603741f0439f80ee0e7c2188023087f00948ae4431873e01dc07083f8873f01dc1cf8407803e40021cfc3f90f8e4604353831b02cb44ac94e91728177101c03b80bb073e008c218853102ca10fc17f84190c02161445a85af226e09fc3c8443f804a44220b2c1a304b200940289109041240dc0b2832b227110c62189134873f101c0d3853105af06ac88941a780ee452205dc0bb0046007c7eb8fe51fd20bfc20c85310c0216142d78c8b0f2213b413f88bb1fd502ee2049148815f096405780bb0802172411740bb88ca0964057839f2312069c2d780bb06de0b5a205c489088d01e645d8d37164e0f2c10f851300f110262988392880f102401181a300ee09642528407087e102ca449109226e09fc11d83cf2271102e0168023008608945699109041240dc24d9138880f007c0118fd71fca3f2c203840a894b102400f8023226600947f344a389ea2e52204c0dd08111286641800e8927513c961914c81bb00b421485cb012603742c0443f805a10fa23ac4751fad116e2e58d3e887f037c2e68193087e18445a3443f8b9a02ba204c409087e11162d091a0887f01dc21f8433065644cc0cd914081ff066494e911480a30dec1cf80c300f2087c25e80ff00a110fe89e84338b962db21b0c53106c1106629882ff0831056e17f815a883346dc26a82411162210c6174407805a12a40078d5500f1100605d839e83570bfc8fb84af035647d21fcd12b080e45c21f4d14527ca4432102c7570b5e08121f0d16d253a449215bc419000105de356831a82df2aec6cd84a080ef01dc30b86e70bbe14240b790c502de01dc7e2811302ee08ce0108fcc841b3f1c01090bc82ef185c37380770bbe14247e2816f041a05cc86240778dce185c03b807509d647fc1d18dbd26e603041fc407782de05dc1198077056e11e203bc0772896007400c905d088a3ec2119c17702de08cc08c9062846705dc0b7847900ee3d1c23c807702de511417f86170b0a416c5a485cf200d05de0b7817704660ade08980c1094d08ce0bb82330926185c0b786e70b0a08ac1df84a515860ddc2e78eb3003a404a0bbc20d0c2e05dc1198493041a100430b816f0b0a10cc7ab82ff0b9e2d24809423382de08cc9ca844507d108ce30b86e704561004106816f086642aa060c6170dce002459184eb018214142bf823308c108360b784a2838f0ddca08417788b600242c284dd0b0505ce37380091fa605ca0b7c1bb02de11bc0e3416f838e47fc03a86e70c2e13ac29e811326e62c8c0bb820d087e107415b82a702de08a215bc3e1211905de0dd81c700ea08343738617164613ac9b98c170a7a0adc84082a702ed0ade841852909da1b9c66f82b6838f135c0e38fc5041a04640388b230a12044c37384e307c20d1484644e3838e10142718fc5041a185c08c807116461b9c275852909da008c94f841d213510161d180710809138e0e38fc5041a046408981170dce09641a28d4689af071c0388b230a123f1408c86e70c2e0ffc10690872102100c16d90831fa60ada0e3c1bb0c2e083426b84e90dce071c27144e9841a135c30b86e7045641d2271c22b1d8513762d780c115b64b6a26bc1bb041a135c0118f51289a3b2226bc20d20fd132630b84c5822e2d2a260c37712590ade1a29084838f3d4400d87d110b6212416482ff031e334415b8279038e4eba257c2ff0fe112ae011801b1de1129e9cd93b4894b3d5c00e8e88894710348654493841a42ea23dc11b08a905ce0b9934687d33b2c00c8fc0841b0fa4106846f88de11c630b817088df01c4373846f09ce13ac309847088df01c429e817908e213a2106c49307d201c4106846f022611e2237c071083a11e459181170a1211bc011801f08f63c9402c8fa888df11e408b84a308de3e2479d88411e49128e373861709d611949b985490cd61e2c1da87d108de216c8f9911c89270fa4038820d0dce124c25186171646045c275850922123de481b8529270e21da251cfc507d1126e2948164892701c4011846e89070e84703447d803e3f6223dcfd902a2446223bc0231909102e7f5840b1fd911d617f92c31fd511ce17f885b27e90fa622183e888b7227c22d445f877e06c2211c42304fe05449b091108847006c887912d06ae4e921f4c3e9087e3c0a025c6c10846012a1f4c3e900ea083400d845f08e611dc164801b0fa2216c23a44779ca2442423c827d230a4f0a22fc01b00ea1f44424885b08e6117c1648475a48244ea22fc6e708be509c23c4473803601d4237c6e72595117e88c910924e20544815839f1fb1116e30b8b23018236ca0afd2711092202c0af844d8b5e34fa1f4c43f083a0fa4226845b1d2a3a340a884451d09116e22d801b0fa220f49d08f9e88b73dac7458f730036) (q (ReplayFast.packedGroup 6 0x4b148a7403f8dc601ac3cc8bcf0e0d00a603b8029007e045c08981ab00b201a4011801f080e01941ec8f251092468c2d088a5116e01fe2768ca71b65019600a801f000a14c480193fd06ee07f49388849114a1fcc4059221016e4dd424480db030a01947084069800a01fc3e8884910de01a41ec838f06ae3d041bb80811ee501a63e8884927fe08e40f684890f86201c12c905306ee07f48c2815904ee061403480ee80ff0fe403f41ab805200fc0d581c70046007c00a81131ffe3fdc0808e10838f045c0e38f9f04fe461410f8b86838f044c08b93ff0fa221240e3823982a249c47d341c7a7fe44ba0d5c029022600fc02cc05902cb007c7f740599f061f44424849280a3246c424403f805200fc021c023003e00540898ff7088a384201fc04300a200a4089811700ee1f44437805902ca3d1401f837701023dda0bdc289230905963e18807000a07b429881ab091240d41bb81fd230a056413b827d030a01a472d405988ca4c4416b8f8280870144014811300b2008c00f80051fee010c7ff405984b201647ca80798d520aaa02cc113022e1f0c403805927fe40d40fe81c706ee16bc0ac8fe3030e396c5b6912480b31f4c002914300ae0894354913b181a453a028c029022601dc203807700523e6c3e8885b0d4e113c0b2402980b201e40148051018605ec00a827d0fa220f411c946f0b4216bc07d8f7f27023caa11ccf251f124fbc7bc40c3892200543e98911113616bc92b833880a30144014801500b2030a028c05900ee01440708f2880a300a413e805900ee3df441f836f06ee3cfc35385cf063e0d12014c05900a200a4011817b804a3e32014c0510052016403b80e104721f44424824b004a05ea125c3cf0336112c3e888491f0210fc9388f9c847303841e5405180b20144011801f102e3c92028c059005201e403b805100fe1f4442480dd102e05ea10fcf451f0621047cf417b889a3cea06ec7d110920f6421887d311361f4441e806b0b0e11546c1848f09da3dfc91e83570701014602c8051018708e40cd86a700163e32028c059005201dc7948f3f1efa0d5c1bb87d110de02047b8402980b2068c03b80dd06f6030c10f86850052008c00d805102f637bc1258dc882f70dec061821f04b2100425a8f8c80a300940288dee8053037403c8059034601dc250837b0186087c34282591bf200a40c98401081605ea250c1a300a237e206ec0590942008c00f8de101ba3c92250c0590682128422e8dac894b165410f44a180f201643e9889b1b5a161c22a848f1f3d10c60cd844b1f3a107c13f8430893749745c0445d8b423e321e3c19b04730cac7d0407980b201dc03c83c708b608e2226cf7924e23e2221fcf3b03363d0a11cc3c7002a09f401d81a3047200dc3e8883d10920f649c0801504fa1f0c3f38f391efe172c9f9946f1ef10f6678c8f2324e23caa03fcf291e7e3e5c4208f7c806f00dc06f85cd0c2216040bd807f26fa10b46994239878e005413e8239044a0b341ec87d1107a107c21893811ef110c63e8883d03364e047c0441f9e4a066c79643d99e523cfc9bd8f7c878f3dec161c01507c101e602c80790046006c00f83c71be237bc6e482c31bc10f1e00f802300b20f1c1ec94891f190f66016800f19063c921e3c01f00463c9c0128f8480f3016403b80791be20f1c0578c2107b2378c8c28dec87b3173469f43c79bc237b40578df5108208c46f140af9be608e41128def033637da03cc059015e0f1c22d807887973cfc7cb93eb1ef901e61bd81a31ef63e4413f918500f23cf21e3c05900ee10cc0128f8f1f0a066c1e78f92815f01640578445078e00b425043c79ef63c9c7c888411e7a037664183ca815f01641e380af00b203741ec44099d2a210474343d99ef60c0679381511f2102be0578059060203747bd8f2706ae4cac1cf43c781ba3e121cfc32b1f250c067b7802d044a1aa460e8f74815f016403b80dd1f1d016603b8059015e008c00a8301073e0f1c0dac7e1036a34fa1e3c0251cd50e7e18080af002a007c011805900ee32140dc8e0a860302bc02c8301004600540128e6e860301640578023003e005464282391c110b0e2d183010a260b0a134d167059a4142057c39f00b201dc3e988a7015e09a422688f884d31f0c42183c70fce1f4c4538269087d0f1e2048e7c815f0f1c02c80af07c21f0c42193ff1cee395c93882311c2d03fe3e391810fa603fc891439f873e02bc02c83c708120f641f0c27d03890f663e1884307b249c40a88e09046237ea1ecd3ff1cad0f1e1e3827d031e444a1e3c0591ccd0e7e057807707f102be02c8077015e102473e827d031e02eea218344815f01dc05d815f015e1a9c18d839f0b5e173c0e3904e873f51bc174d16d0336455a0afc0af22cd02ee8a180af8d520964155405981760e7c02c837b05d2008c070815f0a6202bc1e385a3116a160430086110b5e133c117845c878f14c41e39046815f0dec12c80c3015e087c20081fb091212d4092921282bf02ec02c82e901c2008c1ec802507c207f406e837702be454a1f0c0dd20810f661bd81a300f10f1e0fe8377089a2032174c0bb00b203840d182e927fe1f0c421903506ee49c420f42e986f601e601481930186087c34285cf02f501661cf80bb07c201e402c82e905fe0efc20c82bd0c0221541e3858485d3) (ReplayFast.packedGroup 6 0xcac7074225a28608948a7424189da4c1a0f3c3e11c1105be15f91fd228104be3e987cb232a360c3e8889b10060b1c27884ef107a2dbc09781310bd2079c454816e80d3205c0348015004639bc01480690046006c1d08f0280d3002c0344239844245ca034c23900d201dc1e687d110b6092c195824104b644241f08e5084b749641658c791cb9092e03b802922ba1f44475885b107a1acc1d0832b04820e4c295911d24b20b2c9fa82bb1b1648bc12482fd05ee0eec69e86f48483446c0e29138847301a403b83cd0472030c1208e5b038a399a120c029074208ec0e781c51df508ee01483a1065608ea11fc06b271248f211cc06900ee0f340148239047d013613e804d06ae20fc4798b6902aa0ddc27c86270b124ef211fc0c30fa23954730885b24b20cac73d4239874208e40e29148847300043f58eeb065644a40288eeb22524e8c7ee41ff80da0eba0e2c7d110de216c08681c52482096c11f808082cf1b8c03587990b0e4e643834069805207940ff806922ae450c1f08e530d4e0c6c0b341ff8052087c0ff8077079a445401483a11dfa0b249a5913283ff00a403481ff043e08e211dc1cf03363bb211cc077079a00a41d082370656349c9a54237839e3ba20ffc02903fe087e35484b1065208da0ffc06900520e8477981cf8fa622e427a946724fa360a034c0770052069c0ff806903ca4542034c077079a00a40f28e71223e09f41df81cf00d107fe0d38077079a07fc3e8885b24b201a4112917283ff01dc219911e83d7447c0f2c0330d5241f20efc023222a0e9c1fa41cb96d648f20e3c3a71de106ae73386a706360e248a7416783be39d20abcea50742381206ecea30742380a028c2d309f60ada014c07700520f3408c807700520f3402c805101ba055c344816282af007c01180b51e4903760288059003e006c011807700520f347478d951d09014606e8059002a007c011805100ee00a41e681ab05fe059c0ab41ab80b2007c00d802300ee00a40d583cc82cf071c05a8ff31c0e14c492581670b5e13047d441c7803e006c0118d871d4d06ae77380b51fb1055e02c801f0036008c03b8029079a06cc77e80b51fe1002e353800a82a300947ff405980b2037603b8029079a01962d0928880b301dc01483cd00b20194057c45d25110196057806500ee00a41e6805100b205440ab83c7249602d42e780dc82af055c9258d870b9e3a1420486a703be0c6c74b415783f21f4c3e880011172226c41e87eb02ad02be03b8029079a014402c80af1b0e06cc18040af80ca01dc01483cd00a201640a881ab00de02bc05a81c6815f0d5c55d919505960e7c1d280ae838f3c9c112841e835701dc01483cd1b0e019403b8029079a014402c81b31d2207e479341519f0e06cc7c781ab02a23e5a0d5d24b251216bc2c381ab1d2602d4794835702aa37cc0b381751e7d06ae0fc8d871e5103fe3cc935480cb01640328f6d00ee00a41e680ff1ee60546925843b251103fe03b802902a20f32032c0ff00b23db4028807700520f340a8806524964a2405a85af0b0e3c841ab8b691bd6059c79b817586ee20fc13b81ff256905460d98f6e80cb019474540ff80b201dc7b840598356016205ac1eb00de05d2034c32b22c9016603b8029079a016488b924b0b9616bc99a911480b301dc01483cd00b2014407f80b500d2054492581b30b5e4cd489040698fa221246c3806924e23f7a05ac0b5038d03fe028807700520f340e587d10fa620f445381e5270209dc0d980ff244207fe244934281ff1a9c18d80fe83cb361c7f141cb80ee00a41e6805900a2072c05ac357249616bc05a8e5502aa06cc88f40b580de0e940b3911f205e0ddc05a41cb80b201dc01483cd038f01bc7ee81eb02eb186c925839d173a241c0ba91aa80b301440c2805100b2071c0a8807700520f340e5911900ca3bba0e5ceef00a201640e387d3114e01dc01483cd00ca072c88a924f11f1072e1ab86a9232a0c6c169911a838f014402c8077038e513478841c786ae3bbc3e881c7107a445c6cd9126838f445c3e8883d06ae477c16981bd865644a20d5c051030b0bfc8fa83490f9d02e62e7904080b302e402c415980d6396205cc0770052361c1e6406589ea0b5202cc0591d4601dc75582ff0fa647d495388b9076a0afc032845880b3513402c4069817201a20abc2c909ea519c8ef80911626307c30f835303ca17840de405980ee3f7403b802900b20f3205ccfd905f23f7a034cfdb1f4e1734925405980a606cc7ed4053a49e4cd2028cf8300ee00a41e680590172005400f801b02b20144029815702c6061403481ab005a398c13f823b07ce3992034c1eb00de0bfc29884190c0201a448341aba27e09fc8fd823b057e450428c8bfa830b07fc0c283611cbd06162d6878082af0bfc00d81571dee09fc96191fb10920b6448d81771de5055e0ab82ff003622ec7e584ed1de6019c29882411a0d014e17f8ef51cc201bc0b181eb03fe0fa4422918127ea451c6aa851900a60292028cfe91d4a381403783a51fce06140288474830b35cc48d84731fd9056605c801f004a3f5a05cc015003e006c01182591ef244d472e8ef11fca01bc0f583a5226614c48848209083218040e8806983960ed405c405980b23e0a032d3711b6248f202cc06500b24532032d44f27bd01661958f832226))))) (q (q (q (ReplayFast.packedGroup 6 0x21246bb8d7500d1011e0068047003e044c7f740478016453400681131fde025c006811922ee1f4442492c305ea4ae41b9827f05960b0415f80010fca1f4c472889b0226051c004814f005202b446c88d70e5e217c48680d502b244ec02380eb01e24b3c2158c4481d708847324047a5e6011c24f80ea808f061c02340d5814e1d8436186bf093220ca034c3d506b2097c95c831906f223fa006c029001a008c00d801f002a03540bb400d80d2025c0b1817504fe003424b8ceb107a21244718c5d25724b0c36186c111ae1cbc1b9890d106619e43b0400d82ea09fc0b18157001a00a40bb802502ee059c0ac41779de20e8472e417582ae00340058029226e059c77b416382ae00340148ee502ce44220abc00d00d2002c01480772226453413f848f1df60e847339483229231bc2958ceb1092238c39792c310661b02006c00d028e00341648157001600a489b816b18f2398a006c1572212058c7278ceb107a0034110911082c7055c884816b0051055e03491130592055c9d08bbb02ed055e0058077228a13d40cd84211b0504562418ea681bf3b9c1d08e5081873ab41d08e0c8163058c7804069805201a4014914301620e9c77d40b18186051c05840c38052030c034c0230036007c00a806901ab00940ab40c3a21602c408a80288163002c8a64097a4d240fc014807701aa037c05881a702ea00a40178465001601dc0d180c3035207fc04b8ef0835305d40d3827f005200bc1cb81599d4a3bc400f8001106a092411082d88187123c011802f01860ec477d806d1a4613340ac40c39dea0e840618e60834f11240ba417784fe123c24d842482eb05d401480071dc905d6014807701aa00a401784650016068c0ba8177012e05d4884417780163f5c656883d08460884884417586fe01dc88640b181be002c014910f0162001c77b40b1805201dc05880d587320f32058c2c900ee002c8a28029005e11940d180d51fd602c404b9136816301ec2328259089613d49ac8e630162470c20041678d120e5a06ac2c90036075c00087c707262ed43f5881b0a520bd48c8808b099a036c06a81ae81bf49a40d38175207e00a4019800b00ee173406f924b0b02453430083cd0b0e059c89d8023222652dc77d806d02b105d60d380292072442c0ba80071de505d6005913f04fe01dc00d93a1059220f48ee87c9116e0ed40ba9133243a088430d914103520f320bac19928ce4f648a0416b99060fb20b3c0df0c16173424084a482c70e84736415984fe1f443e591f7107a212440e852904924b0c17a82b510ba0362058c1931d3e332434585ef0bea02c46c041558b0e0562097cef70742398a08ac033072e3b948bb82d302ee4442034c1c72265010e08b904e8017002c02180688017002c034802900ee058c0e280ad2802461413c827b0fa221bc5a483771b0a03dc1ab834b07f60ee46c48869060503de0898fe280af008c00f8ff68017002c2d091a10356444a005c0690016015c201913b0f8e46043e988ed1172044c359911301ee364c7f7914f09e60b2c8e38be727ea1bd4295835b06b20bdc3eb40f78232113c3cc806b02ce15f436285d526e21cec209926a80af01a407b8057228503de89d80690016100c00287d3228608943548c0c809b1d9c08a400b801605540d3806900ee03dc0b18113025e07140978e551fba35ec6bf9117009a06f207bc069034e00a403b80f702c704641e640f78012068c08b811301ee07140afc023003e3fca07bc6a706363f7488b902f2252007c1ab837726ca09dc05c9343029a122425e8da30e523bac21b80f71889055603b815e825f007c00a8e0a822b12242598447071502e69a19437029901a60348d8700d2186c90e80692512161c92585af005201cc03b811502aa02e41d6812f190a3fdc1ab87c30002201c400813103aa2e741cc81fb02d6411a097d2890b0e492c2d781a30046110409783570d1e2b1c0008d83232a1234245852f100204c466b8b58825f492c2d792890b0e11040119219049502e60aa816300ee00a403481152512161c92583ad025e02e47fb835702ea04e40d98e6882eb079482040b9829e0b3405c412f80d24a242c381a3004604bc011802903ca079a097c357025e05be16484f5253105560148069075a055489d924b0b5e4a242c384411ccd05560348155036644ca0aac02900d201dc08a81552512161c0f2801f1cbe48646c1816f18f105560f28fe6822b492c94485ed0b0e16bc1d68175022a077c00f835702aa39ac13e883f07320ddc821415588ca16bc0aa85cf1c3a0ddc10f936483bf3fcc2208e0a822b077c1ab924b1b1a0ddc08a81b31ce1077e0d98ff882eb4a242c3924b0b5e44d473081e5088244f20b1c0690c3648740b1806924964a242f685af005201dc0ba81df03d608dc13e839904760ddc58b883f1fb108ee8158fa706ae055211bc4651c06173c70b8377107e087e13b810283d700a40349289249616bc0b1807702ea00a41d083f5047644720efc5871fae442400f81df0742110472741df8b0e50b477241758b0e445c7ee910d00460e640ba902e82c701a4032802903d6087c0ef8162843f00a403481eb04b64a242c3821f03ca09f488a8fdb06ae22ac27986a70636448a10fc1b31ca5058e0348029004e058c10f82372229096e0f2910a83d700a403b81ea8497) (ReplayFast.packedGroup 6 0x6c40e4891080234ec400891e8839316bc0ee41c78d2612dc3b79422838b229c6d941bd8a0e468a0d9ccad10b62c520d6c6190232487205bc58715fd02ae27687c7103648340fe93db035a13340ea80ab016d04de1728815053a4b42059c7d30fa2000445c885b0fd602ca04dc00901e20b9406b85450146146c1f5813703e900ce010801d1d3900b6356802d00660e542e593790136035426f41af803a00647f241ab83ae2ad205ec01d0179068e00e81ce83270afc5bc415996724ea4424411d803a52da084c33d25a103f614e8252817b13d48da9466806f49bc0c6402d881a00b401b8f9a805b0564016403996a63c42016c02d006e119401c826880b3492c84b40398072016401680bd006e45748a48377023a21249d48e7c807300b402c8331006e4402016c037005a1ab41ba9050805b1ab4016803700720ddc8a44039806e00b408e884901fa1f448ae8037007204248c340fd81fa016208eccd1225503f648480d389b2511c2d287e10ef252ba01cc021003a3aaa016c059006e00e487790fd0d5a172c95190ff05b6430c2c0802d0b0e0224724403980b2172c01c40a189b6425a01cc6b1095a00e435880a080b3056402c40c38dca0e5202cc05918f60fcc02cc03701fa00dc061810701a600dc02c90ce820f31b477f801b217d030e01b8405018603f6356844f22ba0b6c8b940c38186034c202811d079a00dc084823101fa041c214860127b6016485c83bf215d016602c9100820f3d8c02c8f5881fb405c02c90208187101401b80d30212030c00390bf002e38e2061d0a3004643ba049cfd5004243d201ec193034500de01e81ab006e116c0ac917c806f06ac2e586ad007a132c0168093006e430c2429379090e044c15c91c526420acc061810701fa1cd439884390f0d06ae265810908b6056401e8161a30e3fdc0098e6e814350249bc80a1262504d686280171c7d042608e85cb0d5a00b404992b7218612149bc8487089e0ae48e293210566041c07e87310f0e487c1f283e311c100360068e05002a3f0a006c01f001900de01b802d291212a467b859505f609742ca8037057204246e1843d067604d40b041a99f9e006476d41a7846643120d1c47d2155050e0a18c56832f461c72e80131fc9031e8c38e5100263f62061d39f018e030c7534193804600847e0418f831e008c00b8e32831f42d400a8e5c82eb05d474780191e4905d6010801d1d09059e0b38de7004637ba0b3c015002e3d5a074c0e91bce007c6f040e9802a004c78e407981d24072023c2191d72004470c403d808e00f4356837500f2056479d92a304363d0a01ec0790d5a4a8c0b3815900f21ab49518047007a2d2412c812504363e820b3c159008e3de410d8f80808f01e402386ad06ea4a8c82a821b02b2411a023c1590d5a01e49518047007a1f4442480790d5a4a8c12c837716923344092821b2261058e9538c95031d04ee12a929104ad01e601e80071ebe00f400390bb099604741e6800727fe42ca023d14f043644ea01ec079007a00e4358811d0996172c9bc9409072a058c6a5804701aa4c8407e81070afe1cc43c3819704e209dc0698009070650ec227851d02262f0405493132916161c3af813b02ce453a09dc11d099600e42e580470d624c4ca4583cd15621224069811303260e340ba8ff51e02430409d91188327172c3588ab10912034c227917502eb4a94361416b89e64fe2059c90109ee2c5405991a882cf1f4401c86b1043642d409f910882c719ac2a340a18d06151a01ec6ad007a058c05090f482c71ab4951821b220d00f6356803d02c6028484f41638d5a086c18d90a6807b00f40b1815921c5058e356821b21d2113c0b1403d899604741e687d110b61ab4050831b220e086c92c90d6806f173408b803d2496009401b41638b9610a42c086010b0e47dc3e9852911362ff423f413389e6342a05ec133005a02f4007407982c601e209fc2cb107a216c09f41639736132c2e5940915624c841598fb881fb1ab407e41598d5a02820abc38506c9051e19881c8820f172c15440ed886e041a06fc66501d903761fa939481ab165c1e140c380464e6a05fc5051a9102c605f820e812f1b8ca1740698d5e51fa003c23d000d012e0119218808f1ac40504029850612748e6804b279d00360098e328017044c1f64007800e011c0058029001a0054011801b0162007c01280c2801b007c0899002800f011c00a801f0036008c0148007073604646c386890229001e06a8077079a011c00a801f0036008c0068029012e001c1bd80dd074205ac0348eb881bb008c00d801f002a025c00380dd1c3207fc6eb40dd8046006c00f8015012e0094003c11502d6372c0038dfa812f005400f801b0046025c06e802501bd035603b83cd008e003406a802882034f4c6d280eb850e505c25f40d5803e4ff40898117002a007c00d802324e2212445280971c064efc7518101048a16841318fdb045e18446d9409786ee49c44228847230221b492082430101011e04b8047001644ba04bc00d00ee07141e68d8700ee00340e283cd008e002c01494870fa2000443788010c364a2408c8587200601cc1ab813103aa07441da834b06ee414a034c19305bd011e1c7800d801a011c034801f01a901a6023800b221e011c006809700d203560898fd680d309fc3e891772332)) (q (ReplayFast.packedGroup 6 0x8663e8885b24b2086429891f7040e4d2c30084ed057e1f848d1923d0465086611c915c83bf1f4c0ef889b2256396c248833918c2161c035913083bf1f4c45c912b0a6244740d8c3c909a1033e8b98e7d046201aa001c0b7000611943e9889b019e0546a1a8c8d036201445b740cf800220d43738617286a1f84115908d1f6a4fbc7134003816e1f4c44d80cf0006073c3e8885b24b2110c112916280071f4442d9259077e1f4c0ef844b0432000c74186e502a1086642d925910de054c1ab8e11079e3a0a0efce6f004a03e40de8e0f04923772067c0b70fa6226c72d80cf039f0ce402880e4819f447401280f9037a3f8c7778357019e46520b7c003000a11e20a9c1df010209b48cc41519cde317c5608e808207186408c8ad5048e099c27240ff802a0b4c62a40b7805a450c01690cb1ade00b408180b701fe044c08c8f27079a007c1ab932b02a103fe7c780ff079a186c9448d87243a161c7938f8506ae05bc7488bb91be22f8ca208f91107a04146528f9281ff03fc0a8c5931f2503fe92c8853106a3294793802504323e1205bc02d020602dc2c981131ffe4bdc8b640b79ade00b40a88153016e2ee408281cf22ce205c17440b7820635bc0a983cd077e02dc5de809d06de0bd415e885910da02041a680ff043700ac35581dc816f054c6b7802d020604148b383cd102e02dc10d81c922d9073e00f8015039d086e1e6915524b20d3c42d88532082207c41a814b194a180413741c9843606620a9c151005a040c0a98bb9020600b46b781c9102e0f342c9915722da086692c87d5004606620a9c817016e39dc0a9806b0b0e455c634916a839f02d470441c99ade05a6016916682a745b4644916a82a335bc016810302a2054c78285931dfa04541318f0882a7040c01681511ade164c0a94165877e0c2a0a9c11522ce02cc8b64151805a3c2c016810303f2054208ac02300363bf2081c02d22490336011801f1fe102de01180151cd1014627680b6807b00f488980490d5e00f401880510226113c0b2825a80a3014401e83071df5014635780490062006c5da87d102d100f6357804900a2044c22780cd0206045401e87d3113623b488e913109e624ac08f912e822b044c08a801f1fc5040e06686af074601449a38117022600240248309005a00c48178fdd003e0d5c06a811504fa040c95081351b4a03c414381528207445c7ee835702050456357934701aa16848d18461091215ac06ec4472389033635783a300a2113c08c83cd0226012406680570d5e00c413f40cd8d5e04649a381130062037400f8015022a0914708917b0a26168406a80cc822b044c10f40dd877e0bac3579347089e08fc78b80d504d101463578049074600c40e483cd022a014410c8397004a037477781cf223908663578307063608643e387ed1fc644c48c98eee80a3012435783a3022a00c414183971dd6009488b828900360142141c6af074604540248fdd003e0d5c14141039caa124441b9127005a0d1419a80d50b0e224c081427d803e09f2144c31b22510a0e183827d86363bac9d29128822b1abc1d181c9079a01240188115072e00942c983bf05d609f40118f02822b1abc1d181c9079a0efc024803105d6205c08a831b04fd0456011801f002a045213fc7d1047e043441e82f504e209dc9c0900484fb0efc175823f1e2d09ee6fd8ca51c4109e60f38e5484d3468c2d0851308c2102c8e24265989211a2131c3470331079e24881e684bf2c9c132425d81e6311212dc23f229d0906035923d0b0e09020f0c02303c2128a125c6af252509261ab830a8487471c45b9308847f1f4409f423b80460054735423789e603920b4c83d05ea05a2119cff722c64cb488e42318b0e0ce2112c6e5246d054e5d68152832b1abc0ca421f8036007c758421b8faa496210cc01b003e3a8a0f5c4fb01c9054e1498152810b0c2401881eb164a02140e0420f830e2e8468f40a381460fac62241ff81e2357a0f5c6ab0529077614d832d268506c66468452834f00ac1924183a3fe1b9c0c180c082a7018c0a981c080ff168403f91a282e7045c0f5415b8a26213a034c769066d01260248069022604640ad90b32176069c831934b057e05cc11f90d482e70124034815b0226069c3e88173219e1f4c44d88eb09e6047c48790d282b70124862413581e2001414d8b2524d901a685d8049218a42cc1078f5f03fe433c298806921520bfc09a81a7003a3b5405a90631146056c0ee901a826b0bfc9ff8b49079a521c80d4069809242cc1078f5f218a07fc8678531026a01a401586af203606c40d3801d1daa02d483183bf27ee07f417a87cd04ea18041b78d4c841f04d486291ff0742433c0d18ed48363066c0d84135a18a04d46dd8e3e83ff01dc3658fc52152161c76a8b530363164c86a41058d560c6a034c5cf11b601a4082841b036107d62c281e50b0507ae03a802f001d079e925928903cb16bc19941df85ea04320d8c3110525034629484ed2445012622190cf2166205c08c83cd009238fc08b90bb077e044c7e68119000a00242d091a308c213b424481bf241206c47af852901a23b52024c1172036044c7e690bb000a00240098187021a1f0c17a87e70b42468c23084ed09124ee4103804925c23d7a0eec60116950726018839a81a303c46338c9f01a219a414641b18032) (q (ReplayFast.packedGroup 6 0x33c8ab8ff727aa4582026cfa106563e7a020c6a7009a01020acc5a1102e468c23080c10ad6148c431868b0e721d9c263415582aa0dc4140826082ab13dc48080910a56480437b87b125060aba067d0470b9e131492586011fee117c8474045819e01140168e76808b033c0228107805a450a022c02d019e01548c380450dce0d14264904f06ee05648b540459e16459c27a81a325560da469181171172161c827946706ee461430080450afe16bc0ae40cf820e377c083805502aa399c8c38e7d09ea0724067932f0912388c0bd8e8082ab185c0aa8e6700aa461c0c286e700aa461c1a28e811bf201d47e941558dce01548c38e031856226c1a28154820f01548c3810701a23bbc3e887d30002039442488e311361f9478884f30052077a083c49100aa461c08380d103c20684248844b283a039444d84fb08f62afa0d0c7d1039221bc0d0909706ee46149a581cf010107860688491089607240728fdd09f60d7455740d18922185c0fa8009164603449cb41c79fa60024065415582be395c9c68155038d077e78a832b1e2d073e15f825083435074488889b0b5e11549258587212e16042bf83bf03423eb20e4c4f50fa6244445c889b0b5e519c228860124a5071e94384510a5213b469041b9868a41ea0afc48f02bd018e12992fb1052018a0dbc4f5019d063e1b5813b031d06c6298915682bf124472b41499b7e45d202ac25900a9025644c88b702cd01561bd81130b4a361c26c944706d6057c0c7920502920fbc0fb809500aa1a420d6d129224e3bac9c69116832b3a4c7cc83211f2d063e08985a525ad04be0978f7e82cf007427a8db928cd032e00e80ca82bf16943f084d9288e0daca57873f0ef21b341ca4029802e00a2046c255011a095a0abc2e104a5054e19e82b082a347943ea8ae3178d050e7c983a11e11023615f808c8283009c0ff41338d4e071a083c01703cd01a63418068820b085c0a140fb80ee0f3201ec03d0005037611e8002819f045c10e40cba83a00d205bc02d016b012486540ab805a405204ec2bf0155015e3e980359136229c8f34003816e0124001803500463e340018035003e014e0128f2e800700d400f8023000602dc02b805309563f941e88071036a44d202bc035000602dc6b78053013a06d402b409d804600ac0af81070196445c0ca859302ae1f848ad90430c02496490d814a80a702dc02980878a6216848d181f108c1014e6b78035003e0094800403580a600d47c14053806a014c001808702322ee40dd92890b0e3e343578593005602747bb81e104c63a5a04ecf71275a3a4a043c03500a6000c05b8f8d1ade0654357834f063600ac04380b50226033c14d8bbd013a2c9418886e11abd033e7bb8f9f1f4213cc1e240b59f4207247bb40879ee24d347cc40358b2600d201cc58725dd00d601a80530006453c89d802b0496444a01ac003016e02d401a8d6f02822b1c94385af091e492c1e68039021a0bd404e917480731abc01581dd225900d605a8003016e00d43e988b9010e1f4442d80cf032a2ee494485870071033e92c912a806b02d400186af0dce1f440159309268e069c3658587006902d60299163016e000c0298d6f0fa2216c05a8bb9079a496488e40b58fa622e43e8883d016a457429891f7016218043f08ea6816b0d5c65293a51dcd02c6298890081330d147ef4053800602dc2d08461091212e425a80dc809704641d540038096000c09980b1016a11da025c003016e012c0298ded0266079c7bc4053816e000c0298099009602dc0018e670376079c89a4099816e02640678002813302dc0258003023251bc2d08689004a06b42d78e6101f60cd48a2404b8132041400180b702664a246c3858702a2164c025815319620ce20a9cf2525e23e2a025cdef009637da0a8cdeb03ce3db2099c0650005041600180b700a60262067c1190371026600180b7019e1f4441e87d3113601940dd8d870132329480040cf800602dc03281bb04f2445a04cc0cf22b900d65a98eee801b075455a4003800600d40c78025001900d60018f83000602dc01a80990fa6226c45c8105026644ec24881ed019d04ce89d80ff229104167308e5d0a62081c8fb91c709da1804732923d26e208b42ea40998fa622e4232930f0362452201ac0b7000600d408287d3114e50d42328c4904ca244429485af013104163e988a71cba119437394351cc6038c631846b001206da01ac1bd1cce00d48a740ff8a62124409940e98d9607949764035a86a03e48a680ff1df5000e001803501d200940b340358006005400f80b7006a041423b81b5047504162d080252346118470584ed0e2900d600a801f0036008c737802501f2372a001c0b708ca000c01a81951bca1b9ca1a86171e9e1f841158f1b1e964fbc8f58150806b000c05b80351eee0efc3e987c7230249646fc88e5114e119417581531f4208840828f8905da46fa0a9c497050a30b45eb4035800602dc0a986e70c2e50d43f0822b006a185c3e987c71136460492c81cf1bee37841ff81f91b9100d67c48f25006a37ba0a9cdeb0c2e50d43f08f731e4200d61429402800702dc00181950fa61f4441e885b10de077c92c8219043e14c48fb82072696180415f87e11a5609049a582bf077e0bac7078ddd06ae02ac0a9803504f5087e10c87d110b649643e9889b019d) (ReplayFast.packedGroup 6 0x13cc72c89192065018648788950fce396c9ea903480a300ec75a8029102e396c8978195280100a603080290076015404d831500a23e7c0b1802122c1014603380511f4214c4191916280cf1e6409b92a280a3096418781ad0dd248e40928f8d0a620234033836700a210bc3938c350dd61bbc61c91fb0e661adc61b406180523ad401d4029808200ec030802901031b8c3cc92a3102a0b940848708805301ec03f81630fa61f443e1889b11ca21243f3808101fa00a40a440fd9d02078474140819f1a39bc8b081a127aa411a03fc05502c1018640b91a30b4201fc03281170a2611844388c81098e17dc39f834d1c4638b41bb80808083450c889803b01fa010403082f305ca0572030c055032e1f4c0b188a70546096489d8f831cce31640d085af25290106030815b02020104733410185e60a94a1991a10976483c0c440418026010207ed143020203f4988913b06464532080c03b020203f402a809a820303f402a8197021e04048878f6b01c607b2087c03b0202443c72781a1032a40a2080c05501fa065c01d812b020103f601d810f222601847c1914f229a513c07e410f8076050401380f125ca468c2d0810e828306bc0098e6680fb205c2d0811908c201f462240fd81fa019a097c4f305fe019a075c1a10281026e0d083ad01e2009c04d93d301d60bea095c02100f6015412c81630fa61f443e580011136239442488030fca054406b881505ca0d341b38363239604ac7bf80291bd904ae217802100f60684694809903aa04640958035025e061c81d415180021f943e888490fa6239444d8151092200a4630914a82a339940f08e628203442489b803b00aa058c0008f790fca068481b93d51cba054404d807b02ee06840804151a212096408c83ad04123de40a88531114e22e41d988f880cf14c403340fd9236067201dc033007502c616e93c101f900ee8a18033229200cc058805502f2013401d8efb09ea103a033c067192a341a058c179227500ee019914f02f205ec02a804d0f8e1fb43e988b9008a00ec91780b1222606c40c6819320e506c608c83ad03363de20bdc04500aa013477c8ef1245e3be40cd8d23000a045c247817b1ded05e60bc8033229105e60198179036208848a041b19df600640d7c7d300ff22e4453807e835b0a848e041798dd2015440b86892346168408b84610ad64dbc291868b0c7e1ce4a0d875f0d8e131c031827700660a342d785a108c212240bc80190fa6244447286c3227d05e62d0846109123bcc77b92d51b65040e27f82a7039d03d600c9272817f476c2ca8103017e14240bc84e5053203d416241a1822e00bc0e1409b81360e820cec85b11c6324c64d419580264cfc9ea419385a24a9c3e98037000206cc93b88ed0fd60bf460786f5012222b41ef8889078221f43fb4175a30e39ac8c380131fe50566349819c801b0d34006414d9a3e1f0c93b88030fce064a07ec1c105ba03f2067c02102c503060098e68813301b4170825d038101d6235846d05da123c64b8def036239aa028c1c105c203f2026c1af1d4a00847784033805a00cc02a804d1fc60064777404d806601140268075224901360198eef008a00cc8928055009a01440b7861700aa13240b881c9230a09dc8e0819d1c85014637381bb0d660bcca1981b901320afc1a68e370f8e200c3f691cf00a24752026c045009a44743e9889b0182161c03581ad09ea4cbc89740c186d24edc22a404d85e60a940a6815c80730cbc0ae4033807203040194039808a00cc02680cf02b2006401c80871e2100e602a8817023200e474c415980aa0564043900082b3015440b811900723cba067c05502b1013602281850066013403ac2212346168423087d3097248540e2404d80ca01547ca8039804e088440b8c832346168408b882108c208bc3cd8d8f0e723194363805f00c500ce02a8039019e0e8c0268055037600cc1df84c91d3601d41bb8ac302e9033e06783a302c601d474c40cf819e061437383a3068a01d47c681c71f3d01d630b86e700e9033e0c283a30c2e1b9c7ca807580ea0ff46de40398072033c781805500423ac2067c055009b007400c8ff6807301140c28039009a033c78887d3113605747818f1703c23c52067c0450f8e1fb40c2805502ba033c0ca83ad1f190656847916322ba06347fb40cf819e04641d681a30329033e3e387ed00aa06842479175213645c40c69002809b01341d68f94809b3c2c84a8db722d900e602281850072033c3748f8d1d323e6c27a932f0099077e3a785d48073033c3e9889b03ca3c0c37481df007201aa0f2c3ad03ca1f2c40180551fee423c03581d72696161c64c41e5875a4a8c0d086a7091e45c408d8368819f3c2c8ab806b0b0e033a0f0c4f3121d073e2318461097208a20e4d02b1d6e071c818417b854a0bcca1992fb00c620a41d485fc82bb0a9405c82f2829b0d1437d814c806700cc76141599e1600647ff40cf86d2459a022c0cf008a39bc0aac02d02a9033e01680cf008a055489d40cf805a055406740c18182205a0aac22102b1033e0168045223a01548be804502aa1b9c02a80011e061f948ab8ff7068a45849ea80ce82ab01548be80450fa2212400087eb0fa623b445c8f0302ba455c6d38ff722c64574168801103660d241de83b705ee2ce40aa415d80aa45f400087e50656)))) (q (q (ReplayFast.packedGroup 6 0x501204fc03d204e02660038048810f0d9c0ed407fa04a00f4826404d803201346b78077016101e60169040809b01dc0268d6f2039013603b804d00bb008c010807902220d7c7d1404d8fa6226c026841d1ade408a026c009091e243c94384ed0a521b9c273403180620372020c031000500de30d924b0dc6077c1ca40278856105c29f40258e1a1c242b692e68033014434480250886010440b91a3022e009c01b8019220100de00192bf051e321c063401980a201040138065044216849448025005a021c8358fd121f231f476e8019006e4362013c5a1004d010618b807f008201740208065234613b42218025005a06fc7e88e4700261f4c45c804d09a101fe0208443220201762d08689005a000c91b84e108c6118406a8ec08083055402e85a108c2468c2b583dd030608849448c830d120094016805f00fe131c04f80410bee1e7439f83630131027e217842d0ad6131c158868304a6150404f405f8612033a02ec5a102aa11848d1856b044200b402e9237010a0354263405d805a02d403e90ea80773f441ab90e4804f205c23084b9096a00ec64191a3004a36b401383ad005a471411082b90b8e15041008c6718ca18fc306805d00be4d9c39c806306d903f60c3812d1a3d03e603090e481e70ed40e881d303aa07ec55a8343041d03c600b80fe81db4e2c1658b1c809b43ec2989100808b013402240c98e22032206fc2bf25f100ee8d18103024200ea032c0ed00a600b406f8003004a3c9c0788df10026205c0328f7b022e3d347b78f3d077e0532078c0df06be000a076c02d00a6037c0018f8506be014c0168df101e23e4c06f86af005a03b40298f8f09e6000c48480d5028e4fe47c840f181be46b400140af81aa051a029c0df00061abc7c184ad01e20d3c6fc8f45015e004c0298f8c815f037c00180f3015e3d42079cf770f96200c3e187e726960afc7c684d916f23cba078c0ed1f36037c00186af095a46b47d082371bf103b606f86e700061abc48440df80a23da206bc25504ae0b8c0f940cf990e07a40ab4077805201da063c1911abd030e6af82f102b2218205ed12f091e447205cc055005a00a400390ac816300b480f408d9136229c08b81190896123c487846908d6115429485af0b0e15fc04690e7212e02c40358ede8163408430087cb103a34c47b1814b21b50236300848f114e11a429481ed017a3b8c6988f6880fb00b4005c00b011a4384726801500ca08f405c807c811b43840468cb7047a4d2c058807d80660f32005c07d047a030c00580c71ece3d8478f82cb003e01949a58f48818f43ec07c80872201030e012807d80fa08f469780c3016304640dd80b08187438483880b9811a4d2a058d1072202066c87a407d847a002c03e8f6921f606d4880408da20e0b2c870407d82de044c192400b81e201b41d6800b0742045c03e919d259d01f6076830d08563cc2038c02701e20e849ee93d318ca1a1425f4069847a007c1094061805a0182033c1431ce901860038055005242da02ac00700520122028c029000e02da019c46f00a100a6014803300aa014637380710376185c591847126e64e5c28680df238a089c3c580510f050156014846f006501463ce8731243e1d62026c5d508264dc2022c1ad016100ce0148033007301ac3cc80c30dca185c020859d0baa1a6c3a782ac806700cc016803880831da42cb8738807301040148039008901060148045008244ec8a180550052010402687d31136453c8a6938d1df501068d181030c1e00ee2e3828c80530104014808d0075010612c803b008200a6014805100aa4002028c02900c200b40348051005201547ff815d00cd01a6016802900c2014401d802900aa3f8c014805500d2026c7ff805500fa3fd40978f2a80fb01547fb83271e5d01a602a80671c123fc40b58ffa80cf01547fb82371c210146014805100c301548024051805a0184028803a80c300ec75a85a108c2468c28984ed00aa096426385f70bde1ce439f828d0f1a1e741b1860100c20afc45784d280c3205c08c8c8304a6311415880f300f900ee019802900aa3fba014c02d005201a435392a280530154034815d005202e40ba803b00ce09dc03087670d4e1eac9568756817300ec034807f82b604cc03f823480d300a48958069017200a48ae80cf1f3502e601d8069017200a402a81a1013645c48ae8e7d1232414205cc029229101a601d802904b2205c34491a30b42320c0328eb5022e144c2309097098e1a0c2fb85ef02e201a42a0873f0eea0d8c3ac836f11ba0e1c08582b1082a094c06c82bf229244ac9a58acd002637e2033c0b904a500a601d802900ce02363718799102a0b9438486c92545019e04680670052455c01087d10fa623ac44d811f22d902360148051007501fe2e3825e80cf00ec014806100a20574353876700fe1eac3e182050ea9018615182e102ae095c14f81e280a3056c2d08b27033e097a014c03b04b200a402091250052014401d805500c2026c8ab802102c63e52030d15700c213cc8b640619cee4fe48b54051805200ec8d185131d6a168423091a309da131c2f7828d0c02134c45c8c811ced0106371879901ae205417280670e120d8c0a9402980a200a4020803b00aa018404d912f223a008424781ed1eed01868978055018e0204030911d022e015a030d11d00c2) (ReplayFast.packedGroup 6 0x83200ac18500c1004e01480fa802300a4880400d815a0372005c03118950026018813e800b00140038005005202da002c00b002a009c004800d002201140098005007a138435784ad1d01004e02783bf000a00f427080430026016c0a6849122c1013e002803d09c244ba022c04f00d6123c002803d09c2010c01686af095a011413a82f500ba0434173885523060064062805f074601d4029846727ed011601e86af008a0a2c021814f000a12b4089816d00d6123c1c1837d00ba0efc0389241057e4f02038c36f007a216c42c87d110da0d2c1a681270246035c29d843902762ba2035c03d000a1abc0228277051601c41df806b06de0df403c88df0d861d7c0434079877e2154435924118620d2a035c6af04ea0bd40358855057901c601e86af095a396a035d18311be0514235405d80323942027c03d0086125c0274045800a0732008c00b002a002401e86af001a001427081190b260e8c84d909d212e48e400c908e801b044c08c8fbd0012002c00a8027007a35bc07b83bf022640043578593095a401470880111d62006402f806501e23fda004c00902263f52004c027001600b400680b5002a0024035802100ba01ac01080452202044c0218071003206a40d6807900ca14c409293f680f300b404d82a501d501c601080191c8901ae02290e11c9a00643e9806b21ea0014046406ba6960afc17991048013002400c83a30dce2c8c30b803307f9017600c90d6808b0464838400d8032009c00580150232011400680b700ba3afc0f5906f07ae4a8a02ec49100b63b5c02181ab24160c4a02dc01300864d2c64a8312801b005405b84910026010c004805b0626348c13b84ed04aa0034052405b8086124406d805a808b004c01380430016046484f90691ad6359c0228edb00ba095c035825301b609dc0f7406b8226046400480a280bb0afc9a590d6808b004c0138043001600540d581d70f8e0d341a8835501fa1fb412b82550b0e0afc13b94af01ea022c189873f07e2189c073849503b216341fb854b1191009e005801521d6044c013804500ba001401e84e10086044c0358d1b1a3a4f246d491a70b6616c400c93d101124fe4313854f040501ae02e8005007a1384016806b00323122035c043007a013e002804f062501760138005007a13840218113005a38146608e63197e01743e988a7113600640718e5d08d64a1c22980a70b66153c347858b11aa223202ec113008b00640cb402786be00f200ac02d002a439485b802d004e0d7c72f4027804e00b400284e1227e0064899811b0111009e0169141000a138489f86af095a397c016801922664fe4016800909da13cc591913c802b044c01680151fa23f1c0168113000a13847fd86af0b260e8c00c84ad1ffa3fe47f8816b1c11005608c802d002a0174850906b21b201ac195857d003243dc02290ed004e391a02ec593002b00b405a803b002a00b400284e106be01741df807122d239cc0098011021a3c1c17a86af04e209d41c181e880e300b473b83bf005a010c0098027029a455a034c05f00c9017600284e1023200b48498e292122046401683db00320e8c845816b212d00ee01690fa804f008402191e1192a4d2a00ac015005a007e00c9114802b044c08c802d0086053c002844b002a0d3486c90ad09c209545ed912104ee394c261929b030e12743f4858702521d043218aea802b00b486c802d215a00142709121023241dc22581130086053c35784ad285205b42618187035612747748b0d2672033c02f802700ca07f457c400b80160054016823d007a449200ac23d0226002c01e802d1ffe002c11e8593002a046401e86af072a0e8c1e683bf000600b4021801f00320d5c99581651e12476415f80d5007639d409c813d0b0e02148b4403b822604640168043029e04d49ee82870a89005602e8019005a046411e803d2106044c7f386af0006010c0a780050012164c1d19141221644f49848243059613cc67587ef0a52475472f8ef303ba01c2005d0eb047a044c08c800900163ecc1e6906503f23afc03e850f1645002e87081130076002c034934b00320afc076803900d6025c91e859d2939002e11e8113023200240059101002a019405f8d2f26960afc03e850f1b82190c0544015801644041df8113008600549a593db059618041ff9106802b007c7ea400b847a044c005806500f20efc021934b013a4ee2005c02d002a002a03cc0191a5d005611e8113023201e4697801f002a09141678e0080f34d2c08682bf05ea001400486e300d61e6491e857d0b2e16743c7852d0f0619bc06c403b877e044c0168fd10076007c03c932926961f4c87c806b057e226c2c381ca809f09dc12982550d5e093c139804f04e101e602e801906ae0464016801f047a001c03c807f007a41a4879932b21ad01fe84591552656445203cc007005a01e42c990ec80f3001c11e803d21e90176016823d003244cc01e805521c5010e08b8042809b10f421a82ef2609010e00c9047201e01e40149027003201e4014805d00860014270804d00fe0d7c711407f892203943e887cb0fa64a1c48884ef09e2238c40e889b0a5e133422a81a50bb24e3c3da87b30d7a34d2026c04d20a1010e016804280f3027c00c8079018e027c934802d0156501c0118357000e02c4816932b0b2601fa063c09f005a)) (q (ReplayFast.packedGroup 6 0x6c00b912d091e025c00f4017802e00862138078803750d400bc017003a006c00fc009006244a200dc0892219005e00a801d00ae003400190dc802b00a4018800700ee42ba006c34f0001002600c86e3001224240148037079e1e6491b832b0072020400784c5004a0b8c0068785243e50ec216841100b9003e00090ea801b1e643d5874505ba0d8c39d4009816e001c2c990f5016e001c0118593065600b400b90e500ae4412002c05500020d3c26286011b5a161c017800f02e601b48808ee30032047487a40038682000600b8003007a000400282910105001600280170d5e000c01e8019246e12b40698160800b006400280090006021c006915c8013000c0068005010e015c8b84005802e000c01e80690003005c001803d0d5e12b400c80050002005c001803d031e45f2002c001002e000c01e801900360f3c8be4001803e00340048005002a000400c802100061f4442d8017007a445c8ac8215212e492c2d7801b1b5239aa010d15b001b35bc00b4001800a002400c8003002e09648b1911d0f8e22cc00087eb0fa223ac42d82d109ee02cc9d88b15042a2404607808f09a60ef42978623063a003200ac017000600f414892f9009a095497d8297085e4a5a006c3050c0a233c433400580061f1c4598001234a1f444758009002e00f4002801f00422aac013800b0146005c001803d15561f4442d800d1f920a4473d81810706124400a948d12220bd42d7810d00b1009e0018001234a009c72a826b2251009e04491308043001400180570012008401891268043007c002800300ae1f4442d8009006245bc10a80a116a5001600b94350009002e16884fb04221bd424480c8800b002401080050006015c3e8885b005a002c0138e7f042208540dd8c8c804f0344001400b802e000c005803c800b000c02b8017007a0a3c0158aab000a012c1df909a8043000c0048017007a1abc2568017000600f4357931f00ae00048d2802102be33148964021a86a005a004ceef00323c0c0018001234a00242488911014e115200ad2df000500365878c4d25f100260018057002e00f40048aab1bbd002600b8003007a376c1478005077e3b140dd80371e1a02247894005a40e49da001c02d001a3c2c0198019005a455c0169125001a005c01680051e0a000c08880890b263c22001c00306be005a002c02d000a459c0018017005a0a3c40a8071001200841c88ffe801300b43e9808522d9001600b800300be0054016811102d200140328e77212a002406f934a801342548b583bf269602749fc4005802e00b40888d871cee3ffc03780010fca005c0018015005a001493b82bf25f2094c13b93f322d5001630d8004800700340048017005a000c020808b1d9d003600b8d6f001a00b40189166803f164c00b401b851e00ac55592bf035a511c06180751abe01fc964806302fe00fa006c019005a455a005c6af263d002600b86af003e00640058357001a0efc01a80dd047a010400d802d00fe0f3401b8d871ffa009c0044035803e00341df800b06ae005c06e823d008200b403f83cd0116361c754400d802e037411e80410032006c00f86af00fe0bac006808b005a3bf418d80891e11009e0168ff1012a3fe2006c02d01163c12005c01701ba08f402080190036007c357800b0019006e016808b0229003611e8041233230ec8fa400b802e007c06e807f001608f4357831b0032003400a802d076a0efc1e6802700e6361c944861b0b0e230c0ea801b049a0b2c03381391ff9006e016883d23ba20140988ff91ffa02147f8400b847a1abc06e807f00f6006c164830b02ca002c1da83cd00e6361c925861b0ea6230c63a8786803f00b400f802d006a00ec7748031223d00ee00b823d0082022c06e4035802e01fc06e4017802e01dc01a803b002e011c77181bd00f2016c87a85870b5e062c04c4047806a005c22180790b0e43d47718b53220d00d6019801780a200ec02a9101002e006401a80010f8e021c8d288b321ea3934032806b01463b8a01ac01921ea440400e80191c9a024c77181b500d6019200bc047011a00d400c801721e900d600c80010f8e1f4c8d288b321ea014c01a910701330cac882408d80520b0c0244047802202648804015816a4144058808d002a011c08887d3006a50d4829404780ee409a00ac09b00fe02340238019203a3cec01481050029011e04680b100323864a1a805b006641142d780471b51026e05f808d1c2e02c42488017012d0236016904f003202d404f8029208e409c8288aab011a414c04d8eba8183008c00a40b5816a031406085930112415205ac0c5018202d41af8110818b02d401490268183006482340af815e3f2205fc019205502d604f80b1805a413a056d18701823fc2013c02d1b0e009a041c2531f6e020a055c02d01f102a6880808921bd01762e78dad00ba4df40be40878a62021a053c5af0b0e013a002c00501e5015e002805680cf00140334095800a0252052c00503e9028e0028166813700140654035800a00d204bc00501d1023600281a6811700141cb4089800a066a043c00507250216002819880ff00148ff4079800a1b2a03ac00524c101c60028ad680d700141d0405d800a4c9a02dc00525d9014e002927e809f00142c04045800a160a021c0050b09003e002800e806300140d14027819a) (q (ReplayFast.packedGroup 4 0xa40d0800e802f123c0778c6e802b440403080051f35004e01e805f00ca123c0038dab001a4522003c00700260024006914e802700a40049106800f002c0048049007a001c874807d1dc1002e00580150012453a005c00d0002005400594870012004c8374015802e161c1b4801d002a02ea00ec015003a112c05e401d803a13ec00b858708ae225c45988952306007ca3386011b3a010a00fc00b003a029430d8617212d005e00e84fb002e114c44a91831b3a013a00bc01f0f1a123c248801509f6011400b86f9057e0b4c0108e57216200a495f90dc80431de4560804900520bcc7204017808a180400588eb116e519c00b87790689007e24780150016007c47588b7008a1804a33941b002d007e00a848f225e122427d86f2802f449c30c907a802b13ec005801d05a22d4c00a80910fde23ac3b8862910b62c549d883fb07a6161c3c9891d10f60f046d68000802b007400a8c7f0ee1005610882af124a082c27d801d091e005493791a8802b0b443e888eb26621bd2005c017069e000400b8015003a002401e940f00ae23ac8a7801d16a60224005858700f2451200bc0170002006e03090ea802f005400e8009002e00a4030934b05a20b2486a4017802e13248804017803a06da00ac015002e002486f801d004202a200bc01d0012) (ReplayFast.packedGroup 3 0x80050006006a000c001007a02bc0024001800a001c004802d069e00048a080192266038410d80ad011250d489e40078156000426285cf067e00160038005020d001e0288001000a00b41a790fa800b001400c800700aa43d2003c34f000244ea002c005225e002c000834f000e003402480232756002a006c00500524412005d14d000b003c005800d000a018476c40059dde3b8c01480050092030474c400d801e002c0068efa801f00cc2478007001e004401e805f225636ac032401181724382007c48f000e004c0078dab0022440402480230445003e009801500ca001c03580170092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35794 : (runProg 6 (evenMask 217) (s35794,get4 s35794 0) p35794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [63] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h55 h57 h66 h85 h89 h105 h114 h119 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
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
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s35794 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3412,(R (R Z7268 u55 55) u119 119),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z737,Z4386,Z737,Z737⟩,⟨(R u32 Z1577 32),Z5389,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,Z6751,Z2295,Z2295⟩⟩,⟨⟨Z261,Z3596,(R Z7434 u89 89),Z261⟩,⟨Z997,Z4682,Z997,Z997⟩,⟨(R Z1813 u97 97),Z5787,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2472 112),(R (R Z6870 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z395,Z3835,(R (R Z7608 u55 55) u119 119),Z395⟩,⟨Z1162,Z4940,Z1162,Z1162⟩,⟨Z1953,Z6130,Z1953,Z1953⟩,⟨Z2775,Z6995,Z2775,Z2775⟩⟩,⟨⟨Z563,Z4122,Z563,Z563⟩,⟨Z1403,Z5173,Z1403,Z1403⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z6474 u85 85),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u125 Z3151 125),(R Z7123 u89 89),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z7324,(R u1 Z44 1)⟩,⟨Z773,Z4454,Z773,Z773⟩,⟨(R u32 Z1628 32),Z5472,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z6774,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z293,Z3645,Z7492,Z293⟩,⟨Z1029,Z4751,Z1029,Z1029⟩,⟨Z1843,(R Z5907 u85 85),Z1843,Z1843⟩,⟨(R u113 Z2514 113),Z6904,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z472,Z3875,(R Z7654 u85 85),Z472⟩,⟨(R u32 Z1212 32),Z5059,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1973,Z6194,Z1973,Z1973⟩,⟨Z2882,(R Z7041 u85 85),Z2882,Z2882⟩⟩,⟨⟨Z617,Z4190,Z617,Z617⟩,⟨(R u96 Z1444 96),Z5217,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6549,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R (R (R Z3232 u55 55) u59 59) u61 61),(R (R Z7163 u55 55) u119 119),(R (R (R Z3232 u55 55) u59 59) u61 61),(R (R (R Z3232 u55 55) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨Z159,Z3498,Z7353,Z159⟩,⟨Z895,Z4538,Z895,Z895⟩,⟨(R u96 Z1654 96),Z5624,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),(R Z6806 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z334,Z3680,Z7525,Z334⟩,⟨Z1096,Z4805,Z1096,Z1096⟩,⟨Z1866,(R Z5987 u89 89),Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6934 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z501,Z3990,(R Z7700 u89 89),Z501⟩,⟨Z1250,Z5093,Z1250,Z1250⟩,⟨(R Z2024 u119 119),(R Z6302 u85 85),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7062,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z652,Z4258,Z652,Z652⟩,⟨(R Z1489 u61 61),Z5260,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2224,(R (R Z6658 u55 55) u119 119),Z2224,Z2224⟩,⟨Z3318,(R Z7203 u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z187,Z3528,Z7406,Z187⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4606,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5724,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2430 112),(R Z6831 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z357,Z3794,(R (R (R Z7574 u55 55) u85 85) u119 119),Z357⟩,⟨Z1138,Z4892,Z1138,Z1138⟩,⟨Z1911,Z6042,Z1911,Z1911⟩,⟨(R Z2680 u114 114),Z6966,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z539,Z4058,(R (R Z7755 u55 55) u119 119),Z539⟩,⟨(R Z1333 u58 58),Z5139,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2050 48),(R (R Z6386 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7095 u85 85),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z692,Z4322,Z692,Z692⟩,⟨(R u96 Z1546 96),Z5292,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6731,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3339,(R Z7233 u85 85),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3427,Z7297,(R u65 Z28 65)⟩,⟨Z741,Z4402,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5406,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2326 105),Z6755,(R u105 Z2326 105),(R u105 Z2326 105)⟩⟩,⟨⟨Z267,Z3616,(R (R (R Z7440 u55 55) u89 89) u119 119),Z267⟩,⟨Z1015,Z4698,Z1015,Z1015⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6887,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z403,Z3854,(R (R Z7633 u85 85) u89 89),Z403⟩,⟨Z1191,Z4960,Z1191,Z1191⟩,⟨Z1957,Z6150,Z1957,Z1957⟩,⟨(R Z2782 u114 114),Z7004,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z568,Z4142,Z568,Z568⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨Z2151,(R (R (R Z6479 u55 55) u85 85) u119 119),Z2151,Z2151⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7131,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R (R Z7332 u85 85) u89 89),(R u65 Z116 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4474,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6784,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3654,(R (R Z7497 u55 55) u119 119),(R Z298 u66 66)⟩,⟨Z1036,Z4760,Z1036,Z1036⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R u113 Z2604 113),Z6908,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,Z3879,(R Z7662 u85 85),Z478⟩,⟨(R u32 Z1219 32),Z5064,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R Z2890 u119 119),Z7045,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z628,Z4206,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5228,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2178 122),(R (R Z6556 u55 55) u119 119),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u125 (R u123 Z3249 123) 125),Z7178,(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3505,Z7362,(R Z163 u3 3)⟩,⟨(R (R Z906 u17 17) u50 50),Z4554,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5666,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),Z6810,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z344,Z3715,Z7534,Z344⟩,⟨Z1101,Z4818,Z1101,Z1101⟩,⟨Z1870,Z5996,Z1870,Z1870⟩,⟨Z2661,(R (R Z6942 u55 55) u119 119),Z2661,Z2661⟩⟩,⟨⟨(R Z509 u66 66),Z4006,(R (R (R Z7708 u55 55) u89 89) u119 119),(R Z509 u66 66)⟩,⟨(R u57 Z1267 57),Z5104,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R Z2028 u119 119),Z6318,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u123 Z3032 123),Z7069,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z660,Z4274,Z660,Z660⟩,⟨(R (R Z1513 u85 85) u89 89),Z5264,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2228 105),Z6713,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3322,Z7209,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3540,Z7413,(R Z191 u66 66)⟩,⟨Z979,Z4626,Z979,Z979⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5745,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6839,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z374,Z3813,(R Z7583 u89 89),Z374⟩,⟨(R Z1142 u85 85),Z4910,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1922 u97 97),Z6078,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2734,(R Z6973 u85 85),Z2734,Z2734⟩⟩,⟨⟨Z544,Z4074,Z7782,Z544⟩,⟨(R u122 Z1352 122),Z5144,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u112 Z2065 112),Z6410,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z7103 u55 55) u119 119),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z697,Z4338,Z697,Z697⟩,⟨(R u96 Z1556 96),Z5304,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6735,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3359,(R Z7240 u89 89),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3433,Z7307,(R u1 Z36 1)⟩,⟨Z746,Z4418,Z746,Z746⟩,⟨(R u96 Z1601 96),Z5417,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R (R Z6760 u55 55) u119 119),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩⟩,⟨⟨(R Z272 u5 5),Z3620,Z7455,(R Z272 u5 5)⟩,⟨Z1019,Z4718,Z1019,Z1019⟩,⟨Z1822,Z5842,Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z6892,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R (R Z7638 u85 85) u89 89),(R u65 Z437 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4994,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1962,(R (R Z6156 u55 55) u119 119),Z1962,Z1962⟩,⟨Z2840,(R (R Z7012 u55 55) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z591,Z4158,Z591,Z591⟩,⟨(R u32 Z1420 32),Z5192,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2161 u41 41) u58 58),(R Z6516 u89 89),(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R (R Z3180 u58 58) u61 61),Z7139,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z7337 u85 85),(R u65 Z126 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4498,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5558,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6794 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z309,Z3663,(R Z7506 u85 85),Z309⟩,⟨Z1040,Z4773,Z1040,Z1040⟩,⟨Z1854,Z5960,Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R (R Z6913 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z484 u9 9),Z3883,(R (R (R Z7678 u55 55) u85 85) u119 119),(R Z484 u9 9)⟩,⟨(R u96 Z1235 96),Z5068,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,(R Z6246 u85 85),Z1990,Z1990⟩,⟨(R u122 Z2984 122),Z7053,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4222,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5247,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2198,Z6580,Z2198,Z2198⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7188,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3515,(R (R Z7373 u55 55) u119 119),Z173⟩,⟨(R Z931 u114 114),Z4574,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1734 u33 33),Z5686,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2406 48),(R Z6819 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z348,Z3756,Z7552,Z348⟩,⟨Z1105,Z4848,Z1105,Z1105⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6008,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2671,Z6951,Z2671,Z2671⟩⟩,⟨⟨Z518,Z4026,Z7733,Z518⟩,⟨Z1310,Z5116,Z1310,Z1310⟩,⟨(R u48 Z2035 48),Z6332,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 Z3043 123),(R (R Z7078 u55 55) u119 119),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z669,Z4290,Z669,Z669⟩,⟨(R u32 Z1522 32),Z5269,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 Z2232 123),Z6718,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3326,Z7218,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3561,(R (R Z7419 u55 55) u119 119),(R u65 Z227 65)⟩,⟨Z985,Z4642,Z985,Z985⟩,⟨Z1797,Z5758,Z1797,Z1797⟩,⟨(R u48 Z2456 48),Z6848,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z380,Z3826,Z7591,Z380⟩,⟨(R Z1146 u85 85),Z4916,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1929,(R (R Z6086 u55 55) u119 119),Z1929,Z1929⟩,⟨Z2754,(R Z6982 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z548,Z4090,(R (R Z7804 u55 55) u119 119),Z548⟩,⟨Z1362,Z5151,Z1362,Z1362⟩,⟨(R u112 Z2073 112),Z6432,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z3094 122),(R Z7110 u85 85),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z714,Z4354,Z714,Z714⟩,⟨(R u96 Z1560 96),Z5333,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6739,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3385,Z7248,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3439,Z7314,(R u1 Z40 1)⟩,⟨Z761,Z4438,Z761,Z761⟩,⟨(R u96 Z1605 96),Z5459,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2339 105),Z6769,(R u105 Z2339 105),(R u105 Z2339 105)⟩⟩,⟨⟨Z283,Z3639,Z7474,Z283⟩,⟨Z1024,Z4737,Z1024,Z1024⟩,⟨Z1830,Z5870,Z1830,Z1830⟩,⟨(R u112 Z2484 112),(R (R Z6897 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3866,(R Z7646 u85 85),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1203 32),Z5030,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1969,(R Z6186 u85 85),Z1969,Z1969⟩,⟨(R Z2864 u55 55),Z7037,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z612,Z4174,Z612,Z612⟩,⟨(R u32 Z1430 32),Z5202,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2166 105),Z6536,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u125 (R u122 Z3189 122) 125),Z7147,(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R Z7344 u89 89),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4518,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1650 96),Z5564,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6798,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3670,(R Z7514 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4779,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1859,Z5966,Z1859,Z1859⟩,⟨Z2647,Z6922,Z2647,Z2647⟩⟩,⟨⟨Z492,Z3974,(R Z7692 u89 89),Z492⟩,⟨(R u96 Z1242 96),Z5072,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6276,Z2014,Z2014⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7057 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z647,Z4242,Z647,Z647⟩,⟨Z1472,Z5253,Z1472,Z1472⟩,⟨(R u105 Z2217 105),Z6610,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7194,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z177,Z3522,(R Z7399 u85 85),Z177⟩,⟨Z936,Z4590,Z936,Z936⟩,⟨Z1749,Z5704,Z1749,Z1749⟩,⟨(R u48 Z2410 48),(R Z6824 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z352,Z3761,(R Z7569 u85 85),Z352⟩,⟨Z1121,Z4868,Z1121,Z1121⟩,⟨Z1900,(R (R Z6016 u55 55) u119 119),Z1900,Z1900⟩,⟨(R Z2675 u114 114),(R Z6960 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4042,Z7742,(R (R Z533 u3 3) u9 9)⟩,⟨Z1321,Z5133,Z1321,Z1321⟩,⟨(R u48 Z2044 48),Z6362,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7087,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z677,Z4306,Z677,Z677⟩,⟨(R u32 Z1532 32),Z5280,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6722,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3333,(R Z7228 u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3572,(R Z7426 u85 85),(R Z244 u85 85)⟩,⟨Z990,Z4666,Z990,Z990⟩,⟨Z1801,Z5783,Z1801,Z1801⟩,⟨(R u48 Z2465 48),Z6857,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z386,Z3830,Z7600,Z386⟩,⟨Z1151,Z4927,Z1151,Z1151⟩,⟨Z1936,Z6110,Z1936,Z1936⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6987 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z559,Z4106,Z559,Z559⟩,⟨Z1377,Z5160,Z1377,Z1377⟩,⟨(R u105 Z2110 105),(R Z6454 u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u125 Z3139 125),(R Z7118 u89 89),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z723,Z4370,Z723,Z723⟩,⟨(R u32 Z1573 32),Z5368,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),(R (R Z6744 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3394,Z7257,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R (R Z7279 u55 55) u119 119),(R u65 Z24 65)⟩,⟨Z738,Z4390,Z738,Z738⟩,⟨(R u32 Z1578 32),Z5390,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,(R Z6752 u85 85),Z2304,Z2304⟩⟩,⟨⟨Z262,Z3613,(R Z7435 u89 89),Z262⟩,⟨Z999,Z4686,Z999,Z999⟩,⟨(R Z1814 u97 97),Z5800,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z6874 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z398,Z3837,Z7618,Z398⟩,⟨(R Z1172 u55 55),Z4945,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1954,Z6138,Z1954,Z1954⟩,⟨Z2776,(R (R Z6997 u55 55) u119 119),Z2776,Z2776⟩⟩,⟨⟨Z564,Z4126,Z564,Z564⟩,⟨(R u123 Z1404 123),Z5176,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z6476 u85 85),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,Z7326,(R u1 Z45 1)⟩,⟨Z774,Z4458,Z774,Z774⟩,⟨(R u32 Z1629 32),Z5480,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R (R Z6775 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3647,Z7493,(R Z294 u66 66)⟩,⟨Z1030,Z4754,Z1030,Z1030⟩,⟨Z1845,Z5919,Z1845,Z1845⟩,⟨(R u113 Z2517 113),(R Z6905 u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z473,Z3876,(R Z7655 u85 85),Z473⟩,⟨(R u32 Z1215 32),Z5060,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1974,Z6196,Z1974,Z1974⟩,⟨Z2885,(R Z7042 u89 89),Z2885,Z2885⟩⟩,⟨⟨Z618,Z4194,Z618,Z618⟩,⟨(R u96 Z1445 96),Z5223,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2171 105),Z6550,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R (R (R Z3233 u55 55) u59 59) u61 61),Z7174,(R (R (R Z3233 u55 55) u59 59) u61 61),(R (R (R Z3233 u55 55) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨Z160,Z3500,Z7354,Z160⟩,⟨Z900,Z4542,Z900,Z900⟩,⟨(R u96 Z1655 96),Z5649,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),(R Z6807 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z335,Z3688,Z7526,Z335⟩,⟨Z1098,Z4814,Z1098,Z1098⟩,⟨Z1867,Z5990,Z1867,Z1867⟩,⟨(R (R Z2652 u50 50) u51 51),Z6936,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z504,Z3994,(R (R (R Z7701 u55 55) u89 89) u119 119),Z504⟩,⟨Z1255,Z5097,Z1255,Z1255⟩,⟨Z2025,(R Z6305 u89 89),Z2025,Z2025⟩,⟨(R u122 (R Z2998 u114 114) 122),Z7063,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z653,Z4262,Z653,Z653⟩,⟨(R Z1490 u61 61),Z5261,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u123 Z2225 123),(R (R Z6660 u55 55) u119 119),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3319,(R Z7204 u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3531,(R (R Z7407 u55 55) u119 119),(R Z188 u66 66)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4610,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5733,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),(R Z6833 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z359,Z3799,(R Z7578 u89 89),Z359⟩,⟨Z1139,Z4900,Z1139,Z1139⟩,⟨(R Z1918 u97 97),Z6046,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u125 (R u113 Z2712 113) 125),(R (R Z6967 u55 55) u119 119),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z541,Z4062,(R (R Z7759 u55 55) u119 119),Z541⟩,⟨(R u122 Z1348 122),Z5141,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2058 112),(R Z6402 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3077 u59 59),Z7099,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z693,Z4326,Z693,Z693⟩,⟨(R u96 Z1547 96),Z5293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z6732,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,(R (R (R Z7234 u55 55) u85 85) u119 119),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3428,Z7298,(R u65 Z29 65)⟩,⟨Z743,Z4406,Z743,Z743⟩,⟨(R u32 Z1582 32),Z5407,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u125 (R u105 Z2327 105) 125),Z6756,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩⟩,⟨⟨(R Z268 u5 5),Z3617,Z7444,(R Z268 u5 5)⟩,⟨Z1016,Z4702,Z1016,Z1016⟩,⟨Z1819,Z5816,Z1819,Z1819⟩,⟨(R u112 Z2477 112),(R Z6889 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z404,Z3858,(R (R Z7634 u85 85) u89 89),Z404⟩,⟨(R Z1195 u85 85),Z4971,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,Z6152,Z1958,Z1958⟩,⟨(R Z2783 u114 114),(R (R Z7005 u55 55) u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z569,Z4146,Z569,Z569⟩,⟨(R u32 Z1414 32),Z5185,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2154,(R Z6493 u89 89),Z2154,Z2154⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7132,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z7333 u85 85),(R u65 Z117 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4478,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5524,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6787,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3656,(R Z7502 u85 85),(R Z299 u66 66)⟩,⟨Z1037,Z4763,Z1037,Z1037⟩,⟨Z1851,Z5955,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6909,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z480 u9 9),Z3880,(R (R (R Z7663 u55 55) u85 85) u119 119),(R Z480 u9 9)⟩,⟨(R u32 Z1221 32),Z5065,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1978,Z6216,Z1978,Z1978⟩,⟨(R Z2891 u119 119),Z7047,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z634,Z4210,Z634,Z634⟩,⟨(R u96 Z1452 96),Z5230,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2179 122),Z6570,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7179,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3506,Z7364,(R Z164 u3 3)⟩,⟨(R (R Z907 u17 17) u50 50),Z4558,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6812,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z345,Z3716,(R (R Z7535 u55 55) u119 119),Z345⟩,⟨Z1102,Z4819,Z1102,Z1102⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2662,(R Z6947 u85 85),Z2662,Z2662⟩⟩,⟨⟨(R Z510 u66 66),Z4010,(R Z7718 u89 89),(R Z510 u66 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5106,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2029 u119 119),Z6326,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u123 Z3033 123),Z7072,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z666,Z4278,Z666,Z666⟩,⟨Z1519,Z5265,Z1519,Z1519⟩,⟨(R u123 (R u105 Z2229 105) 123),Z6714,(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨Z3323,Z7210,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3555,Z7414,(R Z193 u66 66)⟩,⟨Z980,Z4630,Z980,Z980⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5746,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6840,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z377,Z3816,(R (R (R Z7584 u55 55) u89 89) u119 119),Z377⟩,⟨(R Z1143 u85 85),Z4911,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1923 u97 97),Z6080,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2748,(R Z6974 u85 85),Z2748,Z2748⟩⟩,⟨⟨Z545,Z4078,(R (R Z7783 u55 55) u119 119),Z545⟩,⟨(R u122 Z1353 122),Z5145,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2067 112),Z6411,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R (R Z7107 u85 85) u89 89),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z702,Z4342,Z702,Z702⟩,⟨(R u96 Z1557 96),Z5305,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R Z6736 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,(R Z7242 u89 89),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3434,Z7310,(R u1 Z37 1)⟩,⟨Z747,Z4422,Z747,Z747⟩,⟨(R u96 Z1602 96),Z5422,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u125 Z2335 125),Z6765,(R u125 Z2335 125),(R u125 Z2335 125)⟩⟩,⟨⟨Z276,Z3632,Z7456,Z276⟩,⟨Z1021,Z4722,Z1021,Z1021⟩,⟨Z1826,Z5849,Z1826,Z1826⟩,⟨(R u112 Z2481 112),Z6893,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z3862,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),(R u105 (R u65 Z441 65) 105)⟩,⟨(R Z1199 u119 119),Z5001,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨Z2852,Z7022,Z2852,Z2852⟩⟩,⟨⟨Z593,Z4162,Z593,Z593⟩,⟨(R u32 Z1424 32),Z5196,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2162 u58 58),(R (R (R Z6517 u55 55) u89 89) u119 119),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7140,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R Z7338 u85 85),(R u65 Z127 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4506,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5559,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6795 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z310,Z3665,(R (R (R Z7508 u55 55) u85 85) u119 119),Z310⟩,⟨Z1041,Z4774,Z1041,Z1041⟩,⟨Z1856,Z5962,Z1856,Z1856⟩,⟨Z2628,Z6918,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3884,(R Z7688 u89 89),Z488⟩,⟨(R u96 Z1236 96),Z5069,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2002 u55 55),Z6254,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u122 Z2985 122),Z7054,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4230,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1463,Z5248,Z1463,Z1463⟩,⟨Z2207,Z6584,Z2207,Z2207⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7189,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3517,(R (R Z7384 u55 55) u119 119),Z174⟩,⟨(R (R Z932 u66 66) u114 114),Z4578,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5692,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6820 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z349,Z3758,(R (R Z7553 u55 55) u119 119),Z349⟩,⟨Z1114,Z4854,Z1114,Z1114⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6012,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2672,Z6954,Z2672,Z2672⟩⟩,⟨⟨Z519,Z4030,Z7735,Z519⟩,⟨Z1312,Z5122,Z1312,Z1312⟩,⟨(R u48 Z2038 48),(R (R Z6334 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 Z3044 123),Z7082,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z670,Z4294,Z670,Z670⟩,⟨(R u32 Z1523 32),Z5271,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u123 Z2234 123),(R Z6719 u85 85),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3327,Z7221,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3563,(R (R Z7423 u85 85) u89 89),(R u65 Z231 65)⟩,⟨Z986,Z4646,Z986,Z986⟩,⟨Z1798,Z5759,Z1798,Z1798⟩,⟨(R u48 Z2457 48),Z6850,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z382,Z3827,Z7592,Z382⟩,⟨Z1147,Z4921,Z1147,Z1147⟩,⟨Z1930,Z6102,Z1930,Z1930⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6983 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z550,Z4094,(R (R Z7808 u55 55) u119 119),Z550⟩,⟨Z1368,Z5152,Z1368,Z1368⟩,⟨(R u112 Z2074 112),(R (R Z6434 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 Z3133 125),(R Z7112 u85 85),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z719,Z4358,Z719,Z719⟩,⟨(R u96 Z1561 96),Z5357,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6740,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3388,Z7249,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3445,(R (R Z7316 u55 55) u119 119),(R u1 Z41 1)⟩,⟨Z763,Z4442,Z763,Z763⟩,⟨(R u96 Z1606 96),Z5464,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),Z6770,(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩⟩,⟨⟨Z287,Z3641,(R (R Z7475 u55 55) u119 119),Z287⟩,⟨Z1025,Z4743,Z1025,Z1025⟩,⟨Z1832,Z5871,Z1832,Z1832⟩,⟨(R u112 Z2485 112),Z6901,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z459,Z3868,(R Z7647 u85 85),Z459⟩,⟨(R u32 Z1206 32),Z5045,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1970,(R Z6189 u89 89),Z1970,Z1970⟩,⟨(R Z2865 u55 55),Z7038,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z613,Z4178,Z613,Z613⟩,⟨(R u32 Z1431 32),Z5203,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2167 105),Z6538,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u125 (R u122 Z3190 122) 125),(R (R Z7148 u55 55) u119 119),(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩⟩,⟨⟨⟨Z141,Z3493,(R Z7347 u89 89),Z141⟩,⟨(R u113 (R u65 Z872 65) 113),Z4522,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1651 96),Z5583,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6800,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z328,Z3672,(R (R (R Z7518 u55 55) u89 89) u119 119),Z328⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4799,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1860,Z5970,Z1860,Z1860⟩,⟨Z2648,(R (R Z6928 u55 55) u119 119),Z2648,Z2648⟩⟩,⟨⟨Z495,Z3978,(R (R (R Z7693 u55 55) u89 89) u119 119),Z495⟩,⟨(R u96 Z1244 96),Z5077,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,(R (R Z6278 u55 55) u119 119),Z2016,Z2016⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7058,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z648,Z4246,Z648,Z648⟩,⟨Z1474,Z5257,Z1474,Z1474⟩,⟨(R u123 (R u105 Z2218 105) 123),(R (R Z6614 u55 55) u119 119),(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7196,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3524,(R Z7400 u89 89),Z184⟩,⟨Z941,Z4594,Z941,Z941⟩,⟨(R (R Z1759 u97 97) u114 114),Z5706,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R (R (R Z6825 u55 55) u85 85) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z353,Z3762,(R Z7570 u85 85),Z353⟩,⟨Z1133,Z4875,Z1133,Z1133⟩,⟨Z1901,Z6034,Z1901,Z1901⟩,⟨(R Z2676 u114 114),Z6961,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4046,Z7743,(R (R Z534 u3 3) u9 9)⟩,⟨Z1324,Z5136,Z1324,Z1324⟩,⟨(R u48 Z2045 48),Z6370,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7089,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z678,Z4310,Z678,Z678⟩,⟨(R u32 Z1533 32),Z5284,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z6725,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3335,(R Z7229 u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z247,Z3589,(R Z7428 u85 85),Z247⟩,⟨Z991,Z4670,Z991,Z991⟩,⟨Z1808,Z5784,Z1808,Z1808⟩,⟨(R u48 Z2466 48),Z6858,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z389,Z3831,(R (R Z7601 u55 55) u119 119),Z389⟩,⟨Z1154,Z4929,Z1154,Z1154⟩,⟨Z1943,Z6114,Z1943,Z1943⟩,⟨Z2764,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2764,Z2764⟩⟩,⟨⟨Z560,Z4110,Z560,Z560⟩,⟨(R Z1383 u59 59),Z5163,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u105 Z2113 105),(R Z6461 u85 85),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u125 Z3141 125),(R Z7119 u89 89),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5373,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z6748,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3395,Z7259,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z7283 u55 55) u119 119),(R u65 Z25 65)⟩,⟨Z739,Z4394,Z739,Z739⟩,⟨(R u32 Z1579 32),Z5396,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6753 u89 89),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩⟩,⟨⟨Z263,Z3614,(R Z7438 u89 89),Z263⟩,⟨Z1005,Z4690,Z1005,Z1005⟩,⟨(R Z1815 u97 97),Z5810,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2474 112),Z6884,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z400,Z3839,(R (R Z7619 u55 55) u119 119),Z400⟩,⟨(R Z1173 u55 55),Z4946,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1955,Z6146,Z1955,Z1955⟩,⟨Z2780,Z7001,Z2780,Z2780⟩⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,⟨(R u123 Z1406 123),Z5181,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R (R Z6477 u55 55) u85 85) u119 119),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7128,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩⟩,⟨⟨⟨Z61,Z3455,Z7327,Z61⟩,⟨Z775,Z4462,Z775,Z775⟩,⟨(R u32 Z1633 32),Z5497,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z6779,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3649,Z7495,(R Z295 u66 66)⟩,⟨Z1031,Z4756,Z1031,Z1031⟩,⟨Z1846,Z5930,Z1846,Z1846⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R Z6906 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z475,Z3877,(R (R (R Z7656 u55 55) u85 85) u119 119),Z475⟩,⟨(R u32 Z1216 32),Z5061,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1975,Z6202,Z1975,Z1975⟩,⟨(R Z2887 u119 119),Z7043,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z621,Z4198,Z621,Z621⟩,⟨(R u96 Z1446 96),Z5225,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z6552,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R (R Z3234 u59 59) u61 61),Z7175,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨Z161,Z3501,Z7356,Z161⟩,⟨(R Z904 u17 17),Z4546,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1656 96),Z5658,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2399,Z6808,Z2399,Z2399⟩⟩,⟨⟨Z336,Z3708,(R (R Z7527 u55 55) u119 119),Z336⟩,⟨Z1099,Z4816,Z1099,Z1099⟩,⟨Z1868,Z5992,Z1868,Z1868⟩,⟨Z2659,Z6940,Z2659,Z2659⟩⟩,⟨⟨(R Z506 u66 66),Z3998,(R Z7706 u89 89),(R Z506 u66 66)⟩,⟨(R u57 Z1258 57),Z5098,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R Z2026 u119 119),(R Z6307 u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u123 Z3030 123),(R (R Z7064 u55 55) u119 119),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z654,Z4266,Z654,Z654⟩,⟨(R u125 Z1502 125),Z5262,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u105 Z2226 105),(R (R Z6674 u55 55) u119 119),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3320,Z7205,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3533,(R Z7411 u85 85),(R Z189 u66 66)⟩,⟨Z967,Z4614,Z967,Z967⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u112 Z2432 112),(R Z6834 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z360,Z3800,(R Z7579 u89 89),Z360⟩,⟨Z1140,Z4904,Z1140,Z1140⟩,⟨(R Z1919 u97 97),Z6062,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z6971 u85 85) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z4066,Z7771,Z542⟩,⟨(R u122 Z1349 122),Z5142,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2061 112),(R Z6404 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3078 u58 58),Z7101,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z694,Z4330,Z694,Z694⟩,⟨(R u96 Z1548 96),Z5298,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6733,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,(R Z7238 u89 89),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,Z7302,(R u65 Z31 65)⟩,⟨Z744,Z4410,Z744,Z744⟩,⟨(R u96 Z1599 96),Z5414,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u125 Z2329 125),Z6758,(R u125 Z2329 125),(R u125 Z2329 125)⟩⟩,⟨⟨(R Z269 u5 5),Z3618,Z7447,(R Z269 u5 5)⟩,⟨Z1017,Z4710,Z1017,Z1017⟩,⟨Z1820,Z5834,Z1820,Z1820⟩,⟨(R u112 Z2478 112),(R Z6890 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z405,Z3859,(R (R Z7635 u85 85) u89 89),Z405⟩,⟨(R (R Z1196 u85 85) u119 119),Z4981,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1959,(R (R Z6153 u55 55) u119 119),Z1959,Z1959⟩,⟨(R Z2785 u114 114),Z7010,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,⟨(R u32 Z1418 32),Z5186,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2157 u41 41) u58 58),(R Z6494 u89 89),(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨Z3158,(R (R Z7133 u55 55) u119 119),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R Z7334 u85 85),(R u65 Z118 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4482,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5537,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R (R Z6789 u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z300,Z3660,(R Z7503 u85 85),Z300⟩,⟨Z1038,Z4768,Z1038,Z1038⟩,⟨Z1852,Z5956,Z1852,Z1852⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6911,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R Z481 u9 9),Z3881,(R Z7673 u85 85),(R Z481 u9 9)⟩,⟨(R u96 Z1229 96),Z5066,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,(R (R Z6218 u55 55) u119 119),Z1981,Z1981⟩,⟨Z2892,Z7048,Z2892,Z2892⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4214,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5236,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2182 122),Z6572,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3264,Z7180,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3510,Z7365,(R Z165 u3 3)⟩,⟨(R (R Z908 u17 17) u50 50),Z4566,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1723,Z5679,Z1723,Z1723⟩,⟨(R u48 Z2404 48),(R (R Z6814 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z346,Z3719,Z7541,Z346⟩,⟨Z1103,Z4838,Z1103,Z1103⟩,⟨Z1873,Z6006,Z1873,Z1873⟩,⟨Z2663,Z6949,Z2663,Z2663⟩⟩,⟨⟨(R Z511 u66 66),Z4014,(R (R (R Z7719 u55 55) u89 89) u119 119),(R Z511 u66 66)⟩,⟨Z1307,Z5107,Z1307,Z1307⟩,⟨Z2030,Z6328,Z2030,Z2030⟩,⟨(R u123 Z3035 123),Z7073,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z667,Z4282,Z667,Z667⟩,⟨(R u32 Z1520 32),Z5266,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2230 105),Z6715,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3324,(R (R Z7211 u55 55) u119 119),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3559,Z7417,(R u65 Z221 65)⟩,⟨Z983,Z4634,Z983,Z983⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5749,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6842,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z378,Z3817,Z7588,Z378⟩,⟨(R Z1144 u85 85),Z4912,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2749,(R Z6977 u85 85),Z2749,Z2749⟩⟩,⟨⟨Z546,Z4082,(R (R Z7787 u55 55) u119 119),Z546⟩,⟨(R Z1354 u89 89),Z5146,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2070 112),Z6412,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3087 123),(R Z7108 u85 85),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z703,Z4346,Z703,Z703⟩,⟨(R u96 Z1558 96),Z5306,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R Z6737 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3375,(R Z7243 u89 89),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3436,Z7311,(R u1 Z38 1)⟩,⟨Z748,Z4430,Z748,Z748⟩,⟨(R u96 Z1603 96),Z5453,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2337 125),Z6766,(R u125 Z2337 125),(R u125 Z2337 125)⟩⟩,⟨⟨Z281,Z3633,(R (R Z7457 u55 55) u119 119),Z281⟩,⟨Z1022,Z4730,Z1022,Z1022⟩,⟨Z1827,Z5859,Z1827,Z1827⟩,⟨(R u112 Z2482 112),Z6895,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3863,(R Z7643 u85 85),(R u65 Z443 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5007,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1966,Z6178,Z1966,Z1966⟩,⟨Z2853,(R (R Z7023 u55 55) u119 119),Z2853,Z2853⟩⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,⟨(R u32 Z1425 32),Z5197,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2164 105),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3182 u61 61),(R (R Z7141 u55 55) u119 119),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R (R (R Z7339 u55 55) u85 85) u119 119),(R u65 Z128 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4510,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5562,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z6796,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z320,Z3666,(R Z7512 u89 89),Z320⟩,⟨Z1044,Z4775,Z1044,Z1044⟩,⟨Z1857,Z5963,Z1857,Z1857⟩,⟨Z2645,Z6919,Z2645,Z2645⟩⟩,⟨⟨Z489,Z3885,(R Z7689 u89 89),Z489⟩,⟨(R u96 Z1238 96),Z5070,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z6271,Z2007,Z2007⟩,⟨(R u122 Z2988 122),Z7055,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z645,Z4234,Z645,Z645⟩,⟨Z1466,Z5249,Z1466,Z1466⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6586 u55 55) u119 119),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7192,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z175,Z3519,(R (R Z7388 u55 55) u119 119),Z175⟩,⟨(R (R Z933 u66 66) u114 114),Z4582,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5697,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6821 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z350,Z3759,(R (R Z7557 u55 55) u119 119),Z350⟩,⟨Z1115,Z4860,Z1115,Z1115⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6014 u55 55) u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2673,(R (R Z6955 u55 55) u119 119),Z2673,Z2673⟩⟩,⟨⟨Z522,Z4034,Z7736,Z522⟩,⟨Z1313,Z5127,Z1313,Z1313⟩,⟨(R u48 Z2039 48),Z6352,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z7083 u85 85),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z671,Z4298,Z671,Z671⟩,⟨(R u32 Z1530 32),Z5272,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u123 Z2235 123),(R Z6720 u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3328,(R (R Z7223 u55 55) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3564,(R Z7424 u85 85),(R u65 Z233 65)⟩,⟨Z988,Z4650,Z988,Z988⟩,⟨Z1799,Z5760,Z1799,Z1799⟩,⟨(R u48 Z2458 48),Z6851,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z383,Z3828,(R (R Z7593 u55 55) u119 119),Z383⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨Z1931,Z6104,Z1931,Z1931⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6984 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z556,Z4098,(R (R Z7833 u55 55) u119 119),Z556⟩,⟨Z1371,Z5154,Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R (R Z6449 u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 Z3134 125),(R Z7113 u85 85),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z720,Z4362,Z720,Z720⟩,⟨Z1570,Z5361,Z1570,Z1570⟩,⟨(R u112 Z2279 112),Z6742,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3392,Z7251,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3446,Z7322,(R u1 Z42 1)⟩,⟨Z767,Z4446,Z767,Z767⟩,⟨(R u96 Z1607 96),Z5470,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2341 125),Z6771,(R u125 Z2341 125),(R u125 Z2341 125)⟩⟩,⟨⟨Z288,Z3642,(R (R Z7479 u55 55) u119 119),Z288⟩,⟨Z1027,Z4744,Z1027,Z1027⟩,⟨Z1834,Z5875,Z1834,Z1834⟩,⟨(R u112 Z2487 112),Z6902,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z470,Z3873,(R (R (R Z7648 u55 55) u85 85) u119 119),Z470⟩,⟨(R u32 Z1209 32),Z5053,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,(R Z6191 u89 89),Z1971,Z1971⟩,⟨Z2866,Z7039,Z2866,Z2866⟩⟩,⟨⟨Z614,Z4182,Z614,Z614⟩,⟨(R u32 Z1432 32),Z5211,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6540,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R u125 (R u122 Z3191 122) 125),Z7158,(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩⟩,⟨⟨⟨Z152,Z3495,(R Z7348 u89 89),Z152⟩,⟨Z883,Z4530,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5597,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z6801,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z330,Z3675,Z7522,Z330⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4802,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨(R (R Z2649 u50 50) u51 51),Z6932,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z497,Z3982,(R Z7697 u89 89),Z497⟩,⟨(R u96 Z1245 96),Z5083,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R (R Z6280 u55 55) u119 119),Z2018,Z2018⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7059,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z650,Z4250,Z650,Z650⟩,⟨Z1477,Z5258,Z1477,Z1477⟩,⟨(R u105 Z2219 105),(R (R Z6616 u55 55) u119 119),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7198 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3525,Z7401,Z185⟩,⟨(R (R Z957 u3 3) u17 17),Z4598,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5707,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6829 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z354,Z3763,(R Z7572 u85 85),Z354⟩,⟨Z1134,Z4876,Z1134,Z1134⟩,⟨Z1905,Z6035,Z1905,Z1905⟩,⟨(R Z2677 u114 114),Z6962,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4050,(R (R Z7744 u55 55) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨(R u48 Z2047 48),Z6380,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7090,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z679,Z4314,Z679,Z679⟩,⟨(R u32 Z1534 32),Z5285,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6726,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R Z7230 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z258,Z3591,(R Z7429 u85 85),Z258⟩,⟨Z992,Z4674,Z992,Z992⟩,⟨Z1809,Z5785,Z1809,Z1809⟩,⟨(R u48 Z2467 48),(R (R Z6859 u55 55) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z391,Z3832,Z7606,Z391⟩,⟨Z1159,Z4931,Z1159,Z1159⟩,⟨Z1950,(R Z6122 u85 85),Z1950,Z1950⟩,⟨Z2770,Z6992,Z2770,Z2770⟩⟩,⟨⟨Z561,Z4114,Z561,Z561⟩,⟨(R u123 Z1395 123),Z5164,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u105 Z2116 105),(R Z6462 u85 85),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u125 Z3145 125),(R Z7120 u89 89),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z735,Z4378,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5380,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6749,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3397,Z7260,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3424,Z7293,(R u65 Z26 65)⟩,⟨Z740,Z4398,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5402,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2319 u61 61),Z6754,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨Z265,Z3615,(R Z7439 u89 89),Z265⟩,⟨Z1014,Z4694,Z1014,Z1014⟩,⟨(R Z1817 u97 97),Z5813,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2475 112),Z6885,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z401,Z3841,(R (R Z7623 u55 55) u119 119),Z401⟩,⟨Z1180,Z4950,Z1180,Z1180⟩,⟨Z1956,Z6148,Z1956,Z1956⟩,⟨(R Z2781 u114 114),Z7003,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z567,Z4138,Z567,Z567⟩,⟨(R Z1407 u89 89),Z5183,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2136,(R (R (R Z6478 u55 55) u85 85) u119 119),Z2136,Z2136⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7129,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R (R Z7328 u55 55) u119 119),(R u65 Z115 65)⟩,⟨Z777,Z4466,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5505,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),Z6783,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3651,Z7496,(R Z296 u66 66)⟩,⟨Z1034,Z4757,Z1034,Z1034⟩,⟨Z1847,Z5934,Z1847,Z1847⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6907,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z476,Z3878,(R Z7661 u85 85),Z476⟩,⟨(R u32 Z1218 32),Z5062,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1976,Z6204,Z1976,Z1976⟩,⟨(R Z2888 u119 119),Z7044,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z622,Z4202,Z622,Z622⟩,⟨(R u96 Z1450 96),Z5227,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2176 122),(R (R Z6553 u55 55) u119 119),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7176 u85 85),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3503,(R (R Z7358 u55 55) u119 119),(R Z162 u3 3)⟩,⟨(R (R Z905 u17 17) u50 50),Z4550,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5659,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,Z6809,Z2401,Z2401⟩⟩,⟨⟨Z343,Z3710,Z7533,Z343⟩,⟨Z1100,Z4817,Z1100,Z1100⟩,⟨Z1869,Z5994,Z1869,Z1869⟩,⟨Z2660,Z6941,Z2660,Z2660⟩⟩,⟨⟨(R Z507 u66 66),Z4002,(R Z7707 u89 89),(R Z507 u66 66)⟩,⟨(R u57 Z1261 57),Z5100,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R Z2027 u119 119),Z6310,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u123 Z3031 123),Z7068,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z659,Z4270,Z659,Z659⟩,⟨(R u125 Z1508 125),Z5263,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u123 (R u105 Z2227 105) 123),(R (R Z6676 u55 55) u119 119),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨Z3321,Z7206,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3538,(R Z7412 u89 89),(R Z190 u66 66)⟩,⟨Z968,Z4618,Z968,Z968⟩,⟨Z1770,Z5744,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z365,Z3810,(R Z7580 u89 89),Z365⟩,⟨Z1141,Z4909,Z1141,Z1141⟩,⟨(R Z1920 u97 97),Z6070,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6972 u85 85),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z543,Z4070,(R (R Z7772 u55 55) u119 119),Z543⟩,⟨(R u122 Z1351 122),Z5143,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u112 Z2064 112),Z6409,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7102,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z695,Z4334,Z695,Z695⟩,⟨(R u96 Z1549 96),Z5303,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6734,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,(R Z7239 u89 89),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3432,(R (R Z7303 u55 55) u119 119),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z745,Z4414,Z745,Z745⟩,⟨(R u96 Z1600 96),Z5416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2332 105),Z6759,(R u105 Z2332 105),(R u105 Z2332 105)⟩⟩,⟨⟨(R Z270 u5 5),Z3619,(R (R Z7449 u55 55) u119 119),(R Z270 u5 5)⟩,⟨Z1018,Z4714,Z1018,Z1018⟩,⟨Z1821,Z5841,Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z6891,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R (R Z7637 u85 85) u89 89),(R u65 Z434 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4991,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1960,(R (R Z6154 u55 55) u119 119),Z1960,Z1960⟩,⟨(R Z2786 u114 114),Z7011,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,⟨(R u32 Z1419 32),Z5189,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6510 u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7137,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R Z7335 u85 85),(R u65 Z125 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4490,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5543,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6793,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z308,Z3661,(R Z7504 u85 85),Z308⟩,⟨Z1039,Z4769,Z1039,Z1039⟩,⟨Z1853,Z5958,Z1853,Z1853⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6912,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R Z483 u9 9),Z3882,(R (R (R Z7674 u55 55) u85 85) u119 119),(R Z483 u9 9)⟩,⟨(R u96 Z1232 96),Z5067,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,(R (R Z6220 u55 55) u119 119),Z1988,Z1988⟩,⟨(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R (R Z7049 u55 55) u119 119),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4218,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5242,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7184 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z172,Z3512,(R (R Z7366 u55 55) u119 119),Z172⟩,⟨Z920,Z4570,Z920,Z920⟩,⟨(R (R Z1733 u33 33) u50 50),Z5681,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z347,Z3735,(R (R Z7542 u55 55) u119 119),Z347⟩,⟨Z1104,Z4842,Z1104,Z1104⟩,⟨(R (R Z1893 u5 5) u33 33),Z6007,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2664,Z6950,Z2664,Z2664⟩⟩,⟨⟨Z512,Z4018,(R (R (R Z7723 u55 55) u89 89) u119 119),Z512⟩,⟨Z1309,Z5113,Z1309,Z1309⟩,⟨(R u48 Z2032 48),Z6330,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3042 123),Z7076,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z668,Z4286,Z668,Z668⟩,⟨(R u32 Z1521 32),Z5267,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u123 (R u105 Z2231 105) 123),Z6717,(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨Z3325,Z7217,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3560,Z7418,(R u65 Z225 65)⟩,⟨Z984,Z4638,Z984,Z984⟩,⟨Z1796,Z5757,Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R (R Z6844 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z379,Z3823,Z7589,Z379⟩,⟨(R Z1145 u85 85),Z4915,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨Z2750,(R (R (R Z6978 u55 55) u85 85) u119 119),Z2750,Z2750⟩⟩,⟨⟨Z547,Z4086,Z7803,Z547⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z6418,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z3092 122),(R Z7109 u85 85),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z706,Z4350,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5309,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6738,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3378,(R (R (R Z7244 u55 55) u89 89) u119 119),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3437,Z7312,(R u1 Z39 1)⟩,⟨Z749,Z4434,Z749,Z749⟩,⟨(R u96 Z1604 96),Z5455,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6767 u85 85),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩⟩,⟨⟨Z282,Z3635,(R (R Z7464 u55 55) u119 119),Z282⟩,⟨Z1023,Z4734,Z1023,Z1023⟩,⟨Z1828,Z5865,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6896,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3864,(R Z7644 u85 85),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1201,Z5028,Z1201,Z1201⟩,⟨Z1968,Z6180,Z1968,Z1968⟩,⟨(R Z2862 u55 55),(R (R Z7027 u55 55) u119 119),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z605,Z4170,Z605,Z605⟩,⟨(R u32 Z1426 32),Z5201,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6534,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R Z3184 u58 58),Z7146,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R Z7343 u89 89),(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4514,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5563,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),Z6797,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3668,(R Z7513 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4777,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1858,Z5964,Z1858,Z1858⟩,⟨Z2646,(R Z6920 u85 85),Z2646,Z2646⟩⟩,⟨⟨Z491,Z3886,(R Z7691 u89 89),Z491⟩,⟨(R u96 Z1241 96),Z5071,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6272,Z2010,Z2010⟩,⟨(R u122 Z2991 122),(R Z7056 u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z646,Z4238,Z646,Z646⟩,⟨Z1471,Z5250,Z1471,Z1471⟩,⟨(R Z2214 u59 59),Z6606,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7193,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z176,Z3521,Z7398,Z176⟩,⟨(R (R Z934 u66 66) u114 114),Z4586,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5701,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z6823 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z351,Z3760,(R Z7568 u85 85),Z351⟩,⟨Z1116,Z4865,Z1116,Z1116⟩,⟨Z1899,(R (R Z6015 u55 55) u119 119),Z1899,Z1899⟩,⟨Z2674,(R Z6959 u85 85),Z2674,Z2674⟩⟩,⟨⟨Z531,Z4038,(R (R Z7737 u55 55) u119 119),Z531⟩,⟨Z1315,Z5132,Z1315,Z1315⟩,⟨(R u48 Z2041 48),(R Z6354 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7085,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z676,Z4302,Z676,Z676⟩,⟨(R u32 Z1531 32),Z5277,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6721,Z2242,Z2242⟩,⟨Z3331,(R (R Z7227 u85 85) u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3566,(R Z7425 u85 85),(R u65 Z238 65)⟩,⟨Z989,Z4662,Z989,Z989⟩,⟨Z1800,Z5777,Z1800,Z1800⟩,⟨(R u48 Z2461 48),(R (R Z6852 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z385,Z3829,Z7599,Z385⟩,⟨Z1149,Z4926,Z1149,Z1149⟩,⟨Z1934,Z6108,Z1934,Z1934⟩,⟨(R Z2758 u53 53),(R Z6986 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z557,Z4102,Z557,Z557⟩,⟨Z1374,Z5158,Z1374,Z1374⟩,⟨Z2079,(R (R Z6451 u85 85) u89 89),Z2079,Z2079⟩,⟨(R u125 Z3135 125),(R (R (R Z7114 u55 55) u85 85) u119 119),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z721,Z4366,Z721,Z721⟩,⟨Z1572,Z5362,Z1572,Z1572⟩,⟨(R u112 Z2280 112),Z6743,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3393,(R (R Z7253 u55 55) u119 119),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3447,Z7323,(R u1 Z43 1)⟩,⟨Z772,Z4450,Z772,Z772⟩,⟨(R u96 Z1608 96),Z5471,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z6773,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z289,Z3644,Z7491,Z289⟩,⟨Z1028,Z4745,Z1028,Z1028⟩,⟨Z1837,Z5887,Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6903,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z471,Z3874,(R Z7652 u85 85),Z471⟩,⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,(R Z6192 u89 89),Z1972,Z1972⟩,⟨Z2878,Z7040,Z2878,Z2878⟩⟩,⟨⟨Z616,Z4186,Z616,Z616⟩,⟨(R u96 Z1440 96),Z5213,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2169 105),Z6548,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u125 Z3193 125),(R (R Z7159 u55 55) u119 119),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨Z158,Z3496,(R (R (R Z7349 u55 55) u89 89) u119 119),Z158⟩,⟨Z894,Z4534,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5603,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R (R Z6802 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z331,Z3677,Z7523,Z331⟩,⟨Z1095,Z4804,Z1095,Z1095⟩,⟨Z1865,(R Z5985 u89 89),Z1865,Z1865⟩,⟨(R (R Z2650 u50 50) u51 51),Z6933,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z498,Z3986,(R Z7699 u89 89),Z498⟩,⟨(R u96 Z1247 96),Z5091,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z6294,Z2021,Z2021⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7060,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z651,Z4254,Z651,Z651⟩,⟨Z1483,Z5259,Z1483,Z1483⟩,⟨(R u123 Z2223 123),Z6656,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3317,Z7202,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z186,Z3527,Z7402,Z186⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4602,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5720,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R Z6830 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z356,Z3764,(R Z7573 u85 85),Z356⟩,⟨Z1137,Z4888,Z1137,Z1137⟩,⟨Z1906,Z6040,Z1906,Z1906⟩,⟨(R Z2678 u114 114),Z6963,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4054,Z7754,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1330 u58 58),Z5138,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2048 48),Z6384,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R (R Z7091 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z680,Z4318,Z680,Z680⟩,⟨(R u32 Z1535 32),Z5286,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),(R (R Z6727 u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3338,(R Z7232 u85 85),Z3338,Z3338⟩⟩⟩,⟨⟨⟨Z260,Z3595,(R (R (R Z7430 u55 55) u85 85) u119 119),Z260⟩,⟨Z993,Z4678,Z993,Z993⟩,⟨(R Z1812 u97 97),Z5786,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),Z6869,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z392,Z3833,Z7607,Z392⟩,⟨Z1160,Z4932,Z1160,Z1160⟩,⟨Z1951,(R Z6126 u89 89),Z1951,Z1951⟩,⟨Z2774,Z6993,Z2774,Z2774⟩⟩,⟨⟨Z562,Z4118,Z562,Z562⟩,⟨(R u123 Z1396 123),Z5170,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6463 u85 85),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u125 Z3147 125),(R Z7122 u89 89),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z736,Z4382,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5381,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6750,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3399,(R (R Z7261 u55 55) u119 119),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35794 ok35794)
