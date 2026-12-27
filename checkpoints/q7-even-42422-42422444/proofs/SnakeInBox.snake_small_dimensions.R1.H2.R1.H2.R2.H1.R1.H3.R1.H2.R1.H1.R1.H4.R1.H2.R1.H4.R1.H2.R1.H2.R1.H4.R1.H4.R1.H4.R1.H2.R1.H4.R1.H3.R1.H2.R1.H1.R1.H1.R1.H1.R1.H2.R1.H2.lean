import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s21354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7453124191697502322696) (lf 57349) (lf 57349)) (node (lf 1378133375302656018) (lf 945864778902454298) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 1990891) (lf 3277175)) (node (node (lf 774704907479523466) (lf 9224470989938833129480) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107771) (lf 115454224400434) (lf 8389107771) (lf 8389107771)) (lf 16846315731) (lf 900814494413422636)) (node (node (lf 10330428900450345598984) (lf 675618012786769934) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 117661570228418) (lf 9003083073541012045894) (lf 117661570228418) (lf 117661570228418)) (lf 69827243728991) (lf 7526983234382605828120)) (node (node (lf 161631296618502) (lf 7305649325995941199894) (lf 161631296618502) (lf 161631296618502)) (lf 1531287650886656068) (lf 3506477) (lf 6862972508620426952734))) (node (node (node (lf 1006706695) (lf 74774038659080) (lf 1006706695) (lf 1006706695)) (node (lf 3691405335) (lf 1126034055449444378) (lf 3691405335) (lf 3691405335)) (lf 16644964552) (lf 3539325)) (node (node (lf 96217938927759) (lf 9224047653772882788364) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564735) (lf 1108000964973576242) (lf 1564735) (lf 1564735)) (lf 69827109511255) (lf 981883685752750132)) (node (node (lf 85232590957988797898440714) (lf 7748371179367729233934) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8634058124478159274122) (lf 9224471026222716846154) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260675) (lf 8855193843688383250456)) (node (node (lf 3959808045) (lf 909809593067536406) (lf 3959808045) (lf 3959808045)) (lf 118211661586583) (lf 3547567) (lf 9150512894450206359592))) (node (node (node (lf 110511187435657) (lf 1071931485487251464) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639543) (lf 1098968476817063972) (lf 8120639543) (lf 8120639543)) (lf 68726792233005) (lf 918823944382414872)) (node (node (lf 97316511015049) (lf 9002749775282748817420) (lf 97316511015049) (lf 97316511015049)) (node (lf 17114325167) (lf 1126008766681628740) (lf 17114325167) (lf 17114325167)) (lf 13872528070710259286072) (lf 1135009371618508858)) (node (node (lf 86441664369572614550798358) (lf 1071934784022282254) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 61028197556239) (lf 3293455) (lf 7600878297068635340824)) (node (node (lf 103365905588364) (lf 1125982378402873366) (lf 103365905588364) (lf 103365905588364)) (lf 52232909905995) (lf 3539279) (lf 8657453082))) (node (node (node (lf 614411) (lf 7748542312855034740744) (lf 614411) (lf 614411)) (node (lf 4228341811) (lf 945846088949710884) (lf 4228341811) (lf 4228341811)) (lf 1144046262788374702) (lf 1144003926019784732)) (node (node (lf 14228553884) (lf 1107962482066489356) (lf 14228553884) (lf 14228553884)) (node (lf 42336097181701) (lf 1099009158747635780) (lf 42336097181701) (lf 42336097181701)) (lf 9372081034555501134042) (lf 1117012565295038554)) (node (node (lf 3020234789) (lf 1125977980356362254) (lf 3020234789) (lf 3020234789)) (lf 7583965201) (lf 3522845) (lf 8043744270026546003992)) (node (node (lf 7583703087) (lf 111055640870938) (lf 7583703087) (lf 7583703087)) (lf 1745101) (lf 3473761) (lf 5534653800828964536328)))) (node (node (node (node (lf 155655) (lf 9076437670186895654920) (lf 155655) (lf 155655)) (node (lf 11363464596172608782372) (lf 1098989367538040858) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1990819) (lf 3449251)) (node (node (lf 918828892453732493) (lf 639588117464072204) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094009373) (lf 135247849619506) (lf 4094009373) (lf 4094009373)) (lf 8121131093) (lf 981879287706239020)) (node (node (lf 101165338640520) (lf 8781325797102559870990) (lf 101165338640520) (lf 101165338640520)) (node (lf 13490512009) (lf 945866979670638666) (lf 13490512009) (lf 13490512009)) (lf 140204578824383) (lf 8043492068447412797464)) (node (node (lf 3288670245) (lf 8781388851895389683734) (lf 3288670245) (lf 3288670245)) (lf 2007253) (lf 3309875) (lf 9150368779262130241576))) (node (node (node (lf 1543626759) (lf 738665109035188232) (lf 1543626759) (lf 1543626759)) (node (lf 65425170161687) (lf 909817289648783396) (lf 65425170161687) (lf 65425170161687)) (lf 16846282987) (lf 3506559)) (node (node (lf 783713206245908618) (lf 945832893064888332) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228309039) (lf 135247849947186) (lf 4228309039) (lf 4228309039)) (lf 1684412239320891446) (lf 900819991971561526)) (node (node (lf 1279055281669775386) (lf 9076536752677232869390) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 42336231399437) (lf 1108000964973789266) (lf 42336231399437) (lf 42336231399437)) (lf 3326211) (lf 7379481339386699038744)) (node (node (lf 163831125229578) (lf 1098960780235669526) (lf 163831125229578) (lf 163831125229578)) (lf 118211594469526) (lf 3260743) (lf 6863008546213539004462))) (node (node (node (lf 109962438246537) (lf 891787497708224520) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 7748524313849688014884) (lf 12416639157) (lf 12416639157)) (lf 1648386740367253550) (lf 783715955829489692)) (node (node (lf 1812127763) (lf 909804095509250060) (lf 1812127763) (lf 1812127763)) (node (lf 1564861) (lf 1098989367538040900) (lf 1564861) (lf 1564861)) (lf 136905708437688) (lf 981896879892283468)) (node (node (lf 10671538318) (lf 7453376396575170412558) (lf 10671538318) (lf 10671538318)) (lf 131405532717255) (lf 3277079) (lf 9150404799263056248856)) (node (node (lf 516143) (lf 9224480004834669281302) (lf 516143) (lf 516143)) (lf 67626072694811) (lf 3293523) (lf 909817293339967524))) (node (node (node (lf 1155085) (lf 9076707886164538376200) (lf 1155085) (lf 1155085)) (node (lf 8254873651) (lf 1071946878650515492) (lf 8254873651) (lf 8254873651)) (lf 1974385) (lf 918823944785068062)) (node (node (lf 47832447049751) (lf 7748542315054057996300) (lf 47832447049751) (lf 47832447049751)) (node (lf 5704884293) (lf 1126034055449444420) (lf 5704884293) (lf 5704884293)) (lf 9298289549712696230074) (lf 1135039058432458864)) (node (node (lf 3020201989) (lf 9224480000436622770190) (lf 3020201989) (lf 3020201989)) (lf 1522266157712302098) (lf 3211559) (lf 6198817663272125448220)) (node (node (lf 11879702701) (lf 134148203626522) (lf 11879702701) (lf 11879702701)) (lf 1679517) (lf 3211631) (lf 630578719186059272)))) (node (node (node (node (lf 1597579) (lf 675614715459846152) (lf 1597579) (lf 1597579)) (node (lf 12685058213) (lf 130849266565146) (lf 12685058213) (lf 12685058213)) (lf 892965) (lf 3309947)) (node (node (lf 43433863553039) (lf 9002650696090946486284) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107373) (lf 945866977925742642) (lf 12685107373) (lf 12685107373)) (lf 68727329169461) (lf 1144008874291871788)) (node (node (lf 50029725442059) (lf 78069889187854) (lf 50029725442059) (lf 50029725442059)) (node (lf 1486230763086635018) (lf 9224317903835385970762) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140204243271870) (lf 9371657641756916432920)) (node (node (lf 97318121808009) (lf 82467935895574) (lf 97318121808009) (lf 97318121808009)) (lf 65427317907539) (lf 3391803) (lf 7896017203845363302440))) (node (node (node (lf 4764917767) (lf 738665112927502344) (lf 4764917767) (lf 4764917767)) (node (lf 135802505322647) (lf 1098968476816916516) (lf 135802505322647) (lf 135802505322647)) (lf 7584194637) (lf 837759150552727568)) (node (node (lf 927837191354310794) (lf 1125976880844062732) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819325111) (lf 1126034055449444402) (lf 12819325111) (lf 12819325111)) (lf 140204310421719) (lf 1135007172595253302)) (node (node (lf 1286285) (lf 945833992576712718) (lf 1286285) (lf 1286285)) (node (lf 12249124497688531386380) (lf 1099009158747635820) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3482023) (lf 8043564126041450856472)) (node (node (lf 7315234829) (lf 9002902903167637831702) (lf 7315234829) (lf 7315234829)) (lf 5973401685) (lf 3244363) (lf 9371783754641110941742))) (node (node (node (lf 1812045835) (lf 1071931485487398920) (lf 1812045835) (lf 1812045835)) (node (lf 12416622745) (lf 9076689887159191650340) (lf 12416622745) (lf 12416622745)) (lf 140203907735787) (lf 900809546141335580)) (node (node (lf 5570256915) (lf 1107962482066341900) (lf 5570256915) (lf 5570256915)) (node (lf 1548465) (lf 1071972167417741380) (lf 1548465) (lf 1548465)) (lf 68727731871803) (lf 1144026466477916236)) (node (node (lf 270367) (lf 9076707889463073259534) (lf 270367) (lf 270367)) (lf 113813011087502) (lf 3244315) (lf 7600896311467144855576)) (node (node (lf 7449468943) (lf 909817289648668698) (lf 7449468943) (lf 7449468943)) (lf 16846119123) (lf 3424597) (lf 134149076582450))) (node (node (node (lf 42334217674757) (lf 9224317867551502254088) (lf 42334217674757) (lf 42334217674757)) (node (lf 12752224443) (lf 9003083054849314373668) (lf 12752224443) (lf 12752224443)) (lf 13577380161132188794928) (lf 810740302842593320)) (node (node (lf 100615985504407) (lf 9002956940865608237068) (lf 100615985504407) (lf 100615985504407)) (node (lf 11953868503918762827780) (lf 9002920943954426413126) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 14020102025499227619388) (lf 5829873772398985314328)) (node (node (lf 94569275629730) (lf 945838390623027222) (lf 94569275629730) (lf 94569275629730)) (lf 1089988771796639938) (lf 3326247) (lf 6420223629252828135454)) (node (node (lf 11879686313) (lf 111055641018394) (lf 11879686313) (lf 11879686313)) (lf 6376087631) (lf 3342703) (lf 9076428662987640897544)))) (node (node (node (node (lf 4630585349) (lf 738665108095582216) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1099009158747635738) (lf 1499191) (lf 1499191)) (lf 16712081609) (lf 3416479)) (node (node (lf 81605370723237347941498886) (lf 675616914483101708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16980091061) (lf 1107996566926999602) (lf 16980091061) (lf 16980091061)) (lf 1135043461982863540) (lf 981880387217866798)) (node (node (lf 50031738740763) (lf 738668407570071566) (lf 50031738740763) (lf 50031738740763)) (node (lf 8634058124478226456770) (lf 1126010965705195594) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1056881) (lf 7600815246673852039192)) (node (node (lf 11342749833) (lf 1071939182068645910) (lf 11342749833) (lf 11342749833)) (lf 65427317907479) (lf 3440961) (lf 9150404808059149271080))) (node (node (node (lf 22541129293829) (lf 9224110701968642834440) (lf 22541129293829) (lf 22541129293829)) (node (lf 135252682399894) (lf 909817289648930852) (lf 135252682399894) (lf 135252682399894)) (lf 62129722466349) (lf 734173610880778264)) (node (node (lf 44531361898505) (lf 7453223273088327909388) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292335) (lf 108858899480644) (lf 12819292335) (lf 12819292335)) (lf 1117028513516011702) (lf 981886984287633466)) (node (node (lf 34636696870927) (lf 891790796243107854) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535523139655) (lf 1126035154961088620) (lf 44535523139655) (lf 44535523139655)) (lf 3244301) (lf 7600869289869380583448)) (node (node (lf 103915460010125) (lf 9224281846451064619030) (lf 103915460010125) (lf 103915460010125)) (lf 8120901717) (lf 3391821) (lf 9371783759039157452854))) (node (node (node (lf 122891) (lf 7453376393276635529224) (lf 122891) (lf 122891)) (node (lf 16711622809) (lf 8781559996377811468324) (lf 16711622809) (lf 16711622809)) (lf 140203773485263) (lf 981874339434151964)) (node (node (lf 14295670941) (lf 945832893065232396) (lf 14295670941) (lf 14295670941)) (node (lf 1663171) (lf 130849266565188) (lf 1663171) (lf 1663171)) (lf 1702428837122097210) (lf 1135023665269669972)) (node (node (lf 1351843) (lf 9076743918260092289038) (lf 1351843) (lf 1351843)) (lf 5436465225) (lf 3391773) (lf 8043708241229526974488)) (node (node (lf 130853696299150) (lf 1107975676205760538) (lf 130853696299150) (lf 130853696299150)) (lf 1794261) (lf 3318163) (lf 8657928260))) (node (node (node (lf 86321394720907) (lf 1125974681821478920) (lf 86321394720907) (lf 86321394720907)) (node (lf 1548349) (lf 9224471005331995918372) (lf 1548349) (lf 1548349)) (lf 16846332147) (lf 1134999476013858856)) (node (node (lf 100066162573463) (lf 1125976880844734476) (lf 100066162573463) (lf 100066162573463)) (node (lf 1468220762757849094) (lf 9002956972751445442630) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 139105067245757) (lf 6641539518842936737816)) (node (node (lf 3154452487) (lf 1107967979624284182) (lf 3154452487) (lf 3154452487)) (lf 64327135158341) (lf 3260715) (lf 7822176178857304195102)) (node (node (lf 16174686377) (lf 134148203773978) (lf 16174686377) (lf 16174686377)) (lf 8523604047) (lf 3482023) (lf 6051171642093026263048))))) (node (node (node (node (node (lf 90117) (lf 639585921125171208) (lf 90117) (lf 90117)) (node (lf 1378133375436873746) (lf 1098987168514752538) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1925315) (lf 3342711)) (node (node (lf 918820095555379338) (lf 5534662810227242549260) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094074925) (lf 7248314418) (lf 4094074925) (lf 4094074925)) (lf 2007157) (lf 918828892922937388)) (node (node (lf 10330573028833030774792) (lf 675618013994729486) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1646665) (lf 9224444002425929318470) (lf 1646665) (lf 1646665)) (lf 115457138711704186634616894) (lf 7600770210677578252312)) (node (node (lf 161631833489414) (lf 7453223278585886048278) (lf 161631833489414) (lf 161631833489414)) (lf 16443416787) (lf 3195187) (lf 6863008537417445982238))) (node (node (node (lf 1543577607) (lf 1098953083653931016) (lf 1543577607) (lf 1543577607)) (node (lf 7986405427) (lf 1126035154961088538) (lf 7986405427) (lf 7986405427)) (lf 16644964520) (lf 3359103)) (node (node (lf 113810124972175) (lf 738667307118837772) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341815) (lf 1126015363751493682) (lf 4228341815) (lf 4228341815)) (lf 69827109511223) (lf 1080962877555081268)) (node (node (lf 85232590957989897410068490) (lf 738668411462385678) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1679437) (lf 9224480033421971603530) (lf 1679437) (lf 1679437)) (lf 3285391) (lf 9150341748868272947224)) (node (node (lf 163831125229612) (lf 945838390623371286) (lf 163831125229612) (lf 163831125229612)) (lf 135804116164759) (lf 3293509) (lf 7896161319033439420456))) (node (node (node (lf 110512261243017) (lf 1098953083654127624) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 1107975676206022692) (lf 3825639465) (lf 3825639465)) (lf 1957999) (lf 734173611149213724)) (node (node (lf 97316510998665) (lf 9076536751577721241612) (lf 97316510998665) (lf 97316510998665)) (node (lf 17114325151) (lf 945866977925742660) (lf 17114325151) (lf 17114325151)) (lf 13872528070710125068344) (lf 1144016570873266234)) (node (node (lf 86441664369572614550765582) (lf 1098956382189158414) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 61028197523471) (lf 3457297) (lf 7822239225953552613400)) (node (node (lf 103365704188044) (lf 9076870023447705403414) (lf 103365704188044) (lf 103365704188044)) (lf 67626341195859) (lf 3195219) (lf 90168610930724))) (node (node (node (lf 9597722763) (lf 909801898767892488) (lf 9597722763) (lf 9597722763)) (node (lf 4228341787) (lf 9002956954059747770404) (lf 4228341787) (lf 4228341787)) (lf 1080995317913600174) (lf 774708756708950046)) (node (node (lf 1237015) (lf 1125976880844406796) (lf 1237015) (lf 1237015)) (node (lf 5704851525) (lf 1108016358136594500) (lf 5704851525) (lf 5704851525)) (lf 9372081034555501134010) (lf 1135026963804553306)) (node (node (lf 3557105701) (lf 9003083042754686468110) (lf 3557105701) (lf 3557105701)) (lf 1728595) (lf 3359007) (lf 9150548914451132366872)) (node (node (lf 3288703017) (lf 115454224252954) (lf 3288703017) (lf 3288703017)) (lf 2072789) (lf 3490145) (lf 630578716367486984)))) (node (node (node (node (lf 155659) (lf 9224011622776840503304) (lf 155659) (lf 155659)) (node (lf 11363716799950966136868) (lf 115455969345562) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 133056612024482) (lf 3219847)) (node (node (lf 1171471) (lf 7453124193896525578252) (lf 1171471) (lf 1171471)) (node (lf 8389107757) (lf 137447141310514) (lf 8389107757) (lf 8389107757)) (lf 66528305913909) (lf 1080958479508570156)) (node (node (lf 32437673631771) (lf 9002686725987477143566) (lf 32437673631771) (lf 32437673631771)) (node (lf 13490503816) (lf 8781596046065551425610) (lf 13490503816) (lf 13490503816)) (lf 140204511772910) (lf 8855148807692109463576)) (node (node (lf 3825541157) (lf 9002749780780306956310) (lf 3825541157) (lf 3825541157)) (lf 1761367) (lf 3326259) (lf 6715425583125804515368))) (node (node (node (lf 122887) (lf 738665110243147784) (lf 122887) (lf 122887)) (node (lf 7986405399) (lf 945846087204618276) (lf 7986405399) (lf 7986405399)) (lf 16040943819) (lf 3539327)) (node (node (lf 927828394321764490) (lf 76973061914636) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341879) (lf 137447141638194) (lf 8523341879) (lf 8523341879)) (lf 1684415537855774774) (lf 918834390481076278)) (node (node (lf 10478020867438799962124) (lf 9224110705267177717774) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 59928551710733) (lf 1126015363751706706) (lf 59928551710733) (lf 59928551710733)) (lf 3350935) (lf 7600842268271616311320)) (node (node (lf 1417261) (lf 1107967979624628246) (lf 1417261) (lf 1417261)) (lf 135254360342678) (lf 3293511) (lf 7896026214343152943150))) (node (node (node (lf 109962438312073) (lf 909801896486141960) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 891802893421166628) (lf 12416639145) (lf 12416639145)) (lf 1648379043718479918) (lf 810737553593761820)) (node (node (lf 3422740499) (lf 945832893065084940) (lf 3422740499) (lf 3422740499)) (node (lf 1564857) (lf 1107996566926999620) (lf 1564857) (lf 1564857)) (lf 2056315) (lf 1080976071694614604)) (node (node (lf 12751986838) (lf 891790798793261070) (lf 12751986838) (lf 12751986838)) (lf 113813078204559) (lf 3424537) (lf 9297978751853001097240)) (node (node (lf 385039) (lf 90163309215770) (lf 385039) (lf 385039)) (lf 67626072629275) (lf 3342675) (lf 1125990074983677985))) (node (node (node (lf 24740957921293) (lf 9224281838754483224584) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949019) (lf 1098968476817391652) (lf 67623924949019) (lf 67623924949019)) (lf 13577380161132323242064) (lf 981874339568369694)) (node (node (lf 84022336846697872777953286) (lf 909804097791148044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734412128261) (lf 1126035154961088580) (lf 46734412128261) (lf 46734412128261)) (lf 9372076526007534436538) (lf 1135043456478969976)) (node (node (lf 3557072901) (lf 738672804676976662) (lf 3557072901) (lf 3557072901)) (lf 1522266157846519826) (lf 3227943) (lf 6420223628153316507676)) (node (node (lf 11879702697) (lf 135247849472026) (lf 11879702697) (lf 11879702697)) (lf 2072733) (lf 3244399) (lf 7453115184498247565320)))) (node (node (node (node (lf 13020446858) (lf 9002686722688942260232) (lf 13020446858) (lf 13020446858)) (node (lf 16443220149) (lf 134148204101658) (lf 16443220149) (lf 16443220149)) (lf 958533) (lf 3342715)) (node (node (lf 25840603750407) (lf 9076437672385918910476) (lf 25840603750407) (lf 25840603750407)) (node (lf 12685107357) (lf 111057922768946) (lf 12685107357) (lf 12685107357)) (lf 7852433461) (lf 810743601377476654)) (node (node (lf 50031738724379) (lf 945833992576516110) (lf 50031738724379) (lf 50031738724379)) (node (lf 1486237360156401674) (lf 1071967769371443274) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1056895) (lf 6420223625954293252120)) (node (node (lf 11879653541) (lf 909809593067388950) (lf 11879653541) (lf 11879653541)) (lf 65426781003847) (lf 3350935) (lf 7379517376979811090472))) (node (node (node (lf 581639) (lf 8781388844198808289288) (lf 581639) (lf 581639)) (node (lf 104465954168982) (lf 1107975676205875236) (lf 104465954168982) (lf 104465954168982)) (lf 7584194605) (lf 918823943845543952)) (node (node (lf 1187857) (lf 738667308058443788) (lf 1187857) (lf 1187857)) (node (lf 12819325103) (lf 1126035154961088562) (lf 12819325103) (lf 12819325103)) (lf 140204310192311) (lf 918836589504331834)) (node (node (lf 1548445) (lf 78072573739022) (lf 1548445) (lf 1548445)) (node (lf 12249124497688531337228) (lf 1108016358136594540) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3514795) (lf 9150368770466037219352)) (node (node (lf 59926403915789) (lf 909809595349286934) (lf 59926403915789) (lf 59926403915789)) (lf 5973401673) (lf 3260747) (lf 7600896327959819272246))) (node (node (node (lf 106507) (lf 1098953083654275080) (lf 106507) (lf 106507)) (node (lf 16711622837) (lf 9224263839749136498724) (lf 16711622837) (lf 16711622837)) (lf 140203907735759) (lf 918823944650850332)) (node (node (lf 5570453523) (lf 1125976880844259340) (lf 5570453523) (lf 5570453523)) (node (lf 1515697) (lf 1098993765584617540) (lf 1515697) (lf 1515697)) (lf 69827243499579) (lf 981897979403911246)) (node (node (lf 270365) (lf 9224281842053018107918) (lf 270365) (lf 270365)) (lf 130855776895118) (lf 3277083) (lf 7896044216647034552344)) (node (node (lf 131404458745999) (lf 945846087204503578) (lf 131404458745999) (lf 131404458745999)) (lf 16846119115) (lf 3490135) (lf 137447141163041))) (node (node (node (lf 42334217805837) (lf 1071931485487726600) (lf 42334217805837) (lf 42334217805837)) (node (lf 137451705696443) (lf 9076870031144286797860) (lf 137451705696443) (lf 137451705696443)) (lf 16175194289) (lf 837761900606865448)) (node (node (lf 118208171548823) (lf 9224317869750525509644) (lf 118208171548823) (lf 118208171548823)) (node (lf 1630279) (lf 9076707920249398837318) (lf 1630279) (lf 1630279)) (lf 14020102025499227553852) (lf 6198817661073102192664)) (node (node (lf 98967322140834) (lf 82470620053526) (lf 98967322140834) (lf 98967322140834)) (lf 1089990970819895490) (lf 3424553) (lf 6641584558137745408030)) (node (node (lf 11879686289) (lf 115454224400410) (lf 11879686289) (lf 11879686289)) (lf 6376087583) (lf 3375473) (lf 9224002615577585745928)))) (node (node (node (node (lf 2483134469) (lf 74770146344968) (lf 2483134469) (lf 2483134469)) (node (lf 3825655859) (lf 1108016358136594458) (lf 3825655859) (lf 3825655859)) (lf 16712081577) (lf 3441021)) (node (node (lf 81605370723245044522893318) (lf 7453160222693544607756) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684992669) (lf 1126010965704917042) (lf 12684992669) (lf 12684992669)) (lf 1117027414004367540) (lf 1135002774548742190)) (node (node (lf 50031738707987) (lf 738668408778031118) (lf 50031738707987) (lf 50031738707987)) (node (lf 8043708269824413548682) (lf 9003083075740035301450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195139) (lf 7822176175558769311768)) (node (node (lf 11879653513) (lf 1107967979624480790) (lf 11879653513) (lf 11879653513)) (lf 65426780905495) (lf 3473729) (lf 7379535391378320605224))) (node (node (node (lf 40133315338245) (lf 74771354501128) (lf 40133315338245) (lf 40133315338245)) (node (lf 1515577) (lf 945846087204765732) (lf 1515577) (lf 1515577)) (lf 8389501005) (lf 878288798956634136)) (node (node (lf 82209907429036952849072140) (lf 7748371178268217606156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292319) (lf 1071965570347876420) (lf 12819292319) (lf 12819292319)) (lf 1144050111280234678) (lf 981891933633462330)) (node (node (lf 52228882915343) (lf 909805195021025294) (lf 52228882915343) (lf 52228882915343)) (node (lf 52232104534087) (lf 9076897093423981297774) (lf 52232104534087) (lf 52232104534087)) (lf 3293453) (lf 7896017195049270280216)) (node (node (lf 846773498580074636) (lf 1071939182069121046) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973385241) (lf 3457357) (lf 7527172402059630149686))) (node (node (node (lf 5033287691) (lf 7748524298456525225992) (lf 5033287691) (lf 5033287691)) (node (lf 9150418326558640242840) (lf 9002920925262728740900) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 131407411798191) (lf 1080953531236483100)) (node (node (lf 12080873624) (lf 76973062258700) (lf 12080873624) (lf 12080873624)) (node (lf 1728707) (lf 134148204101700) (lf 1728707) (lf 1728707)) (lf 1702429936633724986) (lf 981902377450422358)) (node (node (lf 1351717) (lf 1071934784022609934) (lf 1351717) (lf 1351717)) (lf 7583965263) (lf 3440925) (lf 9150512885654113337368)) (node (node (lf 130854635823246) (lf 1125990074983677978) (lf 130854635823246) (lf 130854635823246)) (lf 1794253) (lf 3375457) (lf 134148203773985))) (node (node (node (lf 95117487743115) (lf 9003083039456151584776) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094124085) (lf 9224480012531250675748) (lf 4094124085) (lf 4094124085)) (lf 16443662547) (lf 783720904101576748)) (node (node (lf 117658348617879) (lf 9076897039547911536652) (lf 117658348617879) (lf 117658348617879)) (node (lf 118211393167559) (lf 9224317901636362715206) (lf 118211393167559) (lf 118211393167559)) (lf 139105000128700) (lf 6715326495137909162008)) (node (node (lf 3691323399) (lf 1125982378402201622) (lf 3691323399) (lf 3691323399)) (lf 1531272257522516036) (lf 3309867) (lf 9150341752166807830558)) (node (node (lf 16174686353) (lf 135247849619482) (lf 16174686353) (lf 16174686353)) (lf 6375989279) (lf 3506545) (lf 639585917232857096))))) (node (node (node (node (node (lf 155653) (lf 8781289765007005958152) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 1126008766681628698) (lf 1482805) (lf 1482805)) (lf 1925283) (lf 3408249)) (node (node (lf 918828891648401546) (lf 639588114645499916) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094074909) (lf 130849266237490) (lf 4094074909) (lf 4094074909)) (lf 68727597867093) (lf 927836092177694764)) (node (node (lf 10268893321) (lf 7453160223793056235534) (lf 10268893321) (lf 10268893321)) (node (lf 40136939708425) (lf 9224471024023693590598) (lf 40136939708425) (lf 40136939708425)) (lf 115457138711704186097745982) (lf 7822131139562495524888)) (node (node (lf 161631833538566) (lf 7748371183765775745046) (lf 161631833538566) (lf 161631833538566)) (lf 1745107) (lf 3227955) (lf 9297996769550045495326))) (node (node (node (lf 73735) (lf 1107960283042889736) (lf 73735) (lf 73735)) (node (lf 65424633258007) (lf 90164517290020) (lf 65424633258007) (lf 65424633258007)) (lf 16107765928) (lf 3383707)) (node (node (lf 113811198713999) (lf 76969169600524) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341791) (lf 130849266565170) (lf 4228341791) (lf 4228341791)) (lf 69826975031351) (lf 1135006073083625524)) (node (node (lf 1286173) (lf 8781388847497343172622) (lf 1286173) (lf 1286173)) (node (lf 59928820162635) (lf 1071972167417954386) (lf 59928820162635) (lf 59928820162635)) (lf 3293443) (lf 6715398552731947221016)) (node (node (lf 163830319906826) (lf 82470620397590) (lf 163830319906826) (lf 163830319906826)) (lf 135804116066455) (lf 3211591) (lf 9150548923247225389096))) (node (node (node (lf 92369178460297) (lf 1107960283043086344) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639541) (lf 1125990074983940132) (lf 8120639541) (lf 8120639541)) (lf 69826572574767) (lf 756694358065217564)) (node (node (lf 96766755192972) (lf 9224110704167666089996) (lf 96766755192972) (lf 96766755192972)) (node (lf 1056829) (lf 111057922768964) (lf 1056829) (lf 1056829)) (lf 16712130805) (lf 981894680869027912)) (node (node (lf 105014031999119) (lf 1107963581578117134) (lf 105014031999119) (lf 105014031999119)) (lf 100949364644900102929465358) (lf 3490065) (lf 7896026202248525037592)) (node (node (lf 1433647) (lf 9224443976037650251798) (lf 1433647) (lf 1433647)) (lf 67626072694859) (lf 3227987) (lf 90168611078180))) (node (node (node (lf 13624254603) (lf 8781559980984648679432) (lf 13624254603) (lf 13624254603)) (node (lf 8254906427) (lf 9076743930354720194596) (lf 8254906427) (lf 8254906427)) (lf 1144046262788145326) (lf 837759151492251678)) (node (node (lf 30238650327059) (lf 7453376395475658784780) (lf 30238650327059) (lf 30238650327059)) (node (lf 46734143692805) (lf 1126030756914511940) (lf 46734143692805) (lf 46734143692805)) (lf 9372081034555501002938) (lf 1135026965952036954)) (node (node (lf 2751766533) (lf 9076870019049658892302) (lf 2751766533) (lf 2751766533)) (lf 50033618231379) (lf 3408159) (lf 9371909843336049639448)) (node (node (lf 3288702993) (lf 7248166938) (lf 3288702993) (lf 3288702993)) (lf 1745053) (lf 3514795) (lf 6051162634893771505672)))) (node (node (node (node (lf 1161938600137375748) (lf 6051207670890045292552) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12416622757) (lf 1098993765584617498) (lf 12416622757) (lf 12416622757)) (lf 958573) (lf 3244411)) (node (node (lf 25840603766799) (lf 639588120148426764) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107741) (lf 108858899480626) (lf 8389107741) (lf 8389107741)) (lf 8389566549) (lf 1116987276527599660)) (node (node (lf 50029859676187) (lf 9076473702282449567758) (lf 50029859676187) (lf 50029859676187)) (node (lf 1663051) (lf 9002956974950468698186) (lf 1663051) (lf 1663051)) (lf 140204511772862) (lf 9150296712871999160344)) (node (node (lf 2751766537) (lf 9076536757075279380502) (lf 2751766537) (lf 2751766537)) (lf 48934106587207) (lf 3391797) (lf 7379508369780556333096))) (node (node (node (lf 4764852231) (lf 7453223270889304653832) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 90167201644580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16846250187) (lf 734172510832263184)) (node (node (lf 927837190414786698) (lf 1071933684510310412) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228243487) (lf 1108016358136594482) (lf 4228243487) (lf 4228243487)) (lf 140204444672215) (lf 963877534855512118)) (node (node (lf 1279055281669775372) (lf 78069889384462) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 59928551661581) (lf 9003083080138081812562) (lf 59928551661581) (lf 59928551661581)) (lf 3416479) (lf 7822203197156533583896)) (node (node (lf 3020201997) (lf 1125982378402545686) (lf 3020201997) (lf 3020201997)) (lf 135254360244374) (lf 3342663) (lf 9371765740242601426990))) (node (node (node (lf 1138699) (lf 945830694041976840) (lf 1138699) (lf 1138699)) (node (lf 12416639129) (lf 8781541981979301953572) (lf 12416639129) (lf 12416639129)) (lf 13503584177088541343790) (lf 819744752848519196)) (node (node (lf 5570224147) (lf 76973062111244) (lf 5570224147) (lf 5570224147)) (node (lf 1564849) (lf 1126010965704917060) (lf 1564849) (lf 1564849)) (lf 69827377979483) (lf 1117004868713644108)) (node (node (lf 12751986830) (lf 7748542316153569624078) (lf 12751986830) (lf 12751986830)) (lf 131405532717199) (lf 3522841) (lf 9371765728147973521432)) (node (node (lf 909359) (lf 90164517175322) (lf 909359) (lf 909359)) (lf 12765696389844703002650) (lf 3375445) (lf 4563812385))) (node (node (node (lf 42333143965709) (lf 945830695786921992) (lf 42333143965709) (lf 42333143965709)) (node (lf 8254873627) (lf 1107975676206350372) (lf 8254873627) (lf 8254873627)) (lf 13577380161132323242032) (lf 1134996726899245086)) (node (node (lf 84023517438318590189256710) (lf 9002920912068589207564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5167947781) (lf 7748542346939895201862) (lf 5167947781) (lf 5167947781)) (lf 2072701) (lf 1144052854756982908)) (node (node (lf 99517413531813) (lf 82466727739414) (lf 99517413531813) (lf 99517413531813)) (lf 120410953392339) (lf 3260711) (lf 7527046286976412385308)) (node (node (lf 11879702673) (lf 137447141163034) (lf 11879702673) (lf 11879702673)) (lf 1135026967093543068) (lf 3285391) (lf 7748263089678137262088)))) (node (node (node (node (lf 872488965) (lf 9076473698983914684424) (lf 872488965) (lf 872488965)) (node (lf 16443154597) (lf 135247849947162) (lf 16443154597) (lf 16443154597)) (lf 958501) (lf 3375485)) (node (node (lf 43433863667727) (lf 9224011624975863758860) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058221) (lf 1071967769371164722) (lf 12685058221) (lf 12685058221)) (lf 139104933028021) (lf 900815593925050414)) (node (node (lf 32437673615379) (lf 78072573542414) (lf 32437673615379) (lf 32437673615379)) (node (lf 1486237360290619402) (lf 1098989367538319434) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1056893) (lf 6715371531134182948888)) (node (node (lf 101716168319113) (lf 945838390623223830) (lf 101716168319113) (lf 101716168319113)) (lf 47834326425623) (lf 3375425) (lf 7600878305864728363048))) (node (node (node (lf 1122313) (lf 9002749773083725561864) (lf 1122313) (lf 1122313)) (node (lf 135252682408119) (lf 1125990074983792676) (lf 135252682408119) (lf 135252682408119)) (lf 68727060930637) (lf 981874338628845584)) (node (node (lf 9346855575561) (lf 738667309266403340) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325087) (lf 909835981346619460) (lf 12819325087) (lf 12819325087)) (lf 1144050661371822294) (lf 954865386523361338)) (node (node (lf 1302559) (lf 1071934784022134798) (lf 1302559) (lf 1302559)) (node (lf 13758980237) (lf 1108019656671527020) (lf 13758980237) (lf 13758980237)) (lf 3547567) (lf 6715425574329711493144)) (node (node (lf 90673421238059478307602444) (lf 8781559988681230073878) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8120901719) (lf 3293515) (lf 8043618185729653817398))) (node (node (node (lf 5033271307) (lf 1107960283043233800) (lf 5033271307) (lf 5033271307)) (node (lf 12416524441) (lf 7748542328248197529636) (lf 12416524441) (lf 12416524441)) (lf 140203907735727) (lf 954852741669879836)) (node (node (lf 12147990681) (lf 891789696731480076) (lf 12147990681) (lf 12147990681)) (node (lf 104466222612656) (lf 1108000964973576260) (lf 104466222612656) (lf 104466222612656)) (lf 1702429936701104186) (lf 1135020366734786638)) (node (node (lf 270361) (lf 945833994321805326) (lf 270361) (lf 270361)) (lf 130855776862350) (lf 3293467) (lf 9371846792941266337816)) (node (node (lf 104465417232526) (lf 90167201529882) (lf 104465417232526) (lf 104465417232526)) (lf 138003407855819) (lf 3539287) (lf 108856349327393))) (node (node (node (lf 81000834017446539126980612) (lf 1098953083654602760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16778756283) (lf 9224443983734231646244) (lf 16778756283) (lf 16778756283)) (lf 16175186096) (lf 918826693899681832)) (node (node (lf 118209782161559) (lf 1098955282677858316) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468216364308684806) (lf 9224281872839343685702) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 14020102025498824900668) (lf 6346391613663047041048)) (node (node (lf 98967590576290) (lf 1071939182068449302) (lf 98967590576290) (lf 98967590576290)) (lf 1089990970954113218) (lf 3195179) (lf 6715371534432717832222)) (node (node (lf 16174686381) (lf 7248314394) (lf 16174686381) (lf 16174686381)) (lf 6376054863) (lf 3408241) (lf 5534662808028219293704)))) (node (node (node (node (lf 4630618117) (lf 74771354304520) (lf 4630618117) (lf 4630618117)) (node (lf 3825655831) (lf 1126030756914511898) (lf 3825655831) (lf 3825655831)) (lf 16174882985) (lf 3473789)) (node (node (lf 87420906365067) (lf 675616917167456268) (lf 87420906365067) (lf 87420906365067)) (node (lf 16980091053) (lf 115455969345586) (lf 16980091053) (lf 16980091053)) (lf 1135041812513849524) (lf 837768497676632116)) (node (node (lf 85231410240267290920763402) (lf 7305649321597894688782) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8634004080183119200394) (lf 9076870052035007725642) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3219847) (lf 7895963151853741735960)) (node (node (lf 12416524425) (lf 1125982378402398230) (lf 12416524425) (lf 12416524425)) (lf 103367511432038389123694614) (lf 3506497) (lf 7600896320263237877800))) (node (node (node (lf 40134925950981) (lf 909801896485994504) (lf 40134925950981) (lf 40134925950981)) (node (lf 3825655861) (lf 90167201792036) (lf 3825655861) (lf 3825655861)) (lf 8389500973) (lf 774708756306296856)) (node (node (lf 82209907429036952849055752) (lf 738667311950757900) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325175) (lf 1098987168514752580) (lf 17114325175) (lf 17114325175)) (lf 2039929) (lf 1080966176089964602)) (node (node (lf 34636696838159) (lf 945833992576860174) (lf 34636696838159) (lf 34636696838159)) (lf 61028197556295) (lf 3211535) (lf 6863008534118911098904)) (node (node (lf 103365905588388) (lf 1098960780235997206) (lf 103365905588388) (lf 103365905588388)) (lf 8120901705) (lf 3490125) (lf 9298140900131284402234))) (node (node (node (lf 221195) (lf 891787500258377736) (lf 221195) (lf 221195)) (node (lf 1531963) (lf 9076707901557701165092) (lf 1531963) (lf 1531963)) (lf 140203773255855) (lf 1116982328255512604)) (node (node (lf 14228357272) (lf 1071933684510654476) (lf 14228357272) (lf 14228357272)) (node (lf 46734412161093) (lf 135247849947204) (lf 46734412161093) (lf 46734412161093)) (lf 139105067163867) (lf 1135024764781297750)) (node (node (lf 29140078370853) (lf 1098956382189486094) (lf 29140078370853) (lf 29140078370853)) (lf 7583965261) (lf 3473693) (lf 9371873814539030609944)) (node (node (lf 1450033) (lf 4563812378) (lf 1450033) (lf 1450033)) (lf 2072795) (lf 3408225) (lf 135247849619489))) (node (node (node (lf 95118293049483) (lf 9076870015751124008968) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094124077) (lf 108856349327410) (lf 4094124077) (lf 4094124077)) (lf 16846348531) (lf 810742501865848876)) (node (node (lf 117659959230615) (lf 9224470992137856385036) (lf 117659959230615) (lf 117659959230615)) (node (lf 113263121064130) (lf 1098987168515063878) (lf 113263121064130) (lf 113263121064130)) (lf 2089087) (lf 6862900447727854010392)) (node (node (lf 1324087980348211206) (lf 738672805616582678) (lf 1324087980348211206) (lf 1324087980348211206)) (lf 1531287650886656082) (lf 3326251) (lf 7527046288075924013086)) (node (node (lf 32439284441139) (lf 137447141310490) (lf 32439284441139) (lf 32439284441139)) (lf 8523603999) (lf 3211639) (lf 639585918440816648))))) (node (node (node (node (node (lf 90119) (lf 9002650693891923230728) (lf 90119) (lf 90119)) (node (lf 64324987412517) (lf 111057922768922) (lf 64324987412517) (lf 64324987412517)) (lf 1990851) (lf 3424633)) (node (node (lf 918828892453707914) (lf 6051171644292049518604) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107765) (lf 134148203774002) (lf 8389107765) (lf 8389107765)) (lf 68727597867061) (lf 954857689941966892)) (node (node (lf 101715094462601) (lf 675618016679084046) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166964745) (lf 9224480031222948347974) (lf 48933166964745) (lf 48933166964745)) (lf 140204578889967) (lf 7895918115857467949080)) (node (node (lf 1384489) (lf 738672809508896790) (lf 1384489) (lf 1384489)) (lf 16443416787) (lf 3277107) (lf 6641611585233067819048))) (node (node (node (lf 4764803079) (lf 1125974681820807176) (lf 4764803079) (lf 4764803079)) (node (lf 4228309015) (lf 891802890870865956) (lf 4228309015) (lf 4228309015)) (lf 16644636840) (lf 3441023)) (node (node (lf 113810124955787) (lf 76970377560076) (lf 113810124955787) (lf 113810124955787)) (node (lf 8523341883) (lf 134148204101682) (lf 8523341883) (lf 8523341883)) (lf 1684415537923154006) (lf 837769597188259894)) (node (node (lf 10478020867438799962124) (lf 9002749776382260445198) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 59928551710789) (lf 1098993765584830546) (lf 59928551710789) (lf 59928551710789)) (lf 3318163) (lf 6862972505321892069400)) (node (node (lf 163831125213194) (lf 1071939182068793366) (lf 163831125213194) (lf 163831125213194)) (lf 135254360342726) (lf 3227975) (lf 7527109346167288709164))) (node (node (node (lf 109961364504713) (lf 1125974681821003784) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639529) (lf 7453376408669798318116) (lf 8120639529) (lf 8120639529)) (lf 62129856700463) (lf 774708756574732316)) (node (node (lf 96766755176584) (lf 76970377756684) (lf 96766755176584) (lf 96766755176584)) (node (lf 96718788214909369626001440) (lf 1071967769371164740) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16712130745) (lf 954875282128011340)) (node (node (lf 104464276177038) (lf 1125977980356034574) (lf 104464276177038) (lf 104464276177038)) (lf 100949364644900102929432590) (lf 3211543) (lf 8043600154838469885976)) (node (node (lf 401455) (lf 9076897045045469675542) (lf 401455) (lf 401455)) (lf 50033349713947) (lf 3277139) (lf 909817289648668705))) (node (node (node (lf 13624270987) (lf 9002920909869565952008) (lf 13624270987) (lf 13624270987)) (node (lf 3959840795) (lf 9224317882944665042980) (lf 3959840795) (lf 3959840795)) (lf 1144045712696787118) (lf 878304192522305566)) (node (node (lf 47830836371475) (lf 9002902897670079692812) (lf 47830836371475) (lf 47830836371475)) (node (lf 4899512325) (lf 1108019656671526980) (lf 4899512325) (lf 4899512325)) (lf 9372081034554964132026) (lf 1144034163059310682)) (node (node (lf 3557138469) (lf 9224443971639603740686) (lf 3557138469) (lf 3557138469)) (lf 1522263958689046546) (lf 3522847) (lf 9372062965723380514840)) (node (node (lf 7583703057) (lf 130849266090010) (lf 7583703057) (lf 7583703057)) (lf 2072781) (lf 3539297) (lf 630578717978099720)))) (node (node (node (node (lf 1335435) (lf 675614714251886600) (lf 1335435) (lf 1335435)) (node (lf 16443187381) (lf 1126015363751493658) (lf 16443187381) (lf 16443187381)) (lf 892997) (lf 3277179)) (node (node (lf 43432789811215) (lf 8781289767206029213708) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107381) (lf 1107994367903711282) (lf 12685107381) (lf 12685107381)) (lf 8389566517) (lf 1135001675037114412)) (node (node (lf 50029725442067) (lf 738668406630465550) (lf 50029725442067) (lf 50029725442067)) (node (lf 50033081294923) (lf 9076743951245441122378) (lf 50033081294923) (lf 50033081294923)) (lf 140204511707326) (lf 9297870665461944008728)) (node (node (lf 10920724719606218129416) (lf 9224110709665224228886) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 65426915254355) (lf 3522871) (lf 7600869298665473605672))) (node (node (node (lf 188423) (lf 7748371176069194350600) (lf 188423) (lf 188423)) (node (lf 135802102669463) (lf 1071946878650040356) (lf 135802102669463) (lf 135802102669463)) (lf 137454927306954) (lf 774708755769425936)) (node (node (lf 927837191354318991) (lf 1098955282677186572) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341855) (lf 1126030756914511922) (lf 8523341855) (lf 8523341855)) (lf 140204444672183) (lf 981884785264377910)) (node (node (lf 12684861581) (lf 891790796242960398) (lf 12684861581) (lf 12684861581)) (node (lf 12248998395249496195084) (lf 9076870056433054236754) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3449251) (lf 7895990173451506008088)) (node (node (lf 7315234853) (lf 891795196839772182) (lf 7315234853) (lf 7315234853)) (lf 1108003719927611542) (lf 3195211) (lf 7896044228741662457902))) (node (node (node (lf 1006739467) (lf 74774039003144) (lf 1006739467) (lf 1006739467)) (node (lf 12416622761) (lf 9002902910864219226148) (lf 12416622761) (lf 12416622761)) (lf 1648386740299874350) (lf 837759151358033948)) (node (node (lf 3422773267) (lf 1098955282677383180) (lf 3422773267) (lf 3422773267)) (node (lf 1548473) (lf 115455969345604) (lf 1548473) (lf 1548473)) (lf 69827377979451) (lf 1135019267223158860)) (node (node (lf 104464276177038) (lf 909805197302775822) (lf 104464276177038) (lf 104464276177038)) (lf 131405532684431) (lf 3195163) (lf 7379535382582227583000)) (node (node (lf 7449468943) (lf 891802890870751258) (lf 7449468943) (lf 7449468943)) (lf 14698569931) (lf 3391829) (lf 8657600562))) (node (node (node (lf 42334217707533) (lf 8781596009781667708936) (lf 42334217707533) (lf 42334217707533)) (node (lf 94905178124558541550665754) (lf 1125990074984267812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13577380161132323012656) (lf 774711505823563816)) (node (node (lf 84023517546408279781031942) (lf 945832894810177548) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5704818693) (lf 909835983628353606) (lf 5704818693) (lf 5704818693)) (lf 68727732084845) (lf 6346436645261274316816)) (node (node (lf 810742502202319010) (lf 82467935698966) (lf 810742502202319010) (lf 810742502202319010)) (lf 981902380739748034) (lf 3309863) (lf 9297996768450533867548)) (node (node (lf 16174686383) (lf 108856349327386) (lf 16174686383) (lf 16174686383)) (lf 6376087639) (lf 3309935) (lf 9002641686692668473352)))) (node (node (node (node (lf 2483101701) (lf 9224047651573859532808) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675520925860) (lf 137447141638170) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 565285) (lf 3391869)) (node (node (lf 81604190059559036492267526) (lf 6051207673089068548108) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685058205) (lf 1098989367538040882) (lf 12685058205) (lf 12685058205)) (lf 1135043461982863572) (lf 918829992434565166)) (node (node (lf 50029859659795) (lf 1098956382188814350) (lf 50029859659795) (lf 50029859659795)) (node (lf 113813212455051) (lf 1107996566927278154) (lf 113813212455051) (lf 113813212455051)) (lf 1056889) (lf 7379454317788934766616)) (node (node (lf 12416524453) (lf 82470620250134) (lf 12416524453) (lf 12416524453)) (lf 65426781003799) (lf 3408193) (lf 7822239234749645635624))) (node (node (node (lf 13745036271621) (lf 9076536749378697986056) (lf 13745036271621) (lf 13745036271621)) (node (lf 135252279746710) (lf 891802890871013412) (lf 135252279746710) (lf 135252279746710)) (lf 68727060930605) (lf 1134996725959720976)) (node (node (lf 26939175854089) (lf 7305649320498383061004) (lf 26939175854089) (lf 26939175854089)) (node (lf 17114325179) (lf 945864778902454340) (lf 17114325179) (lf 17114325179)) (lf 1144050661371822262) (lf 963872585778118714)) (node (node (lf 17044242358287) (lf 1125977980355887118) (lf 17044242358287) (lf 17044242358287)) (node (lf 1695823) (lf 1126034055449444460) (lf 1695823) (lf 1695823)) (lf 3383707) (lf 7379508360984463310872)) (node (node (lf 97318390243469) (lf 9076707893861119770646) (lf 97318390243469) (lf 97318390243469)) (lf 5973385289) (lf 3342667) (lf 8855274924974350483510))) (node (node (node (lf 1812062219) (lf 1125974681821151240) (lf 1812062219) (lf 1812062219)) (node (lf 16711622825) (lf 909817291930681380) (lf 16711622825) (lf 16711622825)) (lf 132507191861423) (lf 963859940924637212)) (node (node (lf 14295474329) (lf 909804095509397516) (lf 14295474329) (lf 14295474329)) (node (lf 1630403) (lf 1126015363751493700) (lf 1630403) (lf 1630403)) (lf 13946306041455445753914) (lf 981901277938794580)) (node (node (lf 270353) (lf 8781596013080202592270) (lf 270353) (lf 270353)) (lf 5436465229) (lf 3375389) (lf 7822347312344609701912)) (node (node (lf 130854635831471) (lf 1098968476816801818) (lf 130854635831471) (lf 130854635831471)) (lf 137453652033738) (lf 3539291) (lf 108860308766788))) (node (node (node (lf 81000834017453136196747268) (lf 1107960283043561480) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16778772667) (lf 9076897052742051069988) (lf 16778772667) (lf 16778772667)) (lf 16577896691) (lf 981877088682983464)) (node (node (lf 118209782210711) (lf 1107962482066817036) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468220762355195910) (lf 945864780647383110) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16980599029) (lf 6420178589958019465240)) (node (node (lf 3691372585) (lf 1098960780235325462) (lf 3691372585) (lf 3691372585)) (lf 1744981) (lf 3244331) (lf 6862945487022662680606)) (node (node (lf 11879653521) (lf 130849266237466) (lf 11879653521) (lf 11879653521)) (lf 8523604055) (lf 3457393) (lf 639585915622244360)))) (node (node (node (node (lf 4630814725) (lf 945830694041632776) (lf 4630814725) (lf 4630814725)) (node (lf 7986421815) (lf 1108019656671526938) (lf 7986421815) (lf 7986421815)) (lf 16711753897) (lf 3506557)) (node (node (lf 113809185431691) (lf 9002686724887965515788) (lf 113809185431691) (lf 113809185431691)) (node (lf 16980091037) (lf 1098993765584617522) (lf 16980091037) (lf 16980091037)) (lf 2023543) (lf 918833290969448500)) (node (node (lf 85232590831888008332066826) (lf 7453223274187839537166) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8634058123378647646346) (lf 9076897073632771997770) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3227907) (lf 8043537104443686584344)) (node (node (lf 828759099802157192) (lf 891795194289618966) (lf 828759099802157192) (lf 828759099802157192)) (lf 135804116164807) (lf 3522881) (lf 9150485872852442087464))) (node (node (node (lf 92919001391241) (lf 74774038855688) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655849) (lf 1071946878650187812) (lf 3825655849) (lf 3825655849)) (lf 7315497005) (lf 878300893584719896)) (node (node (lf 79724190736521) (lf 8781388846397831544844) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819226783) (lf 1107994367903711300) (lf 12819226783) (lf 12819226783)) (lf 113643749955258445950812216) (lf 1116994973108994106)) (node (node (lf 52228882882575) (lf 78072573886478) (lf 52228882882575) (lf 52228882882575)) (lf 43435743043599) (lf 3244303) (lf 7379517368183718068248)) (node (node (lf 96768634421388) (lf 1107967979624955926) (lf 96768634421388) (lf 96768634421388)) (lf 1794139) (lf 3457359) (lf 76974471397388))) (node (node (node (lf 5033385995) (lf 9076689871766028861448) (lf 5033385995) (lf 5033385995)) (node (lf 4094124059) (lf 9224281854147646013476) (lf 4094124059) (lf 4094124059)) (lf 1144046262788374734) (lf 1134996726765027356)) (node (node (lf 14228553880) (lf 1098955282677530636) (lf 14228553880) (lf 14228553880)) (node (lf 5167980613) (lf 137447141638212) (lf 5167980613) (lf 5167980613)) (lf 140204578660539) (lf 1080983768276009050)) (node (node (lf 24741763391493) (lf 1107963581578444814) (lf 24741763391493) (lf 24741763391493)) (lf 5436448785) (lf 3490077) (lf 7896161310237346398232)) (node (node (lf 3288719405) (lf 108856349179930) (lf 3288719405) (lf 3288719405)) (lf 1794205) (lf 3440993) (lf 5239505895649074839560))) (node (node (node (lf 95118293082253) (lf 9076897037348888281096) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124061) (lf 111055641018418) (lf 4094124061) (lf 4094124061)) (lf 16577880275) (lf 837764099630121004)) (node (node (lf 117659959279767) (lf 6051207674188580175886) (lf 117659959279767) (lf 117659959279767)) (node (lf 117661167575234) (lf 1107994367904022598) (lf 117661167575234) (lf 117661167575234)) (lf 69827243729007) (lf 7379409281792660979736)) (node (node (lf 161631833538600) (lf 738672806824542230) (lf 161631833538600) (lf 161631833538600)) (lf 1531287650685304900) (lf 3457325) (lf 6715398556030482104350)) (node (node (lf 1378131176279400466) (lf 909835981346619418) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 12987084340326780502048) (lf 3252619) (lf 7305550239107557474312))))))
set_option maxRecDepth 524288 in
private def p21354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1616782cb04e103b60ab80ed011a04f43c3876b0bc61e22076c7690ee61dec3ba8771050a145c15480ec8bc70a1428b80ec8bbb024404786f68a3b022403e8019002e065c4e6408981c600ec01b8039006a147404481090e2d022628e8beb00fa038c01b80390166006400a8017006a0424379808d011e1c4c04487188b9f11e4205408981c604243798089114d16f60f481c08113038c084808905721c54074871d0ab30bec185408981c6042406e808903d215622dcc5a505ed16562c08091011e2f3a0dac2c105660ae40da45818e060234395457f8b2e0b1a2acc9cd0a8e229a28ec51d0ab201f400c8015002e229c06e80b3139a05b4044c3e10111156628e80da8a9f1bec04687248a8f06e416a451d81c600d4084437f8a060dee2ca82c6865f05640cf41b5836a1d52162c2d700250a0e28985170ecd08f61348202845314d42f341b58a261cfc39b82090e9d049e2978606823b0ffc2ac86190bb903b65ed812681d70fbc1bd407d82ae02e405b8039006e04dc075807d0116038c165814704521bcc12b870d000200140018017049e1be412586fb0a2e082408e854f0a3a151c07683b50de208ec11e81b509160f9438242098546082211ec157017202dc01c8037026e03ac03e808b01c60b2c0a382290de6093c37c86f1050e0b12114c23b0032005c00280030002094412a824d04b21da43ba87730ef6035c3bc848b077206d413d811d0a9e14742a3839901d906d628b820b0b1a14b42cb8605058e08a425f407d847a04dc01b8035002e005400c80b9016e00e401d80eb17ce2fac37886ff0de601f437a82830e0206d414582c587d61c3a0dac1b517c50a0e09b8037006a03ac5f38beb07d21bc203ec1370c7218ec0b6807d116908f601a8037026e2f9c5f586f9050604dc01b8035002a00640ab80b9016e03ac5f38beb0de2160438283df07d20fac38487010e1e0b1428a8491047a1344278861b0c3a14bc29885d10b760dfc1e3832e86f70ec41b283ff06f614de2ee85338c32173a11ec2a1000a000c00086fd023a0ac415b854f0df61c4428e823d0a26151c16380ed0b3a0ec41fb85330bc60ffa291c2b30afe1bf2162c28305422fac01a80150032055c05c8037026e03ac5f380e3000a000c00082c504f61bf408e82b1056e0acc2a786fb0e222f3c28e80910a8e03b41d883f7094a0ffc2ed85dd0a6e14b431185b90a060cbc1e585228b0304dc01b803501d62f9c5f583e50de101f603e80128aff0a8415c82c10df61c44199c51304110a0e09b8037006a005c00a8019017202dc01c80eb17ce2fac3788283052e1bcc04583330dea0b540fc870b0afe06d41f48700836b10e40da457f806a00dc07180390de61bc414b83330dea09f45ee4333852e07c416a4283826e00dc01a8017002a00640758be717d618e43788283053604bc0ba88b4836b06d419985810bca16f2141c0b7006e04dc0758035002e005401c8be717d61be437886f305aa07c40fc86f50e160a0c28c83e507d20fac38287010e1e124422081b509ea15fc2fc861c8b2b16545f7c6250c452fb6305854697d7038c045814897d3128c252876297cb299c1e38a5e841309ec11e81fd058e2f941044be781c604225f2c58d0c32165a1ccc5170702173c29685dd0c0a0ffc1cc84be8aa317fc2a84be3883a1c2a5f0c47d08152f7e14a821697bb09c40a381090df91dde3bb82550df92f6e2af82c70a6616725ecc50908c12f5e541840d150d2f56549840d152d2f4e158827097a310a42054bcf82121bda5e6c553172717b42bc4b6786222d9c0d3453d8a7a182c2d74569972615a25e5c313179316c42e246118bb218425e3c09b1782169a5ddc28d17752f1604d8bc38ad62f062ff853e977f169428e85af06212ef628384ba97771454163812d0b2e2ee630c8558976f146423782c70bee17e42cd4523800a000c09185530a4616cc18a47d18b8a18362ff860c8f7f0044180422796ce2daa075c0eb0072072c0018001043b2ed40d240eb807200dc09b81cb01d6089c10e8221024a02dc0ab8015002e06ac144812d0ab2157429685310b2e15fc16381b50f7e103405980170102003c3e84bb596da15d23e8c7c30fa22ece10a817481d70014000817d01d62ec62b685498bda15225cdcb9b05e916ae2ec85aa975f0c545d6cb6703512eae02c81cb035114ae295857c975315ec293c00d0a4b149c2924ba7862a2d9c5aa4b5d96ba0bd25d2c52b0ae12e8e2b882f9174314ac2d64b9f8c1614f25becb7d03092e761d080fe973716ac2ec856e97330dac5cbc2f9172b16945c9c60b0b8516c62ff85b09723088c1014b8f84460e4c5c24b8d84022e0c1b445c98bb217225c5c5ed0b8d2e260198182970f07340d24b8586d6080c5c1c5c90bb216225c0c02b03a206125bfc18316fb15a428e858304052dee5a2858296f3081c1004b778bda161a5bac31316e700342d88b718bfe147a5b7c06301592db65a2818096d701841894b6996ca0c525b3c57b16cb17642da4b6380be0c525b0c33d16bf0c5417c8b5d96a216ba5adc26704052d6603180bf01592d5e031801296ab01740d44b538af606a25a8c60b0b4915de2ff8576969f00cc5a44b4d87420dd25a5c1cd16822d260c28b478aea2d16305856896870cf417c4b4180ba07340d44b3f81a20daa59ec0330309) (ReplayFast.packedGroup 6 0x17e42dd459d8c1217422c8c6190b21154e2f685528a7317fc29c43ff8bce0ffa2cdc5e107fd16662ef83fe858f167416345298b360b1a006c5290019146e28d800c828305440a0414382a2050a05dc1570175082e28c820a863b0b6418e437185b60dc21b7c2db06dd0bfe16b82fe85fb0b5c17e437385b60dca1bac2db06e90c6616c831886430b64190431b85b20c6a18fc2d9063d05c60ac817082df05640b7417582b205d22b9c2c70b3218242b9459f8406161c0d34229858e0ffc114859e8e170b1c2d0859e8e13080c0d485879726161a383c063017e0212180c2d7069e0c02381c393078a1c0c00380090e0b0c545e4836a8e070e4c1e2870300162e62381c393078a2d7a0edc0d3171d07660ec82cd03b51c0623d840a811f00cc04746ff81a60d9a308c481081516d626d86110b691486290800c8dfb2d442c146fb87920da237cc2190716177237bcbc5030915062ec85408deb0f2459f451f8a3e0032300c5ed0c01183e2f6860e8de70be4378cb510ae918fe0198b9b1679185e30b85a68bd717fc2f5463b96e60c5231cc05f0c4b0f2c18a4623830a149600685250add177601985dc8c2f17fc2f5844e8c1706b40d3460780c22e9a2fec4db0fa20daa2bec57d09b6164c30945fb85f2169600685a50c16146a2dcc60b0b7117de1118b7c8be713fc22745e98b5e113c2f1c60b0bd117765d181848bb70e2c17c45d780c22d9a2e3c32b0362089a2d1c2190309089e11381a68b2f03441b4453f813600345b8853e8b2b07cc062458f88960c445b285ee8b1b2d1c0d1446f8a3211ba2c0c28d09e515c622d86148acf106420d80488a3b05441ab809509430ffc28e814284ff054c13f811302510f360a083cd0942159a096c153051201ac096419188f60b6c1c38372818303040c880488a8b07245db408f811e060a0f3c5fb0bca151205dc1e706c202ea291c5230abe13d22b1c28d09ea04a42afc61f0ab317942af454f88ee102a2a6c2d70815152e16b847b169914d629a85668a5f09b40d3437d8a5e17441be4543851a14de0a9812c8a6718242a545318a6a163a08ec153021a0fcc08e812a88e30784238452d80ce004a291c28d0259082624382088a3b116c2ed44a38a62150a250c5350bad122e2f9845b8c4a158a1fcc4ab0b060e6630585fc86ff15b45bb81fe8667041407e42a9833205ca14fc07b00250a4e1e280d882e705640b942858a6217da141c0650025082e0f3836108e1082614384f4836b186430b413f890a0ee4261837d0a66181209ec5d90b4503b629a854c81d7016c18840d984d2035e0698b8481730dac05bc00d0b8e17b4290408f8ae22e8417b4089874200e203ec3c506d100e616b8300806f00ec01b8039016e02e40ab8019002e00d45f5808900fa023c06c808b0552092c04785dd0a9e160406b808d01d21ca42ac872e81af023c2ee858104ae055c37f870d0a2e0f94382855907be1c1c0758708811f055c1288255049a096409e813f011e035c3c687930f3e145c10482850f35035e12c824d04aa094411d80d7036a03b42ac87910f4a1e8c28b83b909160d52076c0e90f161e5c3cc83b901d906d63d0878f0f2a145c10482850f3904f612c824d04aa09443b987750ef6145c10482850eed01f60448beb007600dc01c80b902ae006401a807d17ce0366379808f0e321c5c2f183e50e360f7c2ac871f01d61c7203ec08917d601f401d8037016e055c0458019002e00d45f380d90dfe0234394813d052e07ac16a82b90e7e08844ee413d836a0e6206cc035003202e401b8beb01122f9c071820b053e023c09f813d02ae022c19981eb065e0a5c07182d505820acc15c841f05060a4c3ae87510e821d6c25180d90eae0ee41bf83df0eb10a0e14b81eb05aa0b0415982b9083e0a0c1ef80d907f21d143b187650ea61d7c3b083b917d20dfa1fcc0e90e8603ac3a34333811a038c0ab85950ab21cbc06c83330e590d561ff853707010cce1ef873101d6145c20f8732853f055c04583550c720ccc3818293053d0cce22d86fb03d60a5c16a82a105820acc38886fd07f2107c38684a301b21c141dc833306ff144c26983ff0a062fbc2ed435582ae16542ac829f8e0e107c14f433387be1c2214fc70d0a2e0f7c38480eb01b21c12105c035002e006405c80b7006e2fac0448be702ae022c1bf813d027e023c28e81eb065e038c2918333083e0a4c22d820a85270bec1aa82db0751082e10587450ec6145c1048753052609ee15982d4841703a43a4820b05aa0b04159874d0e7a128413d83df0e8d082e122851704f20a7c163874b0b2e121c296858d04150cce0f5845b0e820ccc20f875b0a2e08243a8829305a90cce16082b30eba0ccc3a8452383d60cbc071863f0e720d5439d80e90e6a116e15c839886ab0bec1d483ad06aa11fc22d840a8a3b038c2ca808d02ae107c39985170ab21cbc1ef83e50e6203ac396427b848a145c13d437f806a005c00c80b9016e00dc5f5808917ce055c04586f906fe148c1ccc1eb03a90dfe07181570b2a15641cc427b84f6134c1bf43b585260ac416a43998df2107c38682450e0e0ed41f2870501db122c1cc408981120b4c1658beb00fa00dc01c80b70116005428e80ed0de602340ea87128bc7145c28c872308321c82076c23b01160944126825901da0aa616982cb03a9)) (q (ReplayFast.packedGroup 6 0x71c19d8239081a103c019839300c211cc0c38197032606042b7856b16ca17242bb85d1034a06a421f825d16d60efc39189f888e700cc1c9842900c205c40b981ab052a06942ba8b5107321c543b585a105f2088c1818337084e109425e825308e6129c27e8467125a074c16a438f82b22eca19dc1c70472018419d840f081a2af41c781870332065c0c98849004a06042b7856b16ca15dc0d281a9087e09745b583c1877e1c8a1c7c34714f90cee11c80610bbe103c2068a8701a6088c1c7818706750e4611181fe871f034c111817f0ad615b42bb8b77034a17940ff434781a6088c19dc17302e208140d5821f83fe161c0d241c7838e1cac11c821f081e2a040198061048627ca19cc20502e5090e1118755019e099c2c1859f168a06ac3948182843f103c55b41c78e56071c10f81c904860c962078a8484870e4c11c84cb0446103c2068ae1048611e419c85c306490ce60198b51168a0e6417c833b0bd90c9611180d300660e4c1b3836b06ee0f04192820503fe160c5a283990bd90c960b9849b030e12f40c184a9045318042b6421f881e2aea0e3c239038a132c214840f081a0c940e581c9038e0d1c1c9840f00c21f3c3e689dd0ba21bf430c85c30b8a0cdc19d8339065610fc5a887150aee069c2cd821f04be08a43a8434780660e4c069822304861c542c185c303fe1bfc1b58205076e0f040b98381030e17340c18bef0ada11b430084aa864b103c11c872b00c21f543eb81cb13de0f1c06887630eea0c4c19283470ba217142e585770b16179c53e4347871e0e441a347638ec629f23bbc12709851dd62078315078e27ba3b9c1ab02e11dc601781828ed70e4c2cd472b8e561dac2078ad08ed708e42ef8769881e1d9e2068ad28e5708e403087670396103c206894115c21da406088510ed61cac30c89f68ed700942d78b45042a05cc0c3818304462a12060c3090eca030423a476985ae05641958b5711b91d9e11c85df0396103c2068943150e0d3c111803913f20e2c1e3826701ad08360cb820d02e501d60d880748ecb066418484248ec716dc29585b316ee1d8606785e689cb13942db475f862210e4225443384ce1c22218c061086610c421f844b034a14ac2f8475d87420f443a6475b96ee14823acc48107a20dca3abc577034d189e0d384578b0e080211cc41108ae08e22f6c033167a060c0e484ab09520ef423682470c4d115e207840d00c2115c5208a25044606441df8b6b139a10fc06785ec88af16cc5bb8a250eaa273211cc40f0822115a11bc239059608da3aac0cf04ce2e4238ac033168a2cf40e28714879b0fcc1e6445788ae28ea183c38506e508a618382288ea70efc1c5874c8ea31d4c3a8881c8ea71d4c5ac88a704ce231a3a9c91104ce24b23a8c26710751d3e0e5893c8e9b12041ba474b882227323a4c33d177e2d0a3a3c0d313951d1618a874397920da23a0c40d124d1cf606989dc8dfb0f1c37e47378a8215ea38cc0b706cd115e22b84110b1e1c6439e840f0e6d10ce03084328e7b0734030838b0726103c51b8039066e10ca38cc4570822163c0e68061064e1cf421f8431034a15d42bd85e30b92112c187871906d51cf619381cd00c20e2c1c98a3705fe0c244158025087e10c40d2873d0ae9163e2078a3e89cf08ac017818488670c442c785b70866139629581a48803139c20084e48e7b2d142f18185094a112239cc1cf0349115e39c841108ae1cf239ac2230e11115e39a8739082210a41c58393081e1034219843d146e290416b803908f2102c27b86e908ae1a6a39fc40f14491cd620887390e6a1cf6207843f0e6f18644e6473583960e2c1c987350e6d1cee19b813501611ce62088061081e27340688a25044617b239bc40f146d1cd601c834f0e67103c48d4717968e069238acb5107321c5c17c45a9866e1c52121c22301a6166c04785a916ee2e2c30081ff0dfe0dac25584a904860f0423683b90c4f130c09386268e63072c01581848b7f2d240d2459b80660bda1a3c3470b7e166a397c4250842095c264404b820a012a396c1cb03491cae1c58039066e0c5418883c7064e27da394c18702e11c96293858903fd1c8e23c842909d613a428484f905a9181630281b509e11c8605a80748e3f00c417b471d86ee081424d471b901a00644bf471981a6289238bc33709561c5627e84668e270c54388c38b0e1f0cdc01c470d878e0bf417f833707161bf618a8bc90ba118661e385d117922daa011c0230a4d182629d857a8bff07140d245f988f213dc2744539804202d400a851f0a7201d22e9c0d300c2174a2f6c2670b3d179e1338201034e179610281ab02e9177e21482d70bbd1476156851c8bc31bf417b45b98b72146a2d0c02d0b41177e0ac85ce8bb306ac5d945d3878e099c18a82030b1616da2e8c3c7167d168619f82f88b0312ac1b584fd077e13aa1e6c1510799148e0a985228ac7054c2b1413f8a2a04fa282c1531775140e28a85808413145c10444718a3211c2261c5170985130628b84c08257054c095412982a604a225fc5130a0511b6289850482af145c25f40bd82ae02f2235c51908d9055628c846a82070554081410182aa0402278c51509e113d628a84f489e7145427945618b4215822c9c5e50ba500362c9800c8b17164c2c545558bb2155229dc5d90a7516fe2fc85be8b77) (q (ReplayFast.packedGroup 6 0x6cc29c4c3b87b60c82610c05f18412fe602f833f18762fe262fc2b502951cee0e2873a96f30cdc0584587835e099c61c858716f1317613481a89873017461c471f8062169438f4b5d96ba0c425e5c05f078e2f2c3d0c3790f41316e00f801d117131660d881a68bb70cdc2ed4c578a0e13aa620cc4109752ebe38f8b95175d3156062804498a70144293404f809e149a628c37f0305313e09185550b112f1e0168bc705e931360188343039e04dc39b4c4b8af61cb2624cbc10135311e0198526988b00b402b8526988727f41338a8a988313f42274c3f817e011261dc02d187530f605f8080972f2e5c1b34c3b80ae003261cc267034d023e111808e986f009c18282f487f308941fc46138b16184a05bc3c700be02da15fc2bf02951c7e1ca871e986b0e2c17f4c33852a06f2618c217052e0372617c125024130b612880dc985704c406e4b8397060d9a614c131010d309e09880e0984b13f425b4597878e165a611c3c704ce1e3a610c3c706252ebe0668bae983f0d2460ec32107b60c7260dc26d16812fce1ec83e1063d1e9610387a48efb0be43be836a971b2fcc5c642ff86120bfa5bac3c700be2dd260cc3a505fd305e1c58bbc982b0174133875b16f1136e10184db043213f425d4c1384d60f243c74bf7869216525c9c0cd00620e545fd8b92816f02dc1b4476180ba1d8201bc021006d2e160698bf68e6f016439b4625805e2e1203ac05300e9179e02e85e68a47017431243b386b20eca237c28d0a4507860f0846e8df7092c37d4bf582b22fd2113c061044d1c8600a8720982310a45f045638a2a158a5f5c42917d52f9e0338be6971b10b45c64bbd88fa2ef25c7c47d171d303e019818087ff0aec1ff4c0d858614320a7c2c3029d302e1cd82f688df111c2374bfd80be0f1c5fe4c0988fe0e7c1ba4c07869a2fc2602c4ff0955300e0cc817088471314211479787261e5a600c55904fd203640682c68c0b071405444b18962102a157c3fd055d130e30284c28c4b07342f345b580be09ac1e5862509fe16d22fcc3db0bf11cb602c872c87ff03dc0a543b387660fd41ff4bff80ae033c0064bfd81a602e25fdc05d00190266019800c806f016c1a0831517f616bc01b8b9f013114f61a081d10a791cde39b81a88b8f014c2e34bfb80420d0431d4bf98b6e0c525fbc5850b8a08041b4820506ee03825fac1bf0d052fce2408b4897e310ac19047d186d21f4426c4beb8a0e117a2fbc00b000e17da5f4c3950442035a5f3c34b01552f8e262849897bb0a342784bcf898a109a5e4c75b04052efe19b80aa8b2b0c2417e41c38b2a01120dfc1bf05a2070a37dc24902e5151e06886fa836f06dc2a34bbb80ce0d2c18e4bb388560d3418e4baf872a0d9a0f6c2c3029902960f680a501891d161e28744832b06540b94bad82e20a540b94ba7878a0daa5d1c3c50e092e861ea874c97370d0418a453d862a14f404d4b9983e20a4416a4b938b960d9a5c7c50709692e361ea831e970b0884065852503052dc621485ce96d30e8c23f837089670af4259850c96cf05640094b5f83f6031a5a6c12f01b518261d2803880eb06c403a86090ee92d261ed83e106e5249e098838510df038406e827784a2042213ac275059209da3d3c02d05e91df61df8337064114b616c852c834711cc0d142af855e11b23b6c7a70eda042c3be4047817e011a406c55902511f5e110802f16f91f5630684d88f9f18342bb81a7088213623e6c26d03511e96065822103fd1e8e1d083748c0f0f2c13686068f430f1c1b4479f848e130a3cec05901311e6e5a882f48e6f1cdc04d4799867e00b45ae80ea8e1b017c3864797844617723cac061175a1e1a3c9cb6516d51e460308bae8f1f034c5c644e580c213923c6c58b16f10ce60c3833889cb1394188478b826e026a2bec57d0351082e0e8802b0301079e10581e701751e265b4857a8f0f018418847578eae1712390c04f0e411dee0698539809e14e218bc31700251de6029859e8eeb014c0d2476380a609a42cf429b853607023afc025005e204239ec5a505e91cae18184248c330304030840f087e07344f98a810bcf033c2f3443f8182103c030872b08620cf421f89ef01a2179c53e443f81821cac21883370bb2103c11c806105ae00e417e838b061210fc30c8911103a00943af88a7036200540d2857b0e7a149a3afc15916ad1d460f680c68e6b12f4254443f881e018421f830f034a15ec2e485d10e7a0daa395c1cd01811ca619e83108e47073438ac33d08611bf60048b488bdb05c40b981ab040a189a2f3c2670e6917661a081cf08610e4606983908b6306d42bf43258bd616c42bb80610682073c3af81a4832f2ea40d340c18182065c192424383321d940b881f508e9030611c819700c2103c4fb8243005600cc0128941157603044284197832e120416d823902b22f422e6c2250196080a239c1ab0e510cee19b8088838f052c05841978472071c19d819702b201842068b2d094e061c0cc847310dd129e10a817287830a540f482d4832f0cec0e3823900c2103c3b485df156e129c2b7856b16ca15dc0d281a9035610fc12e817116d6065c0c983c0894f2cf41118a80868f0f74271433b838e0cec11c815900c2103c2068ae1068e061c0cc885108e700940c0856b0aee11ca1a3c347150911ce2ec81a48677) (ReplayFast.packedGroup 6 0x7861ad81e08f6b105c06b8cdc8893146428984488ee7072c02c86228e3b0b5c5ab4719817e018c1a780ab057e2d6237fc065183d1aa620788308c27103c4a5458d881e292a276c2d9193d135e0e58708896b072c3eb439182b2153a14ec1f1053a070215ec1251a1906561a4803881af034c5c98417081e104c0ca8d150032034c17782ed0e860e4458a82bd0b1a035a15ec417081e104c0ca8d150032034c17782ed0e862c541c88d11057a1efa1c8cd1715e10af606982bc862f104c172c40f15f906560698b93032a104c207841705ca345400c82ef10ea20c468b877101ad0b960ca82d90826103c20b8d1500320bbc43a84d71062056464f8878857b0f243094195882e065420982bd02b206640b98d15003a0bbc17382ed042a038c11b803505ca23ec112831685cb034c1c842bd832a038c11b841700ba00d420980d3057a345417782e705da0b9418480d7044a1aa418b42e581a616343dd419580ba034c3b98417081e104c02e819505de034c17286ff07160bfc52542e58b96162c17242eb84ce2eaa172c22116b50af60718c251825065607180d305ca0e2c17f89b108ee131425c84b5057a08cc124819514950b9606982e50332344c0b942e5806a034c1728477098a034c0178c790e3a1c62172c0e3184a26c206bc0e3046e0b5c00c801f04420b9406b815904ce2d2c1758b710487090c43e42eb86c609d41eb87b507920f1c59142e58442006400f801d01c613b442f837705d60b940ac8317042a037c0b982550211035e06b8a5c89db034c11082671696080c2c485c909da1bfc61a887c90bf230c5a58065183e29ca3ddca5110be1dce11082670ee50c5e16b859506120c5c3dd4c25906a2fdc61248fb94ee23ec0ac8065058910ce02f84329a2f292c681885c9a2b034c664461389ae0ddc3094d13840a31e2309c26b0c2531e60178c789a23099c16b80d304422d2c10185890b921bfc1c582ff105a21940ac8c109a1f13145c74d0d840a0382612cb4b14e1304e527801f13611efe00f801914be340c43544ed8692034c1b486ff077e0e2c3df8bf089af131423b826b0792034c2a38c130b8a172c102860d0b162f8c10184ed0432309426b4c9d803220e261dc0671875184e23b8c9d19f6081427682010c261362685c34b0071342617785fa8897112c38f4d0784461cc2653c5ad05c61daa5cac2671a011cae0198367172a0bda38fc03316a22d1417a872b181d096e5d78031072a1c7c38c419d833a096a651c22b0e6116361338ca2872308841338ca30406294442f8585033215dc653817083fb0e4c2c683670b86172c5a2858b03fa0e42682c40f142d12f62548303097a109a681c199094d340601981cd034507f610281fd02e62e0e0c38b888b1b0e4c5c18b908347163410282010b0616145a28577034606022c6c17302ea061c0d5858d03011356289851509a933fe21381f908e92e4e5c98baf85de0b9c5d74b9380ba2e4c38fc2e30e3d33f6215854e97c711dc5f147738b3e06643b94cfb88ee131424b49b1999226c24d7c40f135d14be02e852e95eb0f2457a4cf7881e33da67cc413082e28c267bc413154d33d60c38bce96c70f1c5b14cf380323282678c477098a318a677c40f13c933b60e287cc99d71c3c2f9472b830e1caa674c1cb12ad339e125823499cb103c5364ce3803220da670c417081e104c5354cdf882e3372225c4690895337620789d499b713842748cd9856e09c266bc02b00ae33562928b8099a72d145c04cd1826e07443bf4771872e1bfc110877081af0f1c13385d30e22035a610c40f1841333e2098a789117014c4454ccd80be015c4a640238032008a665c1370245308620b8a608e870f1c3a18c209993099c02e8bc9805e08845e44cc7881e104c5094cc5839e06a2632c02f04423192661c06104d22f22632c26918c933061e282690f2132fe2098b26997b07343034cbb88262572590c413164132e60308314996f00946414cb5805609a402c8c7a937b103c20989bc996716cc2db8b770a561d82658c1f3186532be0e681af00ba06923e6c05d0f9932b61368baa8a93015c01481370a921482625c059189531be02b8029026e31bc2904cab897a126a3b8c5c30b962d142c5877119530ce41c84c53803a314a2a4c54901dd329e0d58c38994b131425b4c918af63242641c5210a4e320a651c39717061732315c477193914d629a862a9943017464bc1cd0a4e15bc2bd8c96993f10b45f04c9d898a126a10ec215043a0e3a64dc5471903171464085ca843b05cc0d58187043932660e68c97834a11cc0c04c9588f229da649c4c5096932462c48760991f0f2c1894c8d87160c02645c3e3093132261a78594990f0d2c2ca4c858456060a641cb770af61d82631c4b918c612d2288c2b70a2131ae2168c6a983f10ac60f4c818aee162c3b047358e6a126a308c42d0c212d2e017826704422d2a311c02f0442188a63fc05d168200bc5d44c7d874a0c02625c02b189531ee5d48baa98f308843924c7783a2026a63ac1af0349313e627820298e70f1c2e585b70ba20e2c01c833716c5157e2af8502889b13f42264c4b8a4e312a638c0bf010531ae1e98c6a98df154c091470d86121c32636c267168131ae19a831e98d30ae40ea4c3b97760d2c61d4c6784422e02632c1cd16f9318e15e850e98c3)))) (q (q (ReplayFast.packedGroup 6 0x101420483bf09d20564323865f0c9e13440fbcb3714f206cc47e413f877e101420484e906e603740ac8b9303d204fc323865f0c9e13440d78b36827f003c08681130cce052c07980f1027d07a65048a0d078a288209fc6c10d7e1ad435b86a706ca090409f41e7835e284a05ec0a502b20a641f580bd185a085a0eec65505ba194a05ec409014a0f741b983e709ee024414c83eb09061254107815901ba02f4202800f063e34e20abc1ad035e22aa05ec6890dc21b5c364865905120ee403981530a6e156c2ae8559024e1674142838105ba1b140ab8273017a1ae20abc51705420b34021867703c6091c163404380860cba05ec2d503ba02f4123867703ee07e40f586350dbe1a641af843908e102f628b82c702ae0a8c24f82350d5d02ee035806d0d0502460ac80bb01220f9c1f58d4a81770a54052815917be0b4c1288c2b0375024605280bb077e02443df855e812305646198cb10b320a5405d848307de0b340f981f1017a024421240bd8c6e150c2ac861f17ba132c26882730c61024605283ef052a102405d8599196207cc0f481f10abe079c19a81dd059a054c1df8373090602442a1855d0ab2128c30f8bdd0996134413986bd06c2350405e4091814a10241df837309061b64374851906c20df436e809105f6108c1d340918d361ba4202815908c61b545b78091088e104449241e782a610241df837309060d6c36c86e90c6e1a6c28c836106fa1b7421286e90846079c1d3809105f61b52658c3e90b3202940ac8409092e094c61982cd03d207c43248645084608d40bb864c8b3305640fa8c32817702ec2cc83e907b619622ccc55f026232c205dc12501761b8c1ed8cb10abf05640df40bb824a0fbc0ac85430aba06fc61984a319620b340f981e903ea0f6c31a86990dbe02ec045808d029a19aa1f7c15900d206fa1bec3ef06ca0ec41be8598814b05642af8069037e02922afcd470abd353620b8bca9a8f0f941f081591a8e352e65881be9a83132c0ac84d117260634339455f87ca0f842af8cb1801e05640418cb1010d157e1ec855f080a003c5f983771a81157e2048306814b157c1f2864707c21a0c036862f1a8e0f64344800f010e352c194830f0d0a029433d81cb127e028c331810d13e9352e0ac8405001e2fcc1f08d470abe1a0c69f8d49882e2b126a3c55f07c60f84341843b0d1d35162088a388abf003c1f283e1010e0f641f1840517e60ddc1c483850abe06c40ac81af1847103c45a455f801e021c102855f0ca6308c6a1c159035a34fe51e832914ad157e0ac800f010e0a2469f8d4100e61b240d68a6114ae0f1c1e2855f025135061028c2391d623bc4668c23115534fe0ac86cf00e622f469ec41511e934ee0d68b929a732e4c20b8bae9a6f236c20b88bc9a6b197c2208652838723ac47788cd184604aa03dc105038601ec0224bc58056139c09b8bc49a670e846974bb1805e06145d880ee8afb13fc13681cd0af903ee08280fa9a632c541038a5698af11f42148c569a5f0dc41ec83749a5b105c20889f4853f0b5c0ac8c0303320a7c024c309009134ae2078a6093c7283c13489e29a5300ac0e587369a4f103c5094c3b885a30ea5d1c0d300b60cfc5d14c0780ce301a692c05b067e169601685a50f4d348e0e68b529a43149c2c485cc9a3f01cc0904d1d879631ba5d9c06717652d4e2938b529a37099c6264d1986822d8a3c4c7891755345e0e585e696bb0cf45ae4d158e5a1e265a38730834b1e240d24c6f819231ba3b8c0cd0ee1344e0e58c0e8a5f2ea42974c79819631e2688c003000216fa389c71306d52e660b98b9902e9343627d83dd032105b60b6849c95f709b413489ca95eb10a423a4aed857603f40a44a0581fa052a4ffca0113fe2bd45764a01940a2bec1e58a00940b0f1c1e28a048ccf199433380128eef1ddc30d411f878e047a673c2bb19cd013e015804e999707c414d4cab850a11c2614c065066a30a222bc26708ae30e264fc0d10a4d31460e68180986b099c2bd8589187230960b382008eb71d5402e875a838704140e14c1581a600546254c1382ea05c4102818718a1023e1c9808e9633103c58c4be580ae03246654baf975e2f2e5e583c707922b325e5cad707962b0a5d7c9fd13e60f144f84b9396ce276c4e983c513a12d9e5f283cb079229525adc5e30be52d664ea84ef13ad2c8e0a580a8915b07ec062487d88f60dca42fc05506520c4a3dfc13107d91ed615d82348ee30f246374695819a035c3da8695080a10ac216801f003a000c16c87710506217c63288c48ee3007416c828311591a5634a887d0f6a0b645d78413081e0bbc3b887be90fb1a540ac82d9050621f24d8c40f10f1252e207880290fb21f43da8019003a035c47dcbf70fc521f634a87b50006007406b815905b20a0c42fc02f115a0734209821d115d1a563da8baf0f6a007c00e80d70d2a273c3eb8c1e8d2b1ed400f858d0f6a30ec06b801d003e0064173840f106207643eb82d9002629a40e683090d291f5e03288a284b7085423c8caa82fb033412d416f82fa06ac0c3816e8f7f2bfc1c88afc8f6b1ed406687bf009a0b645b347bf8c4a0ce463c477d8b5a172c3be47bb819e305228ec3fb0a3910ce06784328e8703443a147a181a22f2a308c0d10f4114f602d853c8b0f0b64308446f819e161a1adc51508dd) (ReplayFast.packedGroup 6 0xa2c204840509c6044422084f50c3e156408781270cc21b0c039811c824f0a2c26780f381e6193a087c10f11f201cc32741118d661b44267810f0362057a087c159023a040e0d68a6e81e701cc29b40f184ea0a3c04880bd014a010c1f680410906132c26f8271059a0ad415980f10d1e191c34886630cf62f7430a8bef055e110c22284750d1503c614780bd014a010c1f6827105660b341508bd307a6132c06e8091001e021c07881b11a86194c36786ab0d2e054c1448503017614540ef86210c661c2c063823f007e19d2078c28f017a029402183ed04e20ad416682a109be132c0208091001e021c24180d51a6a0a2429b85570ab22fbc30f80f117ba1b3a078c43908821ba4376866d08ea0ff4221846c81ab056469b4043881202f40528091080a0a5c1f483df0262010c037c27104ea0adc2704043880a003c18f840909d2010c35c867f0d6607740468d4311d60f2c47c404388120dcc021868f021e03c2021c405001e0c7c204837302b2010c078806f1a8634ec3644043880a003c18f840906e6056469c8688808302f404880a502b2010414b83e907be04c406a8217059608ec129824f04e2010c34786890c7a1a1c33f868d09a20eec14084850985010e202840909d2003c18f837302b203cc078810f008601bc30d8d430a661b1c36486410cea2e4c1dd818d0205043e202800f063e056436786e31a8606cc5c940f1880a003c18f8159023a057c07886e308222e4a078c44101e103ce35981dd027e350c47a4043880a003c18f827d008601bc6a184f301e31344364406f880a003c18f8159036611045c986c8808709f408e812709de057a020c159017a02440528409001e101406e8251042e0b44147804109d2138c1ed808700861a3c36c86cf0d82044421c86e908ea11540d0869a8087003c048840502b2029406e8251042e0a3c20480bd008213a41ed808700de09e416882c90086187c2ac8543025202ec07980730d6618cc08580c701e219a2079c67f0c5e042c063866301e304140a54043880a024405e8159014a03741288217051e102402084e907b6138c265806f05a2140c5ee80f10d061a1c21a84850d161a34021847481e3110421b86c70d96121423a86cd0087141c264404180de054c0878159014a03741288217051e09e416882c9017a0244204800f00822d241ed86e30d121b5c35c8515008601a404085370ac203c4335810b13c6083c5ac81e706f213bc4fa40f182960534051810501e600e436986db06160ecc36240438a2a0564021863500d6079409685590c3e049c0fb810b0cd6052c08280f1033e1abc33b82a3047e14120fbc8a706f222a2021c153018e041401f8233029619dc357866b03c60a8c11f810b101901060ac80a501ba094410b828f017a024400780870082010c0ee81b102ef05dc0af41dd8d821104359417782b206bc13488b282bf05640d788c4824f13c413488ce8087010404880bd001e021c0378159014a0374128821704f20b44341868f0d0e10d43458475018a14dc2ad812702be0b743408043083219bc34683b9090a1e7a0afc8df09de238a062c68302b201b4196832b0c5e03145d98d4480830244007808700de056405280dd04a2085c14782d102be1a0c343867f023a01b431780c700821a0416e8adf04d22a0a0afc091017a003c04380a500de056406e8251042e0a3c16882c902be1acc35a807311ea236c466813f06f213244778b690466227411086a682bf047403580730c66031c04681050216052c334411d91f209a4466406f821e056405280dd04a2085c147827905a20b2405e8091001e191c32c865f0caa193c1ed8515010e194c69a811100de0232088c3d107a6350c47a88db06f223ba046c15902ae2752037c65301ba02340ee865100de350c47c826b1199023656f826b150501be1868653080a010c32281e30222190c0a882a5011a041402082330c5a19341af806f047e0cc42dd8528811b190c063830b0c5a2f9c03781d5111a02343244111829605340828bbb0615043e0ac80a501ba094410b828f077e101420480bd09d20b441648091023a07dc08786870db21ad408984d1041d043e12884c9080a056410b828f081202f41df84e9014a0dcc048810f0d1e1b0408989e3041e0d9426986dd095a1bb2087c251099210140ac8217051e102405e83bf09d202941b982d10592024400782410cfe091c088810d021e199c0a5814d020a03cc078819f09761a9c339850f180e2e4c0af817702f62d4a123c159041e13345ac86c303ce12b427786b706ca282a120c48d048d07de1df8405081213a41b980dd02b2191c32f86550c9e134410781190c86052c08280f3033e195c322836514ce0634438411d82b2029406e8251042e02f408e81f70cba197c242865483ef029405e828f027e101420483bf09d20dcc1648091022609fc2ad812703ee1a3c37586d90772083c26986ed0a1a127c4f183650dba12cc35882410981083e0ac8a17035e276a0fbc15909a2285c4ed81af0d0e1214346413f8d821afc24286b4823b056405280dd04a2085c14783bf080a102405e84e907da09e416882c9012204fc19a820f048e19fc36086bf0d6a14541dc811d0d8613340fb411d801e10141df83210a1e0d3422980c5029a1af4318866506c201ac08e42478226288413489e8841f)) (q (ReplayFast.packedGroup 6 0xfc0ac83270d9e1b24363849114c60f1c4eb406f80de01041f180a187d60382037c03f00821024007840502b201bc05083e907be0c7c35083730266336c5c940a1808201bc070409195f6056451a826713b501be01f8041081210140ac83d907ca024434e806f09d2099c13489da81230104352804107ca192c1f0869f007e003c0ac806b0cfa021c220807311790236204840502b213a45c940838082309a037c69d0c961a9420484050d4213a408984d113d900fe208803e80d315ec2aa8120807f00fc1f48405001e0f7c18f840907ca0dcc02083eb093a05640348131037e02841038d31164e23d450981ad078e1a22034c03f0082056409881bf0cfa06b406a403f80820384048808d008200fc352800f07c20f6403780690cfa021c0d68d3d080a003c5f98377051a120c1c184f50c3e15640e1406f8d421a9420484050d3a13a408984d1142d01a6204840500dd00fe02080db011a0104204803f0712127201fc0690082003c202815901c22fcc1f0803f0142081c6988adb11ea06b41948bf4807f09540078087010607c401f832e814323340d6813f17e9024603480410c960244046865f0836107432e8651077a091410484870eed0246020864b011a197c143865b001e10140708bf307c20f6432980910cb20d7416482d1014617d40da84f309ea1344103864f027e0a4405040a382aa11c422181d70c910246020864b011a197c143865b00d2036c070838904aa0f6432c809104ea193c2688aab040e2cda048c65306ba197c2048405099613a427084f3056e187416a81eb19561922034c04100d20f8c070408d87c60232034c041011a0f6404880690d4a192c338828d02a606240c580a304ea010435285150812101426584e109e60adc30e8621050a1c2c0e4869303ae110c22a846b0d45028e16680ba80d3024404683d907c210140078bf300d206240c5815d00d61a3c32386830d12054c05282b7014602ee1688270814b102420284e104e9028e1438515056e028c22180a50d161154229867b0d0a072c0e483f106ae0c3c38585c106890296221828706ba11ac5db85f5039206d433d84f508ba081c342830f1525028e23a81d70d1619ec1ae81cd0a8901ae00781590522157c04181f3037901a6204840500d601a4050806f852201ba050c00f010e2332034c069035a157c3374091811a0f640208409080a13a404886710cf219143398677022613444f6806b840e01aa048c18b03120f6402081630d4a192c34e828d01460984202840909d2024405085150146196426884f30fa616c2051c51502a615fc0da8bb90a0609b409440a18cbe1b8c0a9811304fe1f045ed409184c609944f6408d80820382036c309183101ae0ac86790c8a01ac1ad826700d206b4339866f052209c416681ba80d719e42b186448087034c1004041881202f4020806d080a010c2fc828f07b6336427040438206010c1368091017601a40464043808601b41ed80bb04ea0244062810b01e201a420480bd014a010424b864f00d618c4050808d83620232050c6b900d2003c202810d0cce07b460682c30142028c25684af0296143c2318a05020a2d7a078c6610dce1b0c08984d101e1042e062806d07b609d408184cf099a1ae2081c0bb012205640d8810281e3056407840c58122010c03683db04ea02ec05e81590cbe1b043718113018a1bb426980f1835a276a062c0bd014a1b6403683db0dc6010c13a840916921b0432f811313c60d9436e80bb012201ac31b80690082125c25684b30a1a30341d582cd01f204140634091808601b41ed8275017610245a480bd014a010424b80910cbe1b6436086e30512044c09589e3018a155c1e1836509a6116c36e86ed095a0eac2868c0d01c60a840a0866c81230244021806d07b609d405d840916920564327865909a2031407983351726099c0d78aaa818b083c05d4091818a03c4021806d07b609d405d8409169202f40528041092e094c241809102b2084c1ad843702161ae4332810d021e30a40d78b928217003c26884cf0dbe19ac373810b021e02040fd82d50582068434c40f1818a01b41ed80bd014a010408e84d1099e03c4373411d80da0f6c13a80bd014a010435c84cd0d8603c667d8c0c818b02ec14580410906047205dc06d07b6010c0208483017a024434780bb017a01b41ed8409008210142fc84e1051e336205dc0bb04ea19fa05dc6890c8e13445ee8c010c3d01b602180bd0122029400783ed010e03c405d86830d1e191c33f812700da18bc09684350d1607ec0628474825b04b40afc15f155609b44f2415f84d2099c50b412d87a604b409f826713ea0ca4503413f95060ca4549412d865a0cac53f826713e1049e04880bd01761a3c0218647051a03c433f800f010e010424180f3099604765ee861f0ab214da079c0f311a6099c45840f384da09a445240bb81e2024405e800f0086021c05283ed0176197c36786c100e603cc08e83d302ed04760ac81af022322d419388b8821f05640ab88a281e7043c04640bb81e203cc35980430ca602f40208483001e02440438111087a0234085866903da043c05d86330142068434b410f84ce2332079c091017a003c0218087014a0fb422080f307a6350c06a40f38082120c145844109ea187c2ac8043001e024404380f1021e03cc136808c8223) (q (ReplayFast.packedGroup 6 0x12d2114c22b09ce08a425543bd84560ef2237c1b118951006207840d082229021e9c1b1035a29aa010c349085600841e9831884e309c400d8015105509c645a80170fd106ee01f81ba84ab016402e891284a3016402e890e83eb007c00c882e8317072c496418983961fea010c02117ee07d41f08277031100865fb832303ea0d2401f842b055a0b6460f86ff07b601341f083e907ce173c010840104e2119a010c0dd04a2022428480210422070412a82d4804308140c58021144a20ac51e88b5139a246c067846f0a71062e0c58417017a11d40e5848500560d7c67c4485823a228c4e5877b103111d61578919058e243a0c5c0bd0316105c0e5892083eb07d41a4842b07c20f6418c446f836206bc45a41f5869210ac07083df07d20c62010c411109e2b6c49f89f500422a0a0c5c18b11e223bc45d88cb08de22a20c5c41714c224840c5882e838316f40e081f508c507c623c84f90931008600b80210f7504ce0f8813288e328a44e88a5501ae260a236c8c1113e2244457801f0ee111ae1c58ba088c3016c293445d8446099c17d445b88fe34ba22bc02d06861bcc0e14455867e1c0a229c22304d21e22223c3930ef911160e88c6717861022220c03f182107560ea85bc849f04d407c410f849e043a21cc05903962db428d44378682073c3c84435881e261a213c41314c510966958a3a88473394521442184da0a82204c05700521e2a202c02f005600943fa43fd805e00ac48243fb8052245a1fcc01b11110fbe10c8c40853715dc0e141f380c2317203fc1f300fe0a6a1f6ccff08410d760e5835c87d70e9407d8105008101ae029806a87cb033c3ad43dd8196188a1e1c0c919910ad602b82b484670d0411943c180ba15f21dec0c90a910eee0688b74816f034405b411f80be047a1dcc05f191d0ece16c8cfc8713032c6324383805614f21c0c02f19090df623b8c928557016439c40bd803e02f2088c2ab022107f606981fc86f3033c627437581962f2214cc4c508ee125c14c862a86e7018431d4369875212ea1b0c411127d01a602e80cf04ce01a45aa42af855e06b40d7888c86bf033c1338b5286bb07344a041a580c206921adc41310850d362c78a68868b105c46d433194920cbe20b8ab6861f0c3c53242c185822602190c991082e25f218fc3bf16c10c3e20b8ad485f7016426b42718566075413842dd882a2b8204ac3fb01290b4615983c0858f033c22b42c1882e267a15fc985082e268a15bc1b10e410ad60e88bc4855f221c0d88922855b019c60f42a18386073c5ad8574852f11fc1ba428f804e0c1419e873c851b0854070428b80c602fc591428983961cb40158bb4850f07d42114285804e005429342838506033c06589748507266406489e68307088c0c140ad80b231d2055c0ab057e02b2140c0c918fd09fe23f8d3284f700c460541f985a6132439781f9084d054e0338b8c81f3041407c411f82a6054408f41ef88522fac23381ef18d109e6207841310e909ce1d2819484df099c3c8426585da0bbc3a14261882620d212cc215070e11ec24d811301bd095e134862684ab064c0b8425384ce068a124c48105b62f42123c4131661091649f8945127610fc49e42418826242a11dc40f12e508ce2f4820f80b62e6a104c135071603fa103c39f1a5d07de1ec837083cf164413741e580ca31aa0f0c4c508ee322c31541df80ca2e32094c5710251077611c884e83af179402141d585920b440ea41c380b233120dec33f0f4d06ee16c8282836b0d0c0d9c6f10f4d06860e68774833f092411a82c9042d01d605a832b00e9062e05a807483130fa406e4177835634520acc2191705055e61880de82ab034402880150a41052e161814a82230fdc08840a58a0e10a4230409583c2025415680a4829b0b04286413f84461c92099c25705a904b63c3806116e504ae23d838706e104a614684f4824f09a4560411d82ae228c0d889d4822709640844111894a12fa087c28f04f5042e0698b771716183c100836909221362081c0d301a22782078c33d039a1e4206ac0610b7d031606880b8817b006400e87e481770fe42e640a58916050a051c0a31461028613083fd04ce09a40a08535097d0246133826914450236519808388222aa2039c415082e2b6a037c98d082e26aa035c1ad00362ea43ba404195da053201fc00f080a056401f804107c20f8c1f28bf3010601ac043808d00de1b3c3478073022222f2046c40500820f8c1f0808300d6003c1f2808717e600fc0ac86530c8e34d469f88bc80df0284046806f007e0564048848f14d502861c480408123020c0358405001e01045f983e1007e05640d88683065a0cac51c408d80820f84041806b001e0f94043803f02b2308c45e408380820e14041406b80820f941f0806a81071014007804117e60f8c1ec803f081213a404680910d71010602080a10082020c07040a388262892048c1590121020e204803f001e10140ac83e907be0c7c1b980a31476289451c8083116a273413383c70d92171c69f40a38146029420483df06e6101400783e9063e010424e803f02b2020c5308a6b117a275469f87a0814b101400783df07d20c7c01f815914ad028e20483df06e6101400783e9063e010424e803f02b2028c52d8a5506f21b1c041832d0221028e20483df06e60fa4020849d00de) (ReplayFast.packedGroup 6 0x105c20a89428a2b14542a18c3b01a2003c21682d9029a105c1ae841500d6237a056c1cb0159152601287fe8a8b2a340d78c4b125d150e16c842d029a10542088afc8a7b327c2b785398af631440b08b868a6f072c03545358056312c0b084388a6700ac21c452d882e104455c4519881e2ca228bc41112a9145621682d90a2e0534266851518760b6421684c9029a079402e852d019e148c61a895900561462296c415153d07060e08cae8a53104454e45198a4e007c00d88d88a2f10b416c814d099a145c00784151659145e16c842d029a145620a8af88a1f0efc3d1431f83220c7c095405580aa229a06ec22301b914360308505839a0f72281c0d3019625c218fc38b063d13de1cb8ba683f307e457a44f58bf61d4c31d430787a20c1a279c47b013913c61cf8cf089df2d145a88507085200cc5c48c0f043207145de85db08cd13b60e68430891b08043c78585091a1f52271c33d096a16bc65c44df898a11dc26f8477013a18241d2845906f9137e1d28c6289af0bbc692403f807e1c021d9c03f0765134e01f871c89a300fc29644cf807e2f82266c03f0b0d132601f84ec898700fc5ab44c1807e2dc225fc03f0a9d0b1601f82c4802700fc00944b5839a0cf422544b3840a010a258c03f05b62f841c3819109ba33ea225c5e3089512be2b784e6895b058c39241f7874207da205ccdd13990c6666f831885a72d140c1429f87160cca11ac02b08c1067e11187250a4e08142b7819f02e5027e0cc8595053e1d94024809f1159067e0c38182813b00fc2a64079807e102a022c03f01f604140098333057601140cf8235013a036c169807918a9128e0c384a6893312644f8449d805633520fbc47b03ee152a24cc40f140d12561d2860907d6029c07d449396860cf430b449187a2064205cc3730e2202e21b7c3a106dd123e1348b7e8917088c11089b6890f1e342e54485882e2a1a237c9bf081e26aa22fc9ab0826271a20ec40f02bd0fce0af840f04ed0f9e0e68b1c869307346744335882e29fa18dc41102bd0b360828c3e855b073c5a9425584aa2d4a152c0d3091e124c3e841fb80c206a207fc5f30e223012063c3a501fd02be05880af00c607ec2ca80c684e72e445bd8182849304dc110837883cf088c3b141c7807e0922055c067079e0c6c19a80aa83832d1c62841bf985e0382055c0ab018e1d4416681c6829b00fc2e7414184da1f345e68be4823b2a2c27f8a8481bb00ac02d81cb01aa1cc43c486f704fa15bc1528b650a4e32e41f98141079a159406981e68043034c382400f855a10ac1a4802101ba003c17e827300721bfc0a6838b083a070422f811d07ce103c20b8a6e823b10ac1a4800f0dfe0bf4139814d083a00840e0811d0b2a0ab406e88ad08be06fc66e846f110a1f8c0c6828888df103c48a8821016a0634377445f863216541388039071603441f388e3128e11bc56f43fb881e28b21e9c40f132d0eae00e80190fc10c663a589f4801f1bfc0074195881e2ce2049c40f1429003e06e842b0692008404983d317e206541c583fb019a0c64191800f06c60ab41d583b308be0f9c236c9f9081a27d222fc8e3128e2b7c0d885390b2a215a1fdc9ad07ce25ba1e9c3490b2a0f641ef886e8723007400c87de81270f4c215834901ba0d8c0ca8c1d009a024c1c582ad05b2117c209846301720eac236839107f625da236c46d082e243a236c029082e25aa22fc093069210ac06e83bf0632117c231c0d3019a25b222fc349085603741b18195183a0c8c049800f055a0b64209845f0b2a0eac2a788af1046275c48b8c611425117e049842b01ba0d8c0ca82d907560e4466343d38126007400c88fa81270d24010842b01ba06541c5809307a60f9e1e483e687a7006400e85950fe5024e06e802101260f4c1e48413065a10ac06e8363032a0b641c883aa87a7024c1a4842b01ba06541c583e701ba0d8c010842b05b2065420983ab07220cb62078b36812703740108349055a0f4c0a4819508560c641df838b07ce0f7c0688b3f037e172c5fd809304ba117c4b08895055e0cb43b6445f8052105c4c740938b962fec2e285770aa20174091805d16aa069c04982ae87cf034413686f50bfa171427e857719da119a1e9c05d01ba0d8c010834908560ab416c8323007e06541c583ab0b2a153c1f3841304da1bd423683d30ead0f9e06883e708be263c40b89c118c2228222fc0d719f10f9e207896081bb037460f834905fa019421583e7083a07060b88bad03810f9e60f81950692003c21582d908be12c40a6410d881e32fa06ec0dd021a30821b6c40f12a90c762078a9c829b00841a4842b08c6053422f410d879e0db443e8cc706da0ab443e8c09021a032467b8413081e2cd422e895c856f103c553410d86da0d2404483cf10fa26f206ec0dd056e0db41e78349011210ac4b78021135a0ab418c887d029209d413b89a9134a13bc1f483e70f0a1dbc08687bc856f0d2421582b706320c741ec83df00ca2b3c46c89f30362038410282c715010ade191802106920ab460f86ff009a2b3c49e8ad711b227cc0d8826d034e15ec29d82b70b2a21321b6c349085606541b683e1063103762428349085603741e7831881bb0d241f083e901b909de621826d04d2277206ec0e301ba03842ca8276890b0084156893d15ae2a0423ac2690196))))) (q (q (q (ReplayFast.packedGroup 6 0x146c2938b450a710cae549840f14fd0c2658e8b4b136d0b7619e879683f301840e0c18d002e18920d0c62502c631e2062c33d039a1772039c0c5063201cc183801f089a2a02062c4170382031418c81a1019e0d920d0c033009e02b40d0805f0bca10440e38ad8834306840678a7e83430b6c01984c300ba149c2bd88d7035a0684234404b80661ca45ae87490b5e0c0c1c58b450095077606781a58a4e30d2062c1a5038212442408d2f073e1d74062831907fe017c0fc841703ba00940c685270ade31440e382dc83f3033c06489970472266a0eec1dd10a907060398556834b031418c81a5082e21240e081c7157507060c6802503822ae20d2c073065d03161ff8073015a105c2968c890b2a0c2417f84d3066e0314240839f0eb20f440c883e3034a07e439741a589c2144427440c595a223640d681cd09ca0cac567407380e60694226831880e7069418c83ff00be0f1c039803317fa0314208838b09c6105c2d88d0f15b9138e068805f013216dc2fa809d8822105c56c407387fe069418c841109c601cc214841108f202742fd44e38822105c55c8c730a5631b456c43ff809e06be2088d48834b013c0d280ad0036007c53f820914fa231c2618407090a007c18c83c7015a005c41d801b118e018c2718a85017e14545448507098a2a0c1be84b7035e08641ff86051a21145611c8a828413134c46341a5809e0c640d2833500ba00cc64f857b01a202642db83c70c7617d40628417066e2a1454484290a0e2a0c23381af0bfd069602780ad06320cd40d2841714fa0b5c2608208850f11e404e41a5834a105c41d8515150906961e3841714fa2a142ca84d3039a0cdc0d288c68337066c14341598396088c0b48d108097012c0ac8332815b02b418c41a5835a0692242c415090917ee20b8ab88bf324b420789328beb0cf45b145f3801a16dc5b140eb868203aa2f4c40f1611179619e84f48bb7240c20789068b9f105420b8ac88b8b2a142e0c40f154916ee207883e8b7310544d445a5873e0bfa256c51b168a088c2568182888b0d042224569877e30222a2c0cf00ae00ac2e04529963a130458f451785b61102234c1c7158d046602b802b02310d1e1d080fa815b0c1c05641198396026c29f8b53023218ea183c481060d02b60568347089b05a40b582c6868f0d1c0568439803e24b220cc56907010dce262837d0df212da1a3c54301590c76283847d08520d1c62b425585ae1102104c415150d045e0928577170902b605681170a2d046e18e8a80822f09540568529009e33341048033067e026e0e5811b173e026c08a81170f21046e2ba85af02362eaa12ac529009e02b41048033067e072c1b9853f02320952104cccd00662a44067851b07ca2c3c23e8415161a0824585841919ea13ba056c529015a013c06885bb00be02642db85cb08722d8c19e8415082217444ae895b0716343a21cc5bb00be00cc1e380c50822257a056c04f0a5215140564419860616942dc833707162fac20c8b8e841331142f7803300ae146c1a181d119ae17ec38f8219071611a422684ba82bb086410440ad81a231142c4857b006602b421c8a931872099c0ae82008a8b03441e38bf88a5314a42a285168a53013c2a28ccd0056072c1af85288237046c65c45458a8a0d8620b83608a8b15142e282d70822034402b802b001a16dc68c85211716072c1af8a83154a18442608aa68b8b013c02b802b193e15ec0568d488a8b034402b802b0a8a17061338c7a8b7f105c55a45bd84322e022ddc411129d16c620a8ada80d71f5c00e89cc809f1334035804f084901ae0358d2c8b3b032c3b9459993de003c4fb458f93be003c4f3440b81a603344be404f8b1e013c2054591882629c22c7c411009e105c4fa458784420e542ee457f882e24b229fc0590056072c29f42ad80b20ab22b8c067002515962c68a36809f134402745638a4626322afca3701ae260224ac741124511761a18457041234a2127c34303a218fc5e38219049d013e0dd855f019e01ac21682d9009e0abc22e84cf07d50abe48d801d110d013e2af806b009e099c0198563193e15ec5d582af18710fae521801d1185013e0dd804e85d7033c02e82671a45013e2af80cf00d60bac48d8a37116a013c138849512fe0fac22e8a42892b003c5a58a3e809f01ac48d800f147e033c027857b18d90bae2af806b05b2035c17580bd003a22dc44b85710026125429188c285d701ac2af80cf0aca15c42be804f0af60baa2bec91d001e24922b8c8b7001e22fa2b2c06b0ac6157c067842d05b2099c0e6852316a600ac2b0847d1251158e0288057110d158604e84cf14a1157e0358a2500d60fea2aec413149d156e1c5813501f515662208a688aaf105c2a8c411159d153e2098a9e81670cdc059879c8a9b105c20889a48a6f105c1b2c411150506fe068837706ca06fa035c1bb00d5079620b81e4897f03244ca406b89a201aa0f2c41115b901ae21682d903ca00cc20b806b111224b400d83e50f76251425f894280d7105c21682d900d6231c067854c80d7079420b806b006614dc06784cd150101ae21682d901a201ac463854d88ba133c470406b83960344019806a8a8705940b48288818b0e4c062453d804a00ac3fe4515804a14f20f2c1e50a2914f602e853c8a2b150c61d842d05b21454015814d0a97) (ReplayFast.packedGroup 6 0x27f422989fa8c6300e409f83a1003204ac1ad80190c5a209c22988248c5f0fbc00a88a68c431894310462d83960014001800104ce1c2410c8b9d026a0cec39b404587420b5c0224625827e188e1d082fe808b0d1c199812b19ce0112310c0390c3f0c6430d83f987f2007c00c88288c37186c68b8a43002e215230dc01f0032345c41b43f9944a005c41d413f8c36027c09f83f900721fd400c89028c3704fc1fc803911fe007c48143f987f2027c1fc813f04b203aa30bc92d00321fea2fcc0190826201a2edc391111200543fe43f9827e00e4002831907f2246c48c892b125209ac5c882ed0b1216f65b283b887f3007c4a2832712590abe157801f07f113a627487f9003e1ff2274c0170032246a09fc039027e13a42de809f0b8b203c00c89908b7b04fc04f84e9027e00e42dac4a30b4726ac00c8814894700140008223094515a61d58899002a2042274c13f013e13a22a5ca89003a2342274c13f09d2152c41d825906b5152e09f8039003209645eb4545803200743f3450f9076005446344e9827e00e4271c00500020884251c177182511862068ae888bf117c42b801d0fe5117e00a801911c50fbe40e801d0fc50e061bf8855003a1fc21bfc015003223820acc40d11b504fe01c813f02b225f400f899082b305644c78453131905960028001044605940b5837f0305056600f815913550c9e110800502ca05ac1bf83808467338c521413f807204fc1198543144908ce1198475148908ce23a815915d504fe11b8039003e04fc51a8a3304560c6413a8149026e09b43c1413f803e11d42714039827e07dc01c40e581120cdc2da403981ca00e42ed415f8ade15ec64c40e781ce1dfa09fc0e501d703ac49f840d128503ae2078cba8073039401c80eb00c200e409f80e50bf104fe251862481d701842998cf7125903960af80eb073e120402d80e50682074460483bf04660c52072c15f01d603940e3875d1376103c2d140e581d60e7c0af8481027e0fbc2b480e4827f057c3ae81c70506171401584610ade088439840eb8b7a057c240813f064e13a4075845f019e07dc4bc445f955a266c287854a864f057c09f86170eba117a075c05b0056003429c85b70a8a03ac4df83271355185e09f84e98b7a13a406585dc89d300ac230856f0a72319c2748a88827f04fc30b81f70c361164067861d92e6103c4b7461b805611842b78d0708b1185e0718617019617f420785fa8c2f00ac23086158ade328a09fc13f02be1d742d8c9bd0b3904fe11585bd007204fc0658604827f00ac230856f00b612742d88247027d16f60e3815e87df07441a0805b0056118424e85ef07dd08ce11985af09fa2d142de84ba8b4711fc69989a68a970744015820f070616bc09a8b450b462e722a2c02b00b6147c5e0849d0a8a086409a8b9c827f04fc571415f840e057a26dc33709b5057e0af854b0c2a07dc22c46158a96181667b8bd68a9700e42a585f1842a0e1c0c883df01c1152e2a585f10c09184637d87b48c0b033c23645f18a96033c663454b8a9600ac230856f1a0e0ce6573840d15b904fe09f8339030516764d4840d1349152e2078413166e114c59a45338c4a061c0b9820518f113a620785b104562aa2239cae1081a2b62123c40f048d10d6239853282df05cc665817482bf10d401c815f02de016c015818b043910d601c815f02de2f5a1ffc40d150505be01580cb08c215bc02d8c79040a0884065816e82bf057c2078aab07fe27920afc05b081e057c1ba4433839608720b7c02b039605bc6254039807201cc21a8919007201cc21a84330eba23fa219c433007201cc21a850d124910d602d802b086600e40398481086a0e7c3ae831909d225f44c48bff019e0d040e8849d0be20fba274c31900b600ac03980c9026e147c5e08545145e13a451f454580b600ac1a08c7689d30c6406480730442152a21ac03900e610d45128545063110d601c807309d21204699843489d310cc01c807300b613a4519859d14e513a611584e90a97016c207849d14d110ce0e3803883cb0794211437d881e2cd201cc43308020c341cf803906f910ce2a584330b7314dc48c44338a9610040fb85370865152e2a5836109c116760e883dc8a9710042a581f70b3a16e4229898e8b73016c0e583dc8b3b263423a8a7a8a9710040fb805b0822152c01584ad0196114c4e0454b83ee152c2ce89c88a9707dc65a80cb08dd039610783830b5e03946694485890a105c2dc44859316104c4bf40a3890a028a24ac54b092911661e98990807311fc1cf82d700f2116401c45b180b612742e24401880217fc2d88a3c8bff104c20b8a6a8bfb279406489968bf7264406489dc8be7267406489ec8bcb030454445dd9552103c544453995c6103c599445988b20d4a26dc3cb0c7209ac2d98b770c1e136a03dc07b02e1145613484368a230ca41dc409f85ae027c0094503819e0c6226bc73f145907be28381ee89430b8c26b4463819e140a138c0d108c502f605e8270823f034408f410f83d6043a039c15b00e505460a884a086bf01741af428f80320a3a279c41115bd13a606583fa89cb2914271c40f14dd1386399892288d328fc1508a42885f10bc279443392fa28d44e583ff84da3472103c47f040d0f8e02f80d10be50f4668f81a686cb0f1c02f82670866174c39d8378865f)) (q (ReplayFast.packedGroup 6 0x502073c029006e003c0738941081e256a073c0291696148c4864097802a3282014c029012e039c23f8d330c39039e04b844501ce33bc01b80ad001e024c68384530ad628742bb82ab082606ac1c78a2081cf025c222863313b9025e01b800f03b200a4222836305e609d40798097093e0e7c23f8d3301ce03b44cc899d0396306c13687af0f021e242ba813b02722d141ce820b0baa08fc298822c81db11fc699839f01ce127c02b8037001e0764056836305e6033c133802b03961c241af87af0f02086410d8019027612e41ce85d501da0404393809f0225025e02b8445006e003c05681890376051c0f688d1155a2acc01581cb183609b42ba8789173e08645ce8347026a025c42241ed81e606240a38037001e07b431f85c083db00dc0078147088a062407981cb015a06ec1d0827503b22abc46981ed044a1ebc3c484a50a161ec2112c02b00ae04541a3815f108e150404bc0b5012d07b601b80ad0376234c00e800f155e00ac6504147831200dc1d0844504ea003c0ec802906c60bcc06782671a2e072c17d87af04322e7460687b107ee0e742c98629028e04420c4c0f3005202b41e9814f819e099c0a4c02b09c503ce0148445006e003c056835d04ee03cc23f8d33132200ac06781a281e703cc0a48a850c4a2a2a0a4c0cf1a2e2bac0a3c62d196903ce4d58d17132100a601b8029079e3022073c1ed028e0aec25d4029888a00dc007802901ce286c511838913d5039e2228029006e003c0738aad156609b414081bb0a95039e09b80e3046e09d4110814880530bcc0568037001e1114071827f046e07640798029031208942c784f30456072c02c814f0f56039c24e422584ea08940e5841d0f51062600e81bb077900a60148057019206242938614831304dc17980ad006e003c22280e304fe08dc0ec82750032133404f8847031208ac13687a8899b038c11b8275044a052613381490f0503ce2228037001e142c071814907160bcc056827f046e07640dd80f3099a13ce4f6858f0456072c27f87ac899b038c01b80ad0376003c222823705e609fc1c5814901e601641de801d09990ef64528475116103ce09b80f3003a0ef2079c27501e608ac3c1427f81c608dc0a4827e899b032c20e8630888b133401b43dd994225ba13fc1d906ba127c2ec844509e6166201bc0370a8a18d41ee80370c8e192c13f86408c9700dc10389b68c8f18d41ee80370c8e104c229899303ee2a5a323c63507ba192a31ac3dd006e26840fb864487bb02b401b809f0c6a19341ee84750c8d0f764358a9b00b2072c00c83dc8c9b18d401b85b48c9718d401b89b903ee2c82324c413081e2c52323c40f152518d601b875d06b602b404f875d080a071c01b8499019218d4323883d19e62a52323c0c900ae0884398856f00462d2c4324645958a10345644643959619062078b168c6b29fc2dccb4b158d16d653f8475159915f600c801d0fd513ce02c84a30a090fae522801d118902b6056800f0c690ad620b84f2815b0fac0568a85082e28ba056c3eb015a16e20a0c26d050102b61f580ad0afa28d40a0897d040e272c31f8a328283272c0e880c9028228cc11582b519ae0cdc2ca83f8828330241df81408afb14dc1f5c635015a0bcc2da83eb0afa29d4103845314e50fae1f582070c7b243c291892887d718f40e883eb040e114c4ec43eb8056033c1358b7d044606ec10383eb196918fe19d84208c7b081c4ed8d1714f516d631e8207082e16d231ec4170c7a02b42a18207196a033c319463d815a105c31e4637819e18da31ec20713fa345c5754625932209dc5448625011118de13382ac8c6b00dc30f8037035d18c60148d208c4b0cdc150462184d20ab230fca390b8b103c52b45a598b6235c00d8a388a8b24ec287c40f129d0f06563840f16250d6e4d0840f136502b61e0835b099a0c6401b827f0a1e151460483bf18de02b42cec26714511516056891e8a1f02b44c143c1899a00dc1ad85a500e628e41c1c01910590d6e2668037063201cc52c8a290a46297209fc3cb078101164d5801f131900e62a2850e806f0d6c09f80450b4a1d7401c8c09038e185c1df81cb0b8a00141c18019006e2a121c1c841103604dc1c1435b827e01142d2875d073e00e40958c09077e071c1ad859d0032204c209881086b7187c1ad801912822d2c488461f800a187c310801913ee074401b462184f2207230fc003026e088413383788bcb28fc00c883286b720145a587f6808b0d6c04f80448bb32a244ee8a85045633422dac94512220d742f344e38396068a222c221026e1dfa022c13f06b6071c01c844508720114271801f146628bc4be8341056a0c62271c0ad144910e621c8918888b0d6c09f81c7008a111403983191252148c4924445863202b42228d17131911162228d1714e50d6e09f803906b6185c01c875d09c6240c4888b4b038e2502271c01912950d6e09f875d06b6138c54185d90bc9138e1ad861f0072138c4b78d170b450d6e30f813f00721d742da8019000600040c4821d06b516d627185b48c3f00e430f84e8827f081c09f426182560982308c59f0bf306ac609413f8c4a184401c813f074213a430b812b0bf2251c4888c9116ca1c3c31c46118c42027c318434787420d1c30883328c6300e409f86310c6a27740c58a8b0676181a31ac62d0c67) (q (ReplayFast.packedGroup 6 0xee01d80ad06320184096882f03ee20a2096c019067a009c14783e3019e28aa08ac33d01e7018439e82df025902b601d833d147620ac01383190bea0f8c2d78b51168a0bd401e8c50807700ec51c8a55105a0c6407680270032327c2bd80f3145100ee268820904a200ec0d9882f124207d44e983050686073c3d38bc7015a169c08a829a836700ec1048243047e20a43fc881904ce0d0c31b81c305ce06ca121c0d10e8d08fe00c8251047d00ee104882b1236273451281cf068618dc13381c30aea2d445cf803a847f147c2bb823f1396013c60d8a34847f147c2bb804f039a31b44ed8afb16a508ee2058a2b01962612116c3bf022108a61e380d1004e018400a8155050a0eec2a9857b07a104461d1829681e3018419e87c300660734078814318a2306c5c38b61089e097c131823f03c60dec0884225878a10da01dc2f500761e72105c02d006223fa104c02d004e1fe2103c35f063107de13383c701e107b65a5831883b309bc18c41d784ce0c620c4c05302ca00545d4416580a631620a3c0531145050e0e68b3c81b30d0c21040d5898622da056c34300ae1cf202fc41700e602b4069830d00da050c06a885515d600941e280b900be0c6206ac30d00da02b4069814300e602b406980d5004a01840a040d58446034c186806d10ae0f14030813b01aa03643fe8c8d10a1050e0008003002e21540a0c165095904fe1698574827700ac2928d06827309a40a4412981a603fa08ec2d705e6104c2b0847d1929044e13480ee8207088c14941018442040207fc02b1a0e128c292406d80da027c18c40af83ae069a036c0af00da29fc20b809f1451025610c829e80db02bc04a80ff0226040c04f80af004601b423841138a46345c04f8a591912247a081c09f14b903fe04a80af013e28e2077c221005e184204ac41700e603bc0578103159a09dc17f838b012a1bd42438ac8812b02bc039815b01fe24ec0898c8909be0252089c9a10b720f0c38c85a481ff01cc2da8d171342137c56540f398da2962077c0af00462b0c0578023082e027c52a40e580c60f6c1ef8c70815f1c3404f80ad804602b40118c20815b154451d405585d20eea014c58b174a32a40c1402380460e840148d0b00aa126402a80af17aa00a4011820707420c0402a80af012a104c58f852316350226209841714b5015602a8089015e33da044c0290046081c1838055015e0e8418084130112286450f80ad1441022601180e501120cdc02f838506de0efc659831481cb015420b8413015e0c1c0148023040e0e841808a7114ee039453c405580aa0c1c0148023040e0e841808a8915162a1409f89dc80ab0c1c0148023040e0e84180805513f627f44fb80ad8446035202ac0ad0052008c16b84c300aa0c1c10380cf01de21545758381004a0f2c19d863a81df0c1c014802307420c040448337019e09dc5c8858916ca18e42918ae481ab073408940af83ee008a056c623004502ae00c83ee812b2b2c2918ac68047081c011405580be015201bc40f1555008e01b85dd006e116401b80290046322404a840f082e33dc12c8a2c812b2a0c208840d144a09645434023806e0254055802315362a540e684e70ad615dc60d8498804700dc04a80ad0b8201840148037012a02b4017822b039a139c06a856f0ad615b40d58b650bd6180405780ff039a139c2b78037012a02b442385f3004502be17f859507160cdc602878706460ca438388d2815b04745458a85039a139c114856b071617ac675409581560cac0e38073012a02b4030840f154a17f441f81cd004612ba056c09f07f50256017822b00522a1454181cd01aa06c41044037812a11bc04a80ab0c8600a401b8c89012a032c0178221038e018405680af19860652057c927070102b613b885506ea249c1bf4095815602b41ad8029006e02b40e3823700c2088c13a80af0176103c4e0809512e502ee134826712f502be13a806104ee25bc4d6809587960252056c0370156071c076802f044600a41f980cb06020e2c1a785cd0e1202ec2c181c509fa2fb423280ef026a02ba04ac0cf069e1c243d98379038a025409a80af0f6d00de056846f015a03cc01b8a1b15c60f0c00f8019048629ca079c0ab01e60c2424c40f38a7201cc5a580f30a1a27ec04f80191049044e030826903e61bf438440ad805202b409c850b0156088c11b808b01da09d4089813b12ea271414182670eaa179c20784130f7216242c281c90a0215543068129079626d2094c3790286048409484d88277088c291897b04d213fc3dc4139815604e44da8523093104e60898139018226ea09cc5230475044e4d3852312dd02b601780cb044602ac0768139015a105c089849904ce148c2cf85f914b1044e0558139015a105c09d8141013e044c2098a1910f600641e1414181e6164209dc0ab027210ba056c0ed005e032c111827716fa0dd40e68327015904e605581390932148c1e0413980e602ac01780cb0446124408982470159044e11181cd020203ca055c029069616540554101819600bc60981ab01a903ce18c8b4b0ac503b603080e780ba1262056cac7147e27dc03082670c2100de5a58389144500a60148037079e0e141b74029805200dc05684c9001e13c407540ad815a00a4488840f122902b60148037001e02b407389351202111449b809f0c2e) (ReplayFast.packedGroup 6 0x7dc51a805b067e0f1418a85af16a22d140de8303179e061c689421b83961e5a0fbc0d3067e07dc207802114dd07de52281cb1981008602d833f0041047e0fb804f145207dc027840108f2000c21480d3043629741118d0705f615bc2b6825d0b92180408f421b83ee082620081cb08f2000c28384c506e612dc19b81ee83ef08240fb42138766000a104c2090005082e51a84551465081e02b824884030b6c03c40a3804608040018a370006008c1038a53009e291c51380a30ab9081e0118363040e29442098a4f0256289c1d1847503e9081e0118453144d0806011856504020b6c2208201040e082620083b30c3d081e100847f05b60cfc0e584d709ca100403c81f306e615d4228871e8403071c0fbc4d703ca114c27241f5930a008c4c041ed819a13da0f1c2670451077e1cd85e10b9900b619f802d01e504861338121057a08020eec3c504d2171a0ecca8101a227720ebc4c508f6125c14c8d0c839f01740ee41c3903e0c144f941438aa62ddc0a141b58a4e065c2c48c248367018444541439716034c13583c90dea050c101418f8a8e06fc37a40a3949a028c0c8401b803e006c46a418984262d320bec411068903a600d80e882cb014c0cb415d803e006c471414795ba2ccc1478876826f008c29641358b7e291a08fc3930b0104662078b2a822b0cdc38140f180ba033c5d48c38817709a405d40e980a62ea405d40e38006292206ec0031499036620b800281930184134823d0b1216145b28b6b0f9e292a05dc0530c15026e1368188812b0e6c25e827a80d70d0401583e28097321c0364045993a2912020c2df0e5100fe16d840f007e17fa01dc2db09850086250874480070d340108003009600ec022806b012a026c0e78061067a010418c813708122f1c5cf82e1023d026e4be80dd063101061058061067a13d4020820b0191025651280a30e9a0e2c2d085a7064a28f2035c8ff03da246201dc0450096082c0018061004201ac04a811501e200ec0e7806b067a026c13482ed0f29026e05d898e8097026c071804500060cf401080d90096246407481cd02220efc0ec404b80c20cf418c80dd0232012c1fc40e98c7a246206ec0a304ce04d43a640d98996018419e8363144a246c01681cf01461d341c5845716c22d0c24982a704ce169c1e68c4881470efc0eb84368137000c0228021067a028c04d803300c20c7c24a818f15f6333a04dc0e3067a026c08883bf197216bc5a88c370ff220e428a88288137026c1fc84e9003220e42298836813700cc030833d022a026c18f8495039e181c18c409b80c224ac51a8a7b01360372051ca25148a246c1348469045a10da04ac06b00c20c7c67c80cb090901ae4bf8a2507122912033c4c301790116010830700420b6c2618003067a0c640228cbd1469011618c833d197a0fac04a403b863e028a013c3bf0222290a001c03b0b8a009c01d802100ce134400e800303be2e3403582af1166346c44b400389a20014001800101e20d0c0e7804501762bec22b8737189a03a438489ca8177276c68d8a34808b263c4be896b0176036422b80450716116a078c8ff12560e2421c4067804e03c41058067028d03264be896b0c6e23fa033c25115f6019c0208d2280cf25f44b588ff019e1882020c0c90196272a013c03b00420b6c01380010032010441685a509860c6448f859d031d010601082db0ae200740ae81bb055e22cc451804104ce230c033845708d60faa0aec2db0ae200641fc84e91032186c1d18260804f009c514831900660baa013c02701e20084019804102ca05740a3c04f028d010608283a3008203ea0b2ca3313b218dc494415d95f6019c48c8523121d051e51a89db125600b431b40f1818a008204ac0330129009e0788a29039a20b4013820681e300ec01080c5028e2bec07888291396246418281b5183503c612880331a46033c48781cd068603c40e14147828e013c51a41478066013c04a40c585b615c204ac2eb13b5019e1a182a08077008451c803b12fe0b6c512801300ce273468d891a807703140dd88b500a6289401d84d1123627340e782670e12025422b41358716115a062c0c5025b06ec05e40f1889615d2062ca251056009c0e6835f139900ee06789cc80430d342128021047600ec06280f100c20cf401980f3039a112c176811f8b5e1ca2078c0c507f603c4026805900a6047c1ca8695123e22e40e68221176202fc2c38135177d047e4c181bb112d03164bf8a25072a08841c480c5148a013c51c40f1881e05f44c34021884a04b419e806104860c642fa83c70b5e16cc2db8b450bc6154c295811f01e2099c2e9802102870574091404b80960b84127412d8076090c0968a3901da28a418c8267028600040e68b7d04320b9c177833307161caa0a1c03b0066050a096c03b02ca0fec01d824302ca00cc0dd8147025a007426888a3110e099c1a181c30aea0b9c3cd414780ba051a0b2c243144a273413381650002134448d818f8686073c39b855b08ad05960dd88b502ca00b4268891a82cb099c02e851f0aee059451e41438f8e1f2401a851f0a3615dc5a281cd028631445c38b530546086c0f1818f04fa15ca096c0350a3e146c2bb85eb168a013c0e68b87028631442248b5304fa0a8c10d81e304d2063c3e58572807700ec1a6405580aa02da056c30b07d9)))) (q (q (ReplayFast.packedGroup 6 0x4c02680d3003a037c21684c909a2003c14381098826042409089170a46258a084c87f04c22cea06fc09f01a6030624c8c9118a6009443140ad813e0b5c220886304c22c4a04bc02d081e024e0698093015a025c46b88e109a2222468b88a6815b13245624097813e025c24c89fb014613440908910812f027c04b84d1001e14f41ae8252812f212c5658025002a0f92049c09311ae10b42688287049e2222049c2d70026013404f80d30126177c143842d109612645638025012d024e206885313f2009400a8c9f1921023e029801d013101fe12f89f6805b02b401684a70332061c05080f300fe023c04980c1030615bc2078af710ba2bbc069801900c2149a060c02510b2217421f885a812702842078afe811f00b405080ad01e601fc55a8ab90c322afa03fc033094e061c04780c100fe0ddc04981fd030615ac2b6840f0aee2ddc3b08a0a8127024c28c407f842a11e42608011094e06641c7820d02da126c07080df09f204cc03f810903a6051405440938c82011404940c1811e110c23c8215094e061c019813b030615b4300812915860304567413b811e10a423c8215094e00cc1c78acb15aa018410e81c5027605b424d84f908362f64099413b86ee27ec087cc810b2d023e23c8215094e061c087813b011e103c5928041161104ee23c8215094e061c087813b165e0104587413b806603b410e81cd07ce011450d410f8066043c0c1856b0ada15dc5bb86010ec227cc094c22303fa0e4c1bb8734821f2b8c565872315b904061ae821c815b00b405680f385b210b40a640ad805a02842538187071e06ac05680f30512184a079c1291271028625381930332085423c820d098a02845c781f10a0e0b5425b8231075102b601684a7033204ec0c3838f035602b40798101021e060c2b5808f0aee1cb41b6410f8512103c4af410185120912079c4790a0e131425b835103dd02b601684a70332061c1c781ab014202b41448206815b0a24056808f12ca01044a840ad846624ea047c1fd05c6023a050c4c5015900b6112802d021a043a016c02d09a203cc069810f006602840b8822c814310a42838101063a08040508467066e03b45e98bbd07163422016c10f01e600b426480d3006610a41168223072600a40a38c130b5a180c03282f9095607542d4422d88260df2016c02d021d05c60fe8029194d00b6324802d01d5043e0798263021e1344069817100660ce411181fd072600a42d685cb0c061dac17c836b095612a41db835907e2144c24487db06a905c623e8507063a097410080a1014a03b45e984b7083617b2087c0d3021e045e075805901fe0ce2087c0d3063a09740a480ea82030c742838429040202842338337172e2f4c60b40a1841a0acc050810f05a205c2079c25101e6040408b841315f1045e080823f022e1344116411780d2045a130c0250032325a08bc4131405040655d8ab702022ad416c842d099e2afc29189ee820327bc034c1cd078e099c636811700d103ce12880f302010106019833d00c2057c2d58b6500820bd20a3c0d3006600a4223410184c2043412380d3006609bc08084d10c9104060e680d3067a018438a81010f2e051c4df88f703320b32130c26309a20982137c01d00a6325a135c06101a600cc1e38c811922099c2e8855516ca068c091838d16c6147418940f3899209ac12381cd01e6192438a8cbe81e700cc0698649096a0cf403085af01e60bb4188426b89920984131c767159d09861308472807b00f42cd426181a60734680826704bf27d438a849882530164094425181d6093e1218249829e331a121c14f08d904a655b8129157d08fe2098b00846b2e942958c9884670d744a0893d05ba2512116c41315e108a607585b103960402112c1f705ca2af20fbc413081a2ae2016c0d3005a0b9c0fb421b80560094401421180560094404420f886a3052105c267019e00cc3084207929a2554391895684030b2410880a083bf00ac0128800827700ac09d41d189a2202a0dec0151922033c29341b3878a2daa0c0c269078a042c2bc81bc82bb08844c64155821600940aa415b80a60054299413b80661522096c17502e606ac0c3828880eb005403a412180b204ea08ec4170239047e01881de816705741f540a3815618ba04ec09d069902861068b9880d701640d9405f82b6017a02ac30d00d9012623d8200808b099402a400589c200140518424801b10b41434005823e15940068005009e01b41a681d1008a02841a0843104110116027861f00d60c62006c00d09ca0114050812d0056072c57d8bab0aea2e7c5a28181030e16540598048814328e40368382808b090c2728cb509ad0036002830d00da0114121800c808b0fe402282690241003602d802b001a16dc05083c5041e32d451740a194ea028451a4121808a08942f2400585ae1004260800f00b2028c0028a5f06322e4c0688cad0af615e42aa85c916ee151c1bb81211451001600784010146086c18c8b9300da00141fc820b008a11dc10383a509b6182210dc00f00b200ac05183191726034405c40a18682072c02d802b055a143411a813b0a7e17bc050844e84170fe468b8232840f0fe438d8267040d082651e80191061047e051811f084907de3cc82ed1a4906f60e581f2823f047c0de84d7067e086c21141bd8802047c10481f70416) (ReplayFast.packedGroup 6 0x940348498815b09a424c8c911902155405640c182de038424c8377193502d610a82a900020e3c0d58b19002b235c53f8acd1096014c13480d3004a00540cb40ad81da063c24c4041815a043402040ad808202b420980b4808b00cc02240b5856e027c69340ad8c92010204fc10f19220f1c17487928087104c196404184c6191404f8041078a0184000860501a609a40a480eb0986134c0568adb016a081402186270b0a10f43ea40b582ea06ac0dc822709f60f5c21d86e4815b034c0308113081a07dc3ec826b13e9027e0008adf00021182047c26d0796089a035c41903d901a6068852e80831814020806b00d2043400080d3011e018404f88fd11ce0f1403687ef004a006405c409f81a60ca404f8269078a06cc11385b303562ddc2598174813f0004582806d110228840128c531921023e0698af111da01b404f801d10ce00942938c91093101d601581df00da2522035c041021a01a401980410c920114457800100660114069808f065216dc0f48b6a80d3104c020c001008201a453e8a8b14fe2a04036809f078a20ec01c802503b202e2034c04100d601a45698ac9157a237c069806100da214c4fc8025002a320a034c00100ea235446b88d911c6229c0348c810dea323446e407580a601d455b806d109a27cc055c025037901d602980d300e209a403a83c5021615e40d381ab02ea0814246407580022ad4036884b175e055424c407180022b04036885708be32dc4fe406b808200040358ae915a62af446f894301a601b465a801510a501ae0358041000201c446b88d911c606044444071800201c456b8ac30e9e24f455b81f3005611d4229806d0aea268c56a884d173e182405a83370f3901c6069807504d202ac1e2810b0b6615e40d98bab034e24e4038806d0a7a1482055c93b156a32d40368015109501d60008acd128e2b040e5806d10ae01d456f4041800201045748a8715a62b2456d81dd11bd01061ff8159000200cc029840d159e2b1456f80d3078a09a4152810b0c4e16cc290807103650006000804107aa06440a980ab04a200b2055c00100820f540c8815301d6090c3024079870e0a32020c001038e0104055800100f2008c18b40ab8002008c03c8abd004607da03fc2230415010600080790c0a010423981cd00fe033c5ca4041848e0104324407989020b6c1c38191071e129c0b684dd00f1028601584d1126100a610e854e800300a4000811a80530284014800119de034402e802d09a201b42dd8261081e18142ef8aa4814302840148001081e2a34019804513c902860148001081e18140798a92805b103c3028933042a04b2014c02d00520004186806d107600940308a83087e2a244ee825518e608d4542402d80520004541802d087e2a22016c00101421812014c00114fe03cc302400d94fa062c496803300b208743024001805a00a400080ab001a134c02ac40f021a2ca44aa838f044605da006c0ab005a00340148055081e04342ef80ac800300b416b84410052003401680ab0182134c0308055000204341a480090439030601680ab0052003412a8055081e02b6477886d164a282c01280cf04dd02ae014800d005a2b3c05588d909a600a40168055109a00940308acf0e9e08743b440ab80aa213401281b1014f005407889f2812706ec036400d805a00a404980a7081e04340068b08814f2b0c56a800f15a2148c4f940938052024c20784c91611028e00e80190fd9024e2648ac2805300b401480930146018402a80d30003134c209840f0002086c0534001881e000400c82790866200a051c02d0126027c014802d00aa034c209840f0146029c01282791042177c0348872814f149c0af8c911422177c50940a384ca02aa04bc38f094e085414e8be2812700b404984d3012e00a4030802d0126028c0348267021e320464885d10aaa0e2c0df8301042a11ca051c9f50c3227ea04bc02900c200b4049809700aa034c16b84410146204401280a6814714cc07782670145029e4d3856907b9025e16b801318fa182419b80a7018e08642e989f709da27d2049c02d0052034c049805505ae030405680968183015416b8441012f14f403081010451024e016802900aa018418680d305ae025c04980ad8982045a049c53d0202045a014c02d012600a204fc04d058900a6069809f005210b40078c3b09920a1c08b8695015a016412040ad880a048400c85a301fe1fd2014c0c1013e034c01484d3015a039c24583fd01a604a400c85270e4a15bc1028173030e060c24c80d7136d04a643480ff100102b616b80ad01bf0134009402981a62684017822101be2b2c01483970b96180c1b3864509520ddc12d40df93420b5c2208ac716961262060c0c11876132404f8405001e034c06f86950756048402c805311050486293856f02be270c683890881bf027c06f810980b2014c44440df86ba101406f8223182606140d5871681bf26ac1c0850515c5030604f80d301be126406b889b081e0302056c40f0159037e04f89a111ae056c4254093805a024c26982d7002601940368499009a034c06f80970212345c287410985ae21a413084130a51025e16b809681bf0b5c49d8d171596025e304844106a5024e016809f05ae004c02680d30126025c06f88eb085a1324268800f050e042405183811a2e0e4206fc09f05ae)) (q (ReplayFast.packedGroup 6 0x206200819b0186004404283e9010101be16d82d701820ebc11b80c7019601bc187802f05ae0b64066808d151e29445838abf15e6088400f8cc2811b0e5435682210119032e16d80c1046e0b5c1d780cb01aa0b041c986ad04460c8206ac2db057d032e16d82d704561ab41cd83970661031e06082db05b202d4039823b0632031c14581c5011e03b413387090bce0572063c31900e602d416d82d7011e031c001855f01c5031e05f84070022100c0e985090152317c07284ea8183031c0608005016a032a060c2db080e0b5c00880bf051602a4060814b06d1032e16c82db07ae0c6413a831b01961aea063c2db018e118c18c8271097d032e16d82d91a99031e0e282db05ae0b6418c808f01da099c0d485750af6031c03980cb0abe2922065c073168a0b6c20382d7167a000c10c850706d1031e16c831905b60b5c1eb82750d762d9c5e589ff003e311a062c0c5049a092c61f40c585620ed416a82910091030600882b9057602a2007c00f00d902d60008073000902c606780d313e501d60198074809f000402740af80e6000452584cb081e02aa056c51714850106000800f004a0104036883880830104056802b128d02b6000841700090106012800f00da21ac020884718fa017a055c001146e01cc560409f803e027a03dc10300f5029e02e81a481470e1c25881d681430d2c007859510a1027e002801d01a9025e000858c811f01ec20b800109ad01fe5a781fa80fb150c29a407b8a6e0004512407980020c6203bc5c7147900e6030803880e30004019802f03e901a6000840080b3215c408838910a1015603082568093018c61e4043878e048a020c025005e205a01cc05311c900de02e8053114d00b62158048802b0e8c678400d82861482000c001002a008c16d802d006e130c0064037805a005401b8604805b000401c80150be2300c154846d0356081416340018086005400082db098600b2000c039002a01042688037008600042098c0315622a5c46789e903560ca4047404380aa000400a80590be20b6c261804280ab005402c803905b6015202cc015006e00e460182a9035608141638cc680ab130c009819900f5010e07585b108ea010a01cc01505b6015426180370c0a0054000805900d2096413b803900d7032c067896e80d3016402a801500460b6c06284c301da01a442489ef01562352034c01505b6130c01b80c501da00cc00a846d019e324403f85270702019608883d916d1016600a82db00aa130c00a803700aa0054062801500460c5c07680010066331c0678c910a4e2d9422f82ed077215f202ac041002a008c00680150be20942020c02d002a17c4209840f0492257201bc21502de01e2014c02f04422dfa00ac015006e00a454084d1127a053c4f94029806e005416c8041014200a42b88930805301640e58028808301042688014808300dc020806b00a901060868037802a00dc0348d03042a0b64020812d0ae224b2020c21505b200040208065025a130c069853d128e09a40d1835d001e10ac1d98939028e2512020c2d9000215c40204069802a01a4268802c80d300dc2538199006e00540dd806880d708540f0406989a2034c1c781ab042a0b64000812d0722025c06f8069004a08440e881e70fbd01a60cf8969112609a40b24037806e181201cc5b101de01742364037800200dc069801509a200e420680eb02722b7a020c53d01a6042402085db128e148428f826916ee15dc057404181a6052413488e308be083c42b403995d204e44a140378c0a005426880d30002104c20780eb02722cda00ac015023600540008041071e129c0c381ab042a0aa40f080370072018408c8269034e15d45a2840f10da2ca40128182807300542f4403795ae2b0c56a884d04d20184012813f034d00560008041071e005425381870356085410682a903c206dc1448039065601840348037081e24cc554883f00c6134c0358025151a265c10e8703028a07145bc406980c2129c0c3838f03560a240008a8b151220ec496806b004a018c4c8821d09a605140e28a7d022a02c201cc00100820e3c10a81e1055206ac01c807d00c201a40ca8071004a26c2038c06101a6067c207801910f101a6069838f03560004575822304ee167a01cc0d30082000410a81e10552129c0c38039015a2c6201ccacd10962b2c134802504e5005601c811b008200e400a806900e209a420782150552028c477821505520e3c0d58061034e15ec5b2813d0a760004194885f011e175c03b8337024a03841bb82f10606070c17e8a0080e30e3c0d5821511b20aa44268025014d01a601c8041071e06ac10a800115ae23cc00e8aa3055221c401280f1141d00e600a8041042a0aa41c781ab00e201f401c809f081e018405a88a50fce009403440b58652023c4f2409f80820854154838f03560054038807d0072018441d802500d2277203ec3c500c2120c13480d3044e069c2cf857b0af2088c5b285c90c1e32e45d3807d09aa0d5c1fa837705d20ec431587dd06a901c60008071006e2a2a038c00100820854154801500e2027c682407181a6000403088e310ae01c40f189fc802b01041c781ab000200544748a911622014c13481a70aea2d142538187042a0aa4430802503060784587401580820e3c0d5821500020aa400a857d016a0304464883d00a6) (q (ReplayFast.packedGroup 6 0x1e400280031056004445a808f04ce0f1c03b40038006023c0378005006a009403c8267078e003421480190f8a008400f84d300c6005c0ed8a4306ca08645de838b0ba2170c5a8803d09dd0086047826700c2034c290807f07760f8c05b8bfd06be154c1ab83b107ea07240a88042803300940228019002e020408e400d80f20094030808f0042035c2078019130e00345374021802a0c3403c83c7011e099c1eb82750d76009401a806101a600145228a3d013622d4010897f04422fa426980c88043019c0064003811e000c13380788007000c00b82d7000a0c34036806700f20f1c010830d0006005c0368061011e034c02b883280430f1c030808f01a62d04010857a804700542ab401f800202f200ec16902d6189a00bc0010a5a159200ac015002e0d8400b802f011d005e05c8015803a10440478017015e00740008015003e09a401181b10ef2029420780710446009c2e34023803a000401d8c22803f00740008015081e29140278a39047202b200ec001003e008c525803b117a28f400e89d4803f00a400f8068805300ec0be401f811e02bc0008053026e028c02481e4802b007c00a80010a6e000a00fc023000204dc014401d803a007c0198080803f007c00e82db000200cc04782eb01e206c40d68a6f0ab229b200fc051003a007c28885b700020264281808e803f103c0478001003a00cc04081cf14da33841098a56802b02d4000800300e600cc016801f05b6019c00a8ae5039a0d7c4fe401585b6000400b802d003e019c0018073006602bc134841501d200c400a803b11bd00c60578269006600c44288855039a17dc19740318066073c13480af031a09cc4fd402f815e01f200fc01f005b005c0008003015e01cc1ae827700ca00cc5be82190446251422e8ae2803f000400180730066004400b80af006e09dc02480e9082a238400a88de802f015400b81370002008c16d89cf00fe027c51b4017802e013c02a802f04420004057801f04ee2df420081cd005a027200fc0170002105c001842b007d006e2688004802f007c02a8221005e006c0188017082e008c0558001015e330c054401780e60884000802305b6027c00b8849002202bc0118127008d00c60118001003e00a604b80a68037015401782210002007c05780230072006c29380870b1208f401487a50826029a014c001004600c40398a4f00520372018c023160a00a4581401b8002008c16d809f0036029a00fc07b00d20004014800300e601541108031015e105c02c807500c2016c0d0801f002202ca00fc07300520154057801f0a6a020c4a9401f80e6007c22689fc810701cc29a808512cd016e030826900b6330a03dc05500f6020c014806100020704001408380aa01ec00081f90106103401a820900fe01e2041c1f90006088401880af1482071c00c8cc3012901ee00080830b9e022451c407580ea01ec563405580aa02c41ad40b980020012058c001090a02c401680010a9a000a05ac00101b10156000805501620c342098417000600a44c54055816202bc030803312fe01cc4d68269036a05a40b580548163008c4cf8023135d02be0008502814f008c51b40958826105c53c40838be201c203aca3900e62b32038c1af0c3d00a62f88028808f020c49c4029814600a418c841701da0d8c0478071019e02544c1898d008e01d204ac26701da008c04a8a4714ba0204173811e812b088413380cf0406011e01182db0b0616245a88b650a4e027c095819107160efc17b82e116d500a618c8023008e029c0768a37144a28e44bf8267044202bc52180750052160c0c38b5107320252057c267147a145c5228203079616242c287cf0b79029e039847b00460e1c0eb80a68153008c09a40a7875a0dc2052c02d0801010e0688042811b02d44a3408b81620762043c505011d0216286808e81070bec047408187ca023a03fc3c3011d01ee1c4808e80eb1d54047406f81160012035c44d014d016e0b4859e80af009405c404980660502023c06b0bf500865b285c90e250036068800c80230044261401380260046000808f00220b6c16b82d907ae0c6413a82670d762d9c4ff8bcb003e00cc0e7401180ae008403782db080e0b5c16c80730632011c52a80e3147629242838267002212dc2628426802302fc008821900b601fc5c781c50ace0292023c04704320b6418c80d3004203b4133859f03561c1c1f4804880b702fc07a80f7187e02a40f580e5018a315a023c057004201bc16b8075020a30fc02d804680eb01cc00180ae80b7101c283841f096d015e010806f05b60b5c0828c3f074e0212010c0050102008402b82db01a6155a02bc0b505b215fc02d80828043020416d80b5000a0b5c16c80570afe01d45478aa115122a640108ab280eb0b6402dc33505b60b5c20b8a7d151611545404057800a105c04080b505b60b5c02b805b128a24f449c8947072601ea02dc05701020014015805b0282079202bc081000a0b6403a8acb1276050402b8318810b0ccc67380fa810301bc203808105920b2c1188085042e03e41618ca4810b01bc082813101b502060378081010a0204037808d05aa0a54043408d80de08bc08380fd0716001405a82db05ae0b6429b82b50aae14b40d78ba306c1021e0828011059e0624097815707c2021a042c105169a0b5411784c70339) (ReplayFast.packedGroup 4 0x1808f002a002c00380090002022c0a0400180020054005808f000a00340698ad4801b023c0038003001200740da4005811e001400080908013023c000800b0056002411189450066005c0258003011e000400482230822009443b40098002023c001800b001a00cc00b805f004a00242c18b4502fe073400780110142212a008c003001e104410d400f8006023c0058011001a00242c18b4502fe073400980bb0066005c015802500da024c00780a1111d004e002800b0066005c0208ae4801300140478003000e002c0088033002e00ac0128009047a07fc42b816700da02345c380a08023023c002800b001a00cc00b802b004a00242ba8579168a2ddc0bf823d039a215c0208967014201b2006c003000e023c004817b02f205840b1821e8017105c00140078006105c001808f001a002c00980070446006c00884110031004e00180010822017450a4011809a004400981088023004401b400d8006105c002805d13f900060018023000200cc00b802b001a01b464383610005006e247808e8033000c0c6884e80030004047800301a601ac18c400d800600140198017082a009420b875f09be214a002c0730007000400a8425000a000c00d8a38800b006c2e28003861a000c0028079008a005c03686a8800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21354 : (runProg 6 (evenMask 217) (s21354,get4 s21354 0) p21354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h19 h21 h50 h66 h67 h73 h74 h77 h83 h85 h89 h98 h110 h115 h116 h118
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s21354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6740,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7454 u77 77),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u113 Z2515 113),Z3855⟩,⟨⟨(R Z294 u66 66),Z6882,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1523 32),(R (R Z7690 u89 89) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2936 113),Z4330⟩,⟨⟨(R Z586 u10 10),(R Z7057 u89 89),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7791,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3223,Z4928⟩,⟨⟨(R (R u19 (R Z959 u17 17) 19) u51 51),Z7311,(R (R u19 (R Z959 u17 17) 19) u51 51),(R (R u19 (R Z959 u17 17) 19) u51 51)⟩,(R (R Z2162 u10 10) u46 46),Z3533,Z5224⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6788 u77 77) u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u19 Z1374 19),(R Z7487 u77 77),(R u19 Z1374 19),(R u19 Z1374 19)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3879⟩,⟨⟨Z334,Z6931,Z334,Z334⟩,⟨Z1572,(R Z7716 u89 89),Z1572,Z1572⟩,Z3005,Z4450⟩,⟨⟨Z643,Z7088,Z643,Z643⟩,⟨Z1923,Z7816,Z1923,Z1923⟩,Z3323,Z4948⟩,⟨⟨(R u21 Z1044 21),(R Z7354 u98 98),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2230,Z3620,Z5394⟩⟩,⟨⟨⟨Z185,(R Z6835 u89 89),Z185,Z185⟩,⟨(R u32 Z1420 32),(R Z7528 u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2754,Z4086⟩,⟨⟨Z385,Z6956,Z385,Z385⟩,⟨(R u96 Z1607 96),(R Z7740 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z3077 u52 52),Z4546⟩,⟨⟨Z747,(R Z7133 u98 98),Z747,Z747⟩,Z1993,Z3388,Z4994⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7391 u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2306,Z3688,(R (R Z6307 u77 77) u89 89)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6856,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1477 21),(R Z7547 u118 118),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R Z2835 u115 115),Z4186⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6999 u98 98),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1725,(R Z7763 u98 98),Z1725,Z1725⟩,Z3152,Z4698⟩,⟨⟨(R u50 Z896 50),(R Z7166 u118 118),(R u50 Z896 50),(R u50 Z896 50)⟩,(R u48 Z2050 48),Z3458,Z5042⟩,⟨⟨(R u32 Z1210 32),(R (R Z7436 u77 77) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 (R u110 Z2385 110) 112),Z3761,Z6715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1328 u10 10),(R Z7465 u77 77),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨(R Z299 u66 66),(R Z6891 u98 98),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1533 32),(R (R Z7695 u89 89) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u50 Z2960 50),Z4350⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7064,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u116 Z1854 116),(R Z7798 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3252,Z4932⟩,⟨⟨(R u19 Z990 19),Z7316,(R u19 Z990 19),(R u19 Z990 19)⟩,(R u110 (R u74 Z2181 74) 110),Z3560,Z5337⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6795 u89 89),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1379,(R Z7514 u89 89),Z1379,Z1379⟩,(R u113 Z2718 113),Z3885⟩,⟨⟨(R Z347 u67 67),(R Z6939 u77 77),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z7725 u89 89) u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z3023 u51 51) u57 57),Z4474⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z7093,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1931,(R Z7825 u118 118),Z1931,Z1931⟩,Z3327,Z4969⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7359 u98 98),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R (R Z2237 u108 108) u111 111),Z3647,Z5521⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6839 u98 98),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),Z7532,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2809 u51 51) u53 53),Z4134⟩,⟨⟨(R u1 Z417 1),(R Z6984 u89 89),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1643 96),(R Z7745 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3101 u108 108) u128 128),Z4602⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z7137,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,Z2015,Z3427,Z4999⟩,⟨⟨(R u21 (R u19 Z1159 19) 21),Z7397,(R u21 (R u19 Z1159 19) 21),(R u21 (R u19 Z1159 19) 21)⟩,Z2314,Z3704,Z6371⟩⟩,⟨⟨⟨Z247,Z6861,Z247,Z247⟩,⟨(R u21 Z1484 21),(R Z7557 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2840,Z4218⟩,⟨⟨Z531,Z7009,Z531,Z531⟩,⟨(R u50 Z1729 50),(R Z7767 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z3156,Z4714⟩,⟨⟨(R u50 Z902 50),Z7172,(R u50 Z902 50),(R u50 Z902 50)⟩,(R (R Z2108 u33 33) u57 57),Z3500,Z5057⟩,⟨⟨(R u96 Z1229 96),(R (R Z7441 u77 77) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3820,(R Z6721 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6769 u98 98),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u74 Z1350 74),(R (R Z7479 u77 77) u118 118),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u50 (R u49 Z2529 49) 50),Z3871⟩,⟨⟨Z310,Z6898,Z310,Z310⟩,⟨(R u96 Z1547 96),(R Z7705 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2965,Z4366⟩,⟨⟨Z627,(R (R Z7072 u77 77) u98 98),Z627,Z627⟩,⟨(R (R Z1894 u33 33) u53 53),Z7802,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R (R Z3262 u111 111) u128 128),Z4936⟩,⟨⟨Z1027,(R (R Z7343 u89 89) u98 98),Z1027,Z1027⟩,Z2201,Z3591,Z5346⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6801 u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1405,(R Z7519 u89 89),Z1405,Z1405⟩,(R u50 Z2746 50),Z4006⟩,⟨⟨(R Z352 u67 67),(R Z6945 u77 77),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1599 96),(R Z7731 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3037,Z4506⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z7121 u89 89),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R Z1948 u46 46),(R Z7843 u118 118),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3335,Z4974⟩,⟨⟨(R u21 Z1105 21),Z7367,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2243 48),Z3665,Z5541⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6844 u98 98),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1451 96),Z7537,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2815,Z4150⟩,⟨⟨(R u1 Z424 1),(R Z6990 u89 89),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1649 96),(R Z7750 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3115,Z4618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7150,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2025 u104 104) u111 111),Z3445,Z5004⟩,⟨⟨(R u19 Z1167 19),(R Z7403 u77 77),(R u19 Z1167 19),(R u19 Z1167 19)⟩,(R u110 Z2327 110),Z3710,(R Z6523 u89 89)⟩⟩,⟨⟨⟨Z266,Z6868,Z266,Z266⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7561,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R Z2866 u52 52),Z4262⟩,⟨⟨Z544,Z7019,Z544,Z544⟩,⟨(R Z1734 u33 33),Z7773,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z3181 u46 46),Z4904⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7300 u77 77),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,(R Z2133 u73 73),Z3506,Z5194⟩,⟨⟨(R u96 Z1238 96),(R (R Z7445 u77 77) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2403 48),Z3825,Z6729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6779 u77 77),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z7483 u77 77),Z1360,Z1360⟩,(R u116 Z2671 116),Z3875⟩,⟨⟨Z323,(R Z6922 u98 98),Z323,Z323⟩,⟨(R u96 Z1558 96),(R Z7710 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2994 u114 114),Z4402⟩,⟨⟨Z634,(R Z7084 u89 89),Z634,Z634⟩,⟨Z1918,(R Z7811 u118 118),Z1918,Z1918⟩,(R u48 (R u32 Z3284 32) 48),Z4944⟩,⟨⟨(R u116 Z1031 116),(R Z7349 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2208,Z3616,Z5360⟩⟩,⟨⟨⟨Z153,Z6805,Z153,Z153⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7523 u98 98),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,Z2750,Z4054⟩,⟨⟨Z360,Z6951,Z360,Z360⟩,⟨(R u96 Z1603 96),(R (R Z7736 u98 98) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z3049 u115 115),Z4534⟩,⟨⟨Z738,(R Z7128 u98 98),Z738,Z738⟩,⟨Z1978,(R Z7848 u118 118),Z1978,Z1978⟩,Z3375,Z4983⟩,⟨⟨Z1138,Z7376,Z1138,Z1138⟩,(R u48 Z2254 48),Z3672,Z5662⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6848,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1458 96),Z7542,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2827,Z4170⟩,⟨⟨(R u74 Z504 74),(R Z6994 u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7759 u98 98) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3130 u53 53) u57 57),Z4666⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7156,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u48 Z2035 48),Z3452,Z5031⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7409 u77 77),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u112 (R u110 Z2375 110) 112),Z3756,(R (R Z6551 u98 98) u118 118)⟩⟩,⟨⟨⟨Z275,(R Z6877 u118 118),Z275,Z275⟩,⟨Z1519,Z7565,Z1519,Z1519⟩,(R u113 Z2924 113),Z4306⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7030 u118 118),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1791 u33 33) u51 51),Z7779,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3191,Z4924⟩,⟨⟨(R u19 Z942 19),(R Z7305 u77 77),(R u19 Z942 19),(R u19 Z942 19)⟩,Z2144,Z3522,Z5201⟩,⟨⟨(R u96 Z1245 96),(R (R Z7450 u77 77) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2409 48),Z3830,Z6734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6743 u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z7458 u77 77),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u113 Z2516 113),Z3857⟩,⟨⟨(R Z295 u66 66),Z6885,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1530 32),(R (R (R Z7692 u89 89) u98 98) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2946,Z4334⟩,⟨⟨(R Z591 u10 10),(R Z7058 u98 98),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1818,Z7793,Z1818,Z1818⟩,Z3234,Z4929⟩,⟨⟨(R (R u19 (R Z960 u17 17) 19) u51 51),Z7312,(R (R u19 (R Z960 u17 17) 19) u51 51),(R (R u19 (R Z960 u17 17) 19) u51 51)⟩,(R u110 Z2168 110),Z3555,Z5247⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6790 u77 77),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u19 Z1375 19),(R Z7488 u77 77),(R u19 Z1375 19),(R u19 Z1375 19)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3880⟩,⟨⟨Z335,(R Z6932 u77 77),Z335,Z335⟩,⟨(R u32 Z1573 32),(R Z7717 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z3006,Z4454⟩,⟨⟨Z644,(R Z7090 u118 118),Z644,Z644⟩,⟨Z1924,Z7817,Z1924,Z1924⟩,Z3324,Z4949⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7355 u98 98),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2231,Z3639,Z5397⟩⟩,⟨⟨⟨Z187,(R Z6836 u89 89),Z187,Z187⟩,⟨(R u32 Z1424 32),(R Z7529 u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2787,Z4122⟩,⟨⟨Z391,Z6957,Z391,Z391⟩,⟨(R u96 Z1608 96),(R Z7741 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z3078 u52 52),Z4550⟩,⟨⟨Z749,(R Z7134 u98 98),Z749,Z749⟩,Z1996,Z3395,Z4995⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7393,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,Z2307,Z3699,(R Z6359 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6858 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 Z1480 21),Z7549,(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R Z2836 u115 115),Z4194⟩,⟨⟨Z512,(R Z7000 u98 98),Z512,Z512⟩,⟨(R u50 Z1726 50),(R Z7764 u98 98),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z3153,Z4702⟩,⟨⟨(R u50 Z898 50),Z7167,(R u50 Z898 50),(R u50 Z898 50)⟩,Z2083,Z3460,Z5044⟩,⟨⟨(R u32 Z1212 32),(R (R Z7437 u77 77) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u110 Z2386 110) 112),Z3762,(R Z6716 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6747,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1333 u10 10),(R (R Z7469 u77 77) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3868⟩,⟨⟨Z300,Z6893,Z300,Z300⟩,⟨(R u32 Z1534 32),(R (R Z7696 u89 89) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2962,Z4354⟩,⟨⟨Z621,Z7065,Z621,Z621⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z7799,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R (R Z3258 u111 111) u128 128),Z4933⟩,⟨⟨(R u19 Z991 19),Z7317,(R u19 Z991 19),(R u19 Z991 19)⟩,Z2189,Z3561,Z5340⟩⟩,⟨⟨⟨(R u19 (R u1 Z100 1) 19),(R Z6796 u98 98),(R u19 (R u1 Z100 1) 19),(R u19 (R u1 Z100 1) 19)⟩,⟨(R u19 Z1380 19),(R Z7515 u89 89),(R u19 Z1380 19),(R u19 Z1380 19)⟩,(R u113 Z2719 113),Z3886⟩,⟨⟨(R Z348 u67 67),(R (R Z6941 u77 77) u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z7726 u89 89) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z3025 u51 51) u57 57),Z4478⟩,⟨⟨(R Z695 u46 46),Z7094,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1934,(R Z7826 u118 118),Z1934,Z1934⟩,Z3328,Z4971⟩,⟨⟨Z1095,(R Z7360 u98 98),Z1095,Z1095⟩,(R (R Z2238 u108 108) u111 111),Z3649,Z5526⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6840 u98 98),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z7534 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2810 u51 51) u53 53),Z4138⟩,⟨⟨(R u1 Z420 1),(R Z6985 u89 89),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1644 96),(R Z7746 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3105,Z4606⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z7140 u118 118),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z2016,Z3434,Z5000⟩,⟨⟨(R u21 (R u19 Z1160 19) 21),(R (R Z7400 u77 77) u89 89),(R u21 (R u19 Z1160 19) 21),(R u21 (R u19 Z1160 19) 21)⟩,Z2315,Z3706,Z6397⟩⟩,⟨⟨⟨Z261,Z6862,Z261,Z261⟩,⟨Z1485,(R Z7558 u118 118),Z1485,Z1485⟩,(R Z2861 u52 52),Z4234⟩,⟨⟨Z533,(R Z7011 u118 118),Z533,Z533⟩,⟨Z1730,(R Z7768 u98 98),Z1730,Z1730⟩,Z3157,Z4722⟩,⟨⟨(R u50 Z903 50),(R Z7293 u77 77),(R u50 Z903 50),(R u50 Z903 50)⟩,(R (R Z2109 u33 33) u57 57),Z3501,Z5074⟩,⟨⟨(R u96 Z1232 96),(R (R Z7442 u77 77) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3821,Z6723⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z6776,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u74 Z1352 74),(R (R Z7480 u77 77) u118 118),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u50 (R u49 Z2530 49) 50),Z3872⟩,⟨⟨Z317,Z6899,Z317,Z317⟩,⟨(R u96 Z1548 96),(R (R Z7707 u89 89) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u50 Z2966 50),Z4370⟩,⟨⟨Z628,(R Z7075 u77 77),Z628,Z628⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7808 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R u48 (R u32 Z3274 32) 48),Z4938⟩,⟨⟨(R u116 Z1028 116),(R Z7345 u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2203,Z3613,Z5353⟩⟩,⟨⟨⟨(R u19 (R u1 Z104 1) 19),Z6802,(R u19 (R u1 Z104 1) 19),(R u19 (R u1 Z104 1) 19)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7520 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u50 Z2747 50),Z4014⟩,⟨⟨Z353,(R Z6948 u89 89),Z353,Z353⟩,⟨(R u96 Z1600 96),(R Z7732 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3044,Z4518⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z7123 u89 89) u118 118),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R Z1950 u46 46),(R Z7844 u118 118),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3337,Z4976⟩,⟨⟨Z1114,(R Z7372 u118 118),Z1114,Z1114⟩,(R u48 Z2247 48),Z3666,Z5655⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6845 u98 98),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1452 96),Z7538,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2821,Z4154⟩,⟨⟨(R u1 Z426 1),(R Z6991 u89 89),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1652 96),(R Z7751 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3121,Z4630⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7151,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2027 u104 104) u111 111),Z3446,Z5006⟩,⟨⟨Z1194,(R Z7404 u77 77),Z1194,Z1194⟩,(R u110 Z2329 110),Z3722,(R Z6529 u89 89)⟩⟩,⟨⟨⟨Z267,(R Z6874 u118 118),Z267,Z267⟩,⟨(R (R Z1514 u85 85) u89 89),Z7562,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u116 Z2873 116),Z4270⟩,⟨⟨Z545,Z7021,Z545,Z545⟩,⟨Z1765,Z7774,Z1765,Z1765⟩,(R Z3182 u46 46),Z4921⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R Z7302 u77 77) u118 118),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,(R Z2134 u73 73),Z3510,Z5195⟩,⟨⟨(R u96 Z1241 96),(R (R Z7446 u77 77) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2405 48),Z3826,Z6730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6782 u77 77) u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u19 Z1362 19),(R Z7484 u77 77),(R u19 Z1362 19),(R u19 Z1362 19)⟩,(R u116 Z2672 116),Z3876⟩,⟨⟨Z326,Z6924,Z326,Z326⟩,⟨(R u96 Z1559 96),(R Z7711 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2996 u114 114),Z4414⟩,⟨⟨Z637,(R Z7085 u98 98),Z637,Z637⟩,⟨Z1919,Z7812,Z1919,Z1919⟩,Z3319,Z4945⟩,⟨⟨(R u116 Z1034 116),(R Z7351 u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z2209,Z3617,Z5363⟩⟩,⟨⟨⟨Z154,(R (R Z6829 u89 89) u98 98),Z154,Z154⟩,⟨Z1413,(R Z7524 u98 98),Z1413,Z1413⟩,(R u50 Z2751 50),Z4056⟩,⟨⟨Z377,Z6952,Z377,Z377⟩,⟨(R u96 Z1604 96),(R Z7737 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3051 u115 115),Z4536⟩,⟨⟨Z739,(R Z7129 u98 98),Z739,Z739⟩,⟨Z1988,Z7849,Z1988,Z1988⟩,Z3378,Z4985⟩,⟨⟨(R Z1142 u85 85),(R Z7388 u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2255 48),Z3675,Z5663⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6849,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1463,Z7543,Z1463,Z1463⟩,Z2829,Z4174⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6996 u98 98) u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7760 u98 98) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3131 u53 53) u57 57),Z4674⟩,⟨⟨Z883,(R Z7163 u118 118),Z883,Z883⟩,(R u48 Z2038 48),Z3454,Z5033⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7410 u77 77),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u112 (R u110 Z2376 110) 112),Z3758,(R Z6557 u98 98)⟩⟩,⟨⟨⟨Z276,Z6878,Z276,Z276⟩,⟨(R u32 Z1520 32),Z7566,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2927 113),Z4314⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7034,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1796,Z7781,Z1796,Z1796⟩,(R (R Z3206 u118 118) u128 128),Z4925⟩,⟨⟨(R u19 Z944 19),(R Z7306 u77 77),(R u19 Z944 19),(R u19 Z944 19)⟩,(R (R Z2158 u10 10) u46 46),Z3524,Z5205⟩,⟨⟨(R u96 Z1247 96),(R (R Z7451 u77 77) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2410 48),Z3831,(R Z6737 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6744,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1307,(R Z7460 u77 77),Z1307,Z1307⟩,(R u113 Z2517 113),Z3859⟩,⟨⟨(R Z296 u66 66),(R Z6886 u77 77),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1531 32),(R (R Z7693 u89 89) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2958,Z4338⟩,⟨⟨(R u74 Z593 74),Z7060,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1822,Z7795,Z1822,Z1822⟩,Z3235,Z4930⟩,⟨⟨(R (R u19 (R Z962 u17 17) 19) u51 51),Z7313,(R (R u19 (R Z962 u17 17) 19) u51 51),(R (R u19 (R Z962 u17 17) 19) u51 51)⟩,(R u110 (R u74 Z2169 74) 110),Z3557,Z5266⟩⟩,⟨⟨⟨(R u19 (R u1 Z91 1) 19),(R Z6791 u77 77),(R u19 (R u1 Z91 1) 19),(R u19 (R u1 Z91 1) 19)⟩,⟨Z1376,(R (R Z7512 u89 89) u98 98),Z1376,Z1376⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3881⟩,⟨⟨Z336,(R (R Z6935 u77 77) u89 89),Z336,Z336⟩,⟨(R u32 Z1575 32),(R (R Z7723 u89 89) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3018,Z4462⟩,⟨⟨Z671,Z7091,Z671,Z671⟩,⟨Z1927,(R Z7823 u118 118),Z1927,Z1927⟩,Z3325,Z4967⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R Z7357 u98 98) u118 118),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2235,Z3644,Z5405⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6837 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),(R Z7530 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2796,Z4126⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6958,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1635 32),(R (R Z7743 u98 98) u118 118),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u116 Z3080 116),Z4570⟩,⟨⟨Z767,(R Z7135 u98 98),Z767,Z767⟩,Z2001,Z3397,Z4996⟩,⟨⟨Z1148,Z7394,Z1148,Z1148⟩,Z2312,Z3701,(R Z6363 u98 98)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1481 21),Z7550,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R Z2838 u115 115),Z4210⟩,⟨⟨Z524,Z7001,Z524,Z524⟩,⟨Z1727,(R Z7765 u98 98),Z1727,Z1727⟩,Z3154,Z4704⟩,⟨⟨(R u50 Z899 50),Z7168,(R u50 Z899 50),(R u50 Z899 50)⟩,Z2084,Z3462,Z5046⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 (R u110 Z2387 110) 112),Z3763,Z6717⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6765,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u74 Z1347 74),(R Z7471 u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u50 (R u49 Z2527 49) 50),Z3869⟩,⟨⟨Z308,(R Z6896 u118 118),Z308,Z308⟩,⟨(R u32 Z1535 32),(R (R Z7700 u89 89) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u50 Z2963 50),Z4358⟩,⟨⟨Z622,Z7066,Z622,Z622⟩,⟨Z1871,Z7800,Z1871,Z1871⟩,(R (R Z3260 u111 111) u128 128),Z4934⟩,⟨⟨(R u19 Z992 19),Z7318,(R u19 Z992 19),(R u19 Z992 19)⟩,Z2191,Z3564,Z5342⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6798,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1383,(R (R Z7517 u89 89) u118 118),Z1383,Z1383⟩,(R u113 Z2724 113),Z3978⟩,⟨⟨(R Z349 u67 67),(R Z6942 u77 77),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1580 32),(R Z7728 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z3031,Z4492⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R (R Z7118 u89 89) u98 98),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨Z1943,Z7827,Z1943,Z1943⟩,Z3331,Z4972⟩,⟨⟨(R u21 Z1101 21),(R Z7361 u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R Z2240 u108 108) u111 111),Z3651,Z5531⟩⟩,⟨⟨⟨Z194,(R Z6841 u98 98),Z194,Z194⟩,⟨(R u96 Z1445 96),Z7535,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2812 u51 51),Z4142⟩,⟨⟨(R u1 Z421 1),(R (R Z6987 u89 89) u118 118),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1645 96),(R Z7747 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3108,Z4610⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z7145,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z2019,Z3439,Z5001⟩,⟨⟨(R u21 (R u19 Z1161 19) 21),(R (R Z7401 u77 77) u98 98),(R u21 (R u19 Z1161 19) 21),(R u21 (R u19 Z1161 19) 21)⟩,(R Z2318 u46 46),Z3707,(R (R Z6493 u89 89) u98 98)⟩⟩,⟨⟨⟨Z262,(R Z6864 u118 118),Z262,Z262⟩,⟨(R u21 Z1486 21),(R Z7559 u118 118),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R Z2862 u52 52),Z4246⟩,⟨⟨Z534,Z7013,Z534,Z534⟩,⟨(R u50 Z1731 50),Z7769,(R u50 Z1731 50),(R u50 Z1731 50)⟩,Z3158,Z4730⟩,⟨⟨Z920,(R (R Z7296 u77 77) u89 89),Z920,Z920⟩,Z2110,Z3503,Z5093⟩,⟨⟨(R u96 Z1235 96),(R (R Z7443 u77 77) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u110 Z2399 110),Z3823,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6777,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1353 74),(R (R Z7481 u77 77) u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u50 (R u49 Z2531 49) 50),Z3873⟩,⟨⟨Z320,Z6900,Z320,Z320⟩,⟨(R u96 Z1556 96),(R Z7708 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2985,Z4382⟩,⟨⟨Z630,(R (R Z7077 u77 77) u118 118),Z630,Z630⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7809 u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u48 (R u32 Z3280 32) 48),Z4940⟩,⟨⟨Z1029,(R Z7346 u89 89),Z1029,Z1029⟩,Z2204,Z3614,Z5355⟩⟩,⟨⟨⟨Z141,Z6803,Z141,Z141⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7521 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,Z2748,Z4030⟩,⟨⟨Z354,(R Z6949 u98 98),Z354,Z354⟩,⟨(R u96 Z1601 96),(R Z7733 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z3046 u115 115),Z4526⟩,⟨⟨Z724,(R Z7124 u89 89),Z724,Z724⟩,⟨(R u110 Z1959 110),(R Z7846 u118 118),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3339,Z4979⟩,⟨⟨Z1121,Z7373,Z1121,Z1121⟩,(R u48 Z2248 48),Z3668,Z5658⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6846 u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1456 96),Z7539,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2822,Z4162⟩,⟨⟨(R u74 Z497 74),(R Z6992 u98 98),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7752 u98 98),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R Z3127 u53 53) u57 57),Z4642⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7153 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2028 u104 104) u111 111),Z3447,Z5020⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7406 u77 77) u118 118),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2338,Z3724,(R Z6533 u98 98)⟩⟩,⟨⟨⟨Z270,(R Z6875 u118 118),Z270,Z270⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z7563,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4278⟩,⟨⟨Z548,(R Z7028 u118 118),Z548,Z548⟩,⟨(R (R Z1788 u33 33) u51 51),Z7775,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R Z3184 u46 46),Z4922⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7303 u77 77),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,(R Z2135 u73 73),Z3519,Z5196⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7448 u77 77) u98 98) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2406 48),Z3827,Z6732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6783 u77 77) u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u19 Z1368 19),(R Z7485 u77 77),(R u19 Z1368 19),(R u19 Z1368 19)⟩,(R u116 Z2673 116),Z3877⟩,⟨⟨Z328,(R Z6927 u118 118),Z328,Z328⟩,⟨(R u96 Z1560 96),(R (R Z7713 u89 89) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2997 u114 114),Z4426⟩,⟨⟨Z639,Z7086,Z639,Z639⟩,⟨Z1920,Z7813,Z1920,Z1920⟩,Z3320,Z4946⟩,⟨⟨(R u116 Z1035 116),(R Z7352 u89 89),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2215,Z3618,Z5365⟩⟩,⟨⟨⟨Z157,(R Z6831 u89 89),Z157,Z157⟩,⟨(R u32 Z1414 32),(R (R Z7526 u98 98) u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u50 Z2752 50),Z4062⟩,⟨⟨Z379,(R Z6954 u118 118),Z379,Z379⟩,⟨(R u96 Z1605 96),(R Z7738 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3052,Z4538⟩,⟨⟨Z741,(R Z7130 u98 98),Z741,Z741⟩,Z1989,Z3384,Z4991⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7389 u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2259 48),Z3677,Z5745⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6851 u118 118),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1466,Z7544,Z1466,Z1466⟩,Z2833,Z4178⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6997 u98 98),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1723,(R (R Z7761 u98 98) u118 118),Z1723,Z1723⟩,Z3139,Z4686⟩,⟨⟨Z894,(R Z7164 u118 118),Z894,Z894⟩,(R u48 Z2044 48),Z3455,Z5035⟩,⟨⟨Z1201,(R (R (R Z7434 u77 77) u89 89) u98 98),Z1201,Z1201⟩,(R u112 (R u110 Z2377 110) 112),Z3759,(R Z6561 u98 98)⟩⟩,⟨⟨⟨Z281,Z6879,Z281,Z281⟩,⟨(R u32 Z1521 32),(R (R Z7688 u89 89) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2930 113),Z4318⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z7035,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7788 u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3211,Z4926⟩,⟨⟨(R u19 (R Z957 u17 17) 19),(R Z7309 u89 89),(R u19 (R Z957 u17 17) 19),(R u19 (R Z957 u17 17) 19)⟩,(R (R Z2159 u10 10) u46 46),Z3525,Z5213⟩,⟨⟨Z1255,(R (R Z7452 u77 77) u98 98),Z1255,Z1255⟩,(R u48 Z2411 48),Z3852,(R Z6738 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1316,(R (R Z7463 u77 77) u118 118),Z1316,Z1316⟩,(R u113 Z2518 113),Z3860⟩,⟨⟨(R Z298 u66 66),Z6887,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1532 32),(R (R Z7694 u89 89) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2959,Z4342⟩,⟨⟨Z599,(R Z7063 u118 118),Z599,Z599⟩,⟨Z1827,Z7796,Z1827,Z1827⟩,Z3248,Z4931⟩,⟨⟨Z989,(R Z7315 u118 118),Z989,Z989⟩,(R u74 Z2172 74),Z3559,Z5327⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6792 u77 77),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u19 Z1377 19),(R Z7513 u89 89),(R u19 Z1377 19),(R u19 Z1377 19)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3883⟩,⟨⟨Z341,(R (R Z6936 u77 77) u98 98),Z341,Z341⟩,⟨(R u32 Z1576 32),(R (R Z7724 u89 89) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z3020 u51 51) u57 57),Z4470⟩,⟨⟨(R Z692 u10 10),Z7092,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1930,(R Z7824 u118 118),Z1930,Z1930⟩,Z3326,Z4968⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7358 u98 98),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R (R Z2236 u108 108) u111 111),Z3645,Z5455⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6838 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z7531,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2797,Z4130⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6982 u89 89) u98 98),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1642 32),(R Z7744 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 Z3087 116),Z4594⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7136 u98 98),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z2002,Z3424,Z4997⟩,⟨⟨(R u21 (R u19 Z1149 19) 21),Z7395,(R u21 (R u19 Z1149 19) 21),(R u21 (R u19 Z1149 19) 21)⟩,Z2313,Z3703,Z6369⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1483 21),Z7551,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R Z2839 u115 115),Z4212⟩,⟨⟨Z525,Z7006,Z525,Z525⟩,⟨(R u50 Z1728 50),(R Z7766 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z3155,Z4706⟩,⟨⟨(R u50 Z901 50),Z7169,(R u50 Z901 50),(R u50 Z901 50)⟩,(R (R Z2107 u33 33) u57 57),Z3467,Z5055⟩,⟨⟨(R u32 Z1221 32),(R (R Z7440 u77 77) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2388 110) 112),Z3764,(R Z6720 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6768 u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u74 Z1349 74),(R Z7473 u77 77),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u50 (R u49 Z2528 49) 50),Z3870⟩,⟨⟨Z309,Z6897,Z309,Z309⟩,⟨(R u96 Z1546 96),(R Z7703 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u50 Z2964 50),Z4362⟩,⟨⟨Z625,(R Z7068 u77 77),Z625,Z625⟩,⟨Z1873,Z7801,Z1873,Z1873⟩,(R (R Z3261 u111 111) u128 128),Z4935⟩,⟨⟨(R Z1015 u52 52),Z7319,(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2192,Z3579,Z5344⟩⟩,⟨⟨⟨(R u19 (R u1 Z102 1) 19),Z6799,(R u19 (R u1 Z102 1) 19),(R u19 (R u1 Z102 1) 19)⟩,⟨Z1396,(R Z7518 u89 89),Z1396,Z1396⟩,(R (R Z2731 u85 85) u118 118),Z3990⟩,⟨⟨(R Z351 u67 67),(R Z6943 u77 77),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1582 32),(R Z7729 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z3032,Z4494⟩,⟨⟨(R u74 Z714 74),(R Z7119 u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1946 u46 46),Z7828,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3333,Z4973⟩,⟨⟨(R u21 Z1102 21),(R Z7365 u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2241 u111 111),Z3663,Z5536⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6843 u98 98) u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1450 96),Z7536,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2813 u51 51) u53 53),Z4146⟩,⟨⟨(R u1 Z423 1),(R Z6989 u89 89),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1648 96),(R (R Z7749 u98 98) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3109,Z4614⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7147 u118 118),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z2022,Z3443,Z5002⟩,⟨⟨(R u21 Z1164 21),(R Z7402 u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u110 Z2326 110),Z3708,(R (R Z6495 u89 89) u98 98)⟩⟩,⟨⟨⟨Z263,Z6865,Z263,Z263⟩,⟨Z1489,(R Z7560 u118 118),Z1489,Z1489⟩,(R Z2865 u52 52),Z4254⟩,⟨⟨Z538,(R Z7017 u118 118),Z538,Z538⟩,⟨(R u50 Z1732 50),(R Z7771 u118 118),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z3163,Z4784⟩,⟨⟨(R Z931 u114 114),(R (R Z7297 u77 77) u98 98),(R Z931 u114 114),(R Z931 u114 114)⟩,(R Z2131 u73 73),Z3505,Z5146⟩,⟨⟨(R u96 Z1236 96),(R (R Z7444 u77 77) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2402 48),Z3824,Z6728⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6778,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1355 u89 89),(R (R Z7482 u77 77) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u50 (R u49 Z2532 49) 50),Z3874⟩,⟨⟨Z321,Z6918,Z321,Z321⟩,⟨(R u96 Z1557 96),(R Z7709 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2993 u114 114),Z4386⟩,⟨⟨Z631,(R Z7079 u77 77),Z631,Z631⟩,⟨Z1901,(R Z7810 u118 118),Z1901,Z1901⟩,(R u48 (R u32 Z3283 32) 48),Z4942⟩,⟨⟨(R u116 Z1030 116),(R (R Z7348 u89 89) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2205,Z3615,Z5356⟩⟩,⟨⟨⟨Z152,Z6804,Z152,Z152⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7522 u98 98),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,Z2749,Z4042⟩,⟨⟨Z359,Z6950,Z359,Z359⟩,⟨(R u96 Z1602 96),(R Z7734 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z3047 u115 115),Z4530⟩,⟨⟨Z735,(R Z7127 u89 89),Z735,Z735⟩,⟨Z1977,(R Z7847 u118 118),Z1977,Z1977⟩,Z3341,Z4981⟩,⟨⟨Z1133,Z7375,Z1133,Z1133⟩,(R u48 Z2253 48),Z3670,Z5659⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6847 u98 98),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1457 96),(R Z7541 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2823,Z4166⟩,⟨⟨(R u74 Z498 74),(R Z6993 u98 98),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7753 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3128 u57 57),Z4654⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7154,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2032 48),Z3451,Z5029⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7408 u77 77),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R (R Z2347 u77 77) u111 111),Z3741,(R Z6535 u98 98)⟩⟩,⟨⟨⟨Z272,(R Z6876 u118 118),Z272,Z272⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7564,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u113 Z2921 113),Z4294⟩,⟨⟨Z557,(R Z7029 u118 118),Z557,Z557⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7777 u118 118),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u110 Z3190 110),Z4923⟩,⟨⟨(R u19 Z941 19),(R Z7304 u77 77),(R u19 Z941 19),(R u19 Z941 19)⟩,Z2136,Z3521,Z5197⟩,⟨⟨(R u96 Z1244 96),(R (R Z7449 u77 77) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2407 48),Z3829,(R Z6733 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6786 u77 77),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u19 Z1369 19),(R Z7486 u77 77),(R u19 Z1369 19),(R u19 Z1369 19)⟩,(R u116 Z2674 116),Z3878⟩,⟨⟨Z330,Z6929,Z330,Z330⟩,⟨(R u96 Z1561 96),(R Z7715 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2999,Z4434⟩,⟨⟨Z640,Z7087,Z640,Z640⟩,⟨Z1922,Z7815,Z1922,Z1922⟩,Z3321,Z4947⟩,⟨⟨(R Z1036 u83 83),(R Z7353 u98 98),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2229,Z3619,Z5379⟩⟩,⟨⟨⟨Z184,(R (R Z6834 u89 89) u118 118),Z184,Z184⟩,⟨(R u32 Z1418 32),(R Z7527 u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u50 Z2753 50),Z4072⟩,⟨⟨Z380,Z6955,Z380,Z380⟩,⟨(R u96 Z1606 96),(R Z7739 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3075,Z4542⟩,⟨⟨Z742,(R (R Z7132 u98 98) u118 118),Z742,Z742⟩,Z1990,Z3385,Z4992⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7390 u118 118),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2295,Z3684,(R Z6059 u89 89)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u21 Z1474 21),Z7545,(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R Z2834 u115 115),Z4182⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6998 u98 98),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u50 Z1724 50),(R (R Z7762 u98 98) u118 118),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z3147,Z4694⟩,⟨⟨Z895,(R Z7165 u118 118),Z895,Z895⟩,(R u48 Z2045 48),Z3456,Z5036⟩,⟨⟨(R u32 Z1203 32),(R (R Z7435 u77 77) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 (R u110 Z2378 110) 112),Z3760,Z6713⟩⟩,⟨⟨⟨Z287,Z6881,Z287,Z287⟩,⟨(R u32 Z1522 32),(R (R Z7689 u89 89) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2933 113),Z4326⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z7054,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7789 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3222,Z4927⟩,⟨⟨(R (R u19 (R Z958 u17 17) 19) u51 51),(R Z7310 u98 98),(R (R u19 (R Z958 u17 17) 19) u51 51),(R (R u19 (R Z958 u17 17) 19) u51 51)⟩,(R (R Z2161 u10 10) u46 46),Z3531,Z5223⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z7453 u77 77),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u48 (R Z2471 u46 46) 48),Z3854,Z6739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21354 ok21354)
