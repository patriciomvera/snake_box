import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31870 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3260709) (lf 7748542335944778924082) (lf 2113602)) (node (lf 1071961176731410598) (lf 963886874261880899) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61029271330831) (lf 9371864826031473524794) (lf 61029271330831) (lf 61029271330831)) (node (lf 1958123) (lf 882782497342128140) (lf 1958123) (lf 1958123))) (node (node (lf 44531361882121) (lf 3539279) (lf 9224480056511715786868) (lf 44531361882121)) (node (lf 135802505322675) (lf 8043618169236979400728) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206611) (lf 141296639574028) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 7453286324582622838798) (lf 16846315699) (lf 16846315699))) (node (node (lf 102265185861787) (lf 3219847) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107741) (lf 8043537107742221467678) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 1044925284308811812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 16375513108) (lf 2056315) (lf 2056315))) (node (node (lf 1324087980348211239) (lf 837756396606275614) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1026937276964864197) (lf 9150539916047970631720) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 761937) (lf 1071967772794011722) (lf 761937) (lf 761937)) (node (lf 2105597) (lf 8781397866791225835556) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11342585993) (lf 3326251) (lf 135253084520516) (lf 11342585993)) (node (lf 11879686289) (lf 8043483056850111528976) (lf 11879686289) (lf 11879686289)) (node (lf 1071978770998050958) (lf 9372026963314640552008) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16174915757) (lf 107761535320076) (lf 16174915757) (lf 16174915757))) (node (node (lf 1243022086335823893) (lf 3318163) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825541145) (lf 8043492070646436053020) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 88520215658510) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028021) (lf 7748542316153569624078) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103914386186381) (lf 3539327) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309023) (lf 7822230222052832739358) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 1157555957258895398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067229403) (lf 7453232285785140805654) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 89464347826477860678565896) (lf 1116985074618228776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 7600878309163263246382) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777825) (lf 1157560360539963508) (lf 1777825) (lf 1777825)) (node (lf 3449251) (lf 7231925408891845099558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 135253487173706) (lf 95118293082253)) (node (lf 133053390700723) (lf 7895990169053459496976) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432137) (lf 9372081016405773746266) (lf 14027432137) (lf 14027432137)) (node (lf 62129856700463) (lf 747675606019375118) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782161559) (lf 3309929) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124059) (lf 7822230220953321111580) (lf 4094124059) (lf 4094124059)) (node (lf 1777753) (lf 91270269943828) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 9224480000436622770190) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550765582) (lf 702645109250031640) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 9150422816960100646942) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 13154394180) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227619420) (lf 8781559988681230073878) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959808045) (lf 918833285130903604) (lf 3959808045) (lf 3959808045)) (node (lf 129207314784459) (lf 7896026217641687826484) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876133) (lf 90169080578056) (lf 1876133) (lf 1876133)) (node (lf 3408145) (lf 127554489745446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1216014783430656015) (lf 3539273) (lf 137455463252086) (lf 1216014783430656015)) (node (lf 1098979476296319140) (lf 8043483061248158040088) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 133055269994707) (lf 9127075848) (lf 133055269994707) (lf 133055269994707)) (node (lf 13577380161132323012656) (lf 9224047654872394416142) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 972878685320454294) (lf 3309941) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 855787295844221082) (lf 7822338307344378200092) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 1157555956185153558) (lf 16711885001) (lf 16711885001)) (node (lf 1144050661371592886) (lf 1125991174495322132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319065) (lf 1143997876692082712) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 9372080983420424912926) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 14094180434) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711701987074490430) (lf 111061009776666) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12684992653) (lf 963872580610580538) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 9372026952319524274228) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 115457848393736) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424537) (lf 9003083055948826001446) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1237135) (lf 3211559) (lf 9076707909254282559538) (lf 1237135)) (node (lf 3288719377) (lf 1117010363385823299) (lf 3288719377) (lf 3288719377)) (node (lf 12322920488879407095822) (lf 9150566947541339553850) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16040943819) (lf 7748308127873434304524) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 7896134288639582126104) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 801729253753634828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867093) (lf 107761669537806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250970779) (lf 3375485) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091067) (lf 8043555122140730982430) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 1157560355171254308) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732002907) (lf 1126010965704917012) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 100617059377319) (lf 954849988058832926) (lf 100617059377319) (lf 100617059377319)) (node (lf 125358554316997) (lf 9372062974519473537064) (lf 125358554316997) (lf 125358554316997)) (node (lf 106390194915959185433296928) (lf 1071972170840522834) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 107763145932836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261177481) (lf 3457327) (lf 8781560013969997512772) (lf 110512261177481)) (node (lf 16174686353) (lf 7526983229984559317008) (lf 16174686353) (lf 16174686353)) (node (lf 7583965263) (lf 9372026965513663807564) (lf 7583965263) (lf 7583965263)) (node (lf 16980222125) (lf 111060070252556) (lf 16980222125) (lf 16980222125))) (node (node (lf 1237015) (lf 3473761) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9371657643955939688476) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 882794047180668942) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 9076707889463073259534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282853224602) (lf 756683906732064784) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341855) (lf 9371756724247253647390) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 1157532868319674418) (lf 6241869909) (lf 6241869909)) (node (lf 140204578791611) (lf 7748515298953851863062) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 128104447402149) (lf 927836086473351212) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249731208) (lf 7600959373956556062766) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 876611) (lf 76974940848136) (lf 876611) (lf 876611)) (node (lf 3383707) (lf 8560090982201348735014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94568470151309) (lf 3547567) (lf 134154512400466) (lf 94568470151309)) (node (lf 64324987412501) (lf 7822257235954015617040) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 88520082333708) (lf 16174948497) (lf 16174948497)) (node (lf 13503584176538449985582) (lf 909805195020632078) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429905047) (lf 3285391) (lf 14429905047) (lf 14429905047)) (node (lf 67624193450011) (lf 8043600157037493141532) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 107762944606228) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672243) (lf 945838390622994452) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7010483411371519295630) (lf 810731500307120152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1056817) (lf 8043681222930297585694) (lf 1056817) (lf 1056817)) (node (lf 14832803997) (lf 1157540566109143108) (lf 14832803997) (lf 14832803997)) (node (lf 14020102025498824769596) (lf 9224443976037650251798) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 163831125229612) (lf 981883680853614644) (lf 163831125229612) (lf 163831125229612)) (node (lf 128656686547147) (lf 7822257255745224917044) (lf 128656686547147) (lf 128656686547147)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 137450094542886) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13892722831) (lf 3342667) (lf 9224317903835385970762) (lf 13892722831)) (node (lf 65425170161715) (lf 8043492068447412797464) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135158341) (lf 1157540562082611208) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194321) (lf 8559982882616152113166) (lf 16175194321) (lf 16175194321))) (node (node (lf 32437673631771) (lf 3228023) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 8043735265026314502172) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 882794047985975322) (lf 1794139) (lf 1794139)) (node (lf 66528440393817) (lf 945853783786012692) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1315079681447624741) (lf 810733699330375708) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 9297942731852075089960) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 17248878696) (lf 17114587355) (lf 17114587355)) (node (lf 140204310388959) (lf 134150754304026) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3154436111) (lf 927851479636181059) (lf 3154436111) (lf 3154436111)) (node (lf 13758980293) (lf 9371846809433940754486) (lf 13758980293) (lf 13758980293)) (node (lf 1117024664621449384) (lf 135249057988616) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244315) (lf 107764085456946) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 22541666230281) (lf 3424553) (lf 9003083062545895768114) (lf 22541666230281)) (node (lf 3288670225) (lf 1144046255204073539) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491851) (lf 9298239979323086733370) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980467917) (lf 8560027917512914272268) (lf 16980467917) (lf 16980467917))) (node (node (lf 6493974569610265067656) (lf 3539285) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653869361651925142) (lf 6420178592157042720796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 9396297740) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1675407239156768852) (lf 9076680867865308987406) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 51129237069845) (lf 3473789) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992669) (lf 7379481342685233922078) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 909818389160312865) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243630651) (lf 1126030756914511892) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1384489) (lf 1144001175226966046) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9371765739143089799212) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 1157555961688080488) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 127554355527716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740957921293) (lf 3277107) (lf 9002956971651933814852) (lf 24740957921293)) (node (lf 168228903354419) (lf 6862945479326081286160) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 9150548947436481200212) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063197843628) (lf 134149814779916) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 47832447049751) (lf 3162467) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 6862963500321660567580) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 945844441963970574) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298276040563618382004) (lf 9002956941965119864846) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 17044242358287) (lf 837748700024881168) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 9371765731446508404766) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 1157552659529269298) (lf 6241820749) (lf 6241820749)) (node (lf 9372081034555501134042) (lf 111060741341206) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 128104984289445) (lf 927837185984978990) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 9371864819434403758126) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 7748272096877392019464) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 7748515307749944885286) (lf 3178765) (lf 3178765)))) (node (node (node (lf 918828892453732493) (lf 3260741) (lf 134155988795496) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 8043681215233716191248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157712302146) (lf 725156514947497992) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140203773485263) (lf 1125977980355641358) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759285257) (lf 3441009) (lf 31337759285257) (lf 31337759285257)) (node (lf 8254873627) (lf 7600896313666168111132) (lf 8254873627) (lf 8254873627)) (node (lf 103972048106303450790821912) (lf 127554154201108) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204444672183) (lf 1098962979258581012) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843072142) (lf 918817891968114712) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564849) (lf 9371900839435329765406) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 1157559257807093828) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 9076545766473557393434) (lf 16980549821) (lf 16980549821))) (node (node (lf 1417261) (lf 837769590745808950) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 7822320306140008218676) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 7748434226463977652232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 9002920926362240368678) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11745353871) (lf 3457357) (lf 9003083075740035301450) (lf 11745353871)) (node (lf 65424633159703) (lf 6715425574329711493144) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1098966828892192776) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 9002749776382260445198) (lf 16577896691) (lf 16577896691))) (node (node (lf 1270046982769180699) (lf 3375481) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 8855419025868775440412) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1098966830100152346) (lf 52232909840411) (lf 52232909840411)) (node (lf 113643749955257345633878072) (lf 13153894420) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413531813) (lf 927827290380328988) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 9371765736944066543656) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 17248977012) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 8781596019677272358938) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7449468943) (lf 1117002666804314179) (lf 7449468943) (lf 7449468943)) (node (lf 13758980237) (lf 9371900852629469298742) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052578913616040) (lf 9224416946743304585224) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440925) (lf 9224254840246463135794) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1188972293469110281) (lf 3195179) (lf 115461874925636) (lf 1188972293469110281)) (node (lf 11879702697) (lf 7895891089861657165840) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728590) (lf 9371864833728054919240) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175112397) (lf 8781397853597086302220) (lf 16175112397) (lf 16175112397))) (node (node (lf 7674638256168252833928) (lf 3539287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1098966829160628236) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576213) (lf 130851414065166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 3383707) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341815) (lf 6715425577628246376478) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 1157540564095877158) (lf 138003407855819) (lf 138003407855819)) (node (lf 13946297033705294348346) (lf 7453223278585886048278) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57727112241161) (lf 918826688061136936) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 9371873825534146887724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105565) (lf 1157562558757945448) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 137449960325156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1206988891270283277) (lf 3359031) (lf 115462277578826) (lf 1206988891270283277)) (node (lf 133602945179827) (lf 7822194185559232315408) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574827) (lf 8781559983183671934988) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1252047979033116695) (lf 3309923) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622809) (lf 6862972507520915324956) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101266) (lf 1125988427059118094) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2023543) (lf 9003083042754686468110) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915343) (lf 963849490866397200) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 7822257243650597011486) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 1157560356110778418) (lf 6241755165) (lf 6241755165)) (node (lf 9372076526007534436538) (lf 134150485868566) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8560081976655523119240) (lf 1116988373153112110) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328513094859710530) (lf 9372026949020989390894) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 15638241477) (lf 7231799291609604079624) (lf 15638241477) (lf 15638241477)) (node (lf 3244303) (lf 9076680881059448520742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43433863553039) (lf 3408201) (lf 135255903092846) (lf 43433863553039)) (node (lf 134702322573477) (lf 9372080975723843518480) (lf 134702322573477) (lf 134702322573477)) (node (lf 133605361361107) (lf 747686057956655112) (lf 133605361361107) (lf 133605361361107)) (node (lf 1080995317913600174) (lf 7748308128972945932302) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84628054252200188107210760) (lf 3539313) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015911276699) (lf 9150422815860589019164) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 137449758998548) (lf 14564384921) (lf 14564384921)) (node (lf 140204310192311) (lf 11140382740) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270361) (lf 981868287690825752) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 9298140884738121613342) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 13557309514) (lf 6376087583) (lf 6376087583)) (node (lf 69827243663455) (lf 7748434236359582302234) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11879686309) (lf 1144014369366499382) (lf 11879686309) (lf 11879686309)) (node (lf 51132458639373) (lf 7896134304032744914996) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621361843598065704) (lf 7453367386077380771848) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3277079) (lf 9002956955159259398182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187857) (lf 3408207) (lf 9224480033421971603530) (lf 1187857)) (node (lf 101717107957911) (lf 7896017195049270280216) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 1125988426656464904) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846348531) (lf 8781397854696597929998) (lf 16846348531) (lf 16846348531))) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 9372026939125384740892) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 1157562553523453978) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812360888) (lf 13556596756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125355869667493) (lf 1116978477548462108) (lf 125355869667493) (lf 125355869667493)) (node (lf 1459212463588810818) (lf 8043681228427855724584) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 778333) (lf 16778535034) (lf 778333) (lf 778333)) (node (lf 1056893) (lf 6567788577942053109796) (lf 1056893) (lf 1056893))) (node (node (lf 131403519221903) (lf 963883575726948419) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 9372062982216054931510) (lf 13758931085) (lf 13758931085)) (node (lf 909419) (lf 78074720927756) (lf 909419) (lf 909419)) (node (lf 3490079) (lf 130853829984306) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1171593) (lf 3309861) (lf 8560199075189475590194) (lf 1171593)) (node (lf 1071961176731410574) (lf 1080980466318344259) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12322920488879407095882) (lf 8043708259921224646714) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 2056427) (lf 9395404812) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398537) (lf 3162451) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617327796375) (lf 7822320290746845429784) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 1157509776025010188) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 7748434229762512535566) (lf 16309182643) (lf 16309182643))) (node (node (lf 119857371906203) (lf 3244411) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107381) (lf 9371702681051725103134) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 1157555957124677668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827377979499) (lf 16509747220) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 161631296618535) (lf 900806791725080606) (lf 161631296618535) (lf 161631296618535)) (node (lf 116561924391109) (lf 9298113868637915480104) (lf 116561924391109) (lf 116561924391109)) (node (lf 729169) (lf 1157555959674814538) (lf 729169) (lf 729169)) (node (lf 2105593) (lf 97867541135396) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13490069641) (lf 3391789) (lf 137452107808836) (lf 13490069641)) (node (lf 16174686381) (lf 6346391609265000529936) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9371873843126332932172) (lf 1712209) (lf 1712209)) (node (lf 16980418765) (lf 7748515293456293724172) (lf 16980418765) (lf 16980418765))) (node (node (lf 1243039678521868309) (lf 3375457) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639529) (lf 8855148809891132719132) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 141296773791758) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641205941) (lf 8560199055398266290190) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 121506572230797) (lf 684626312694005776) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341879) (lf 7896017198347805163550) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 1157559255793827878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067163867) (lf 97866601611286) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 97318121824421) (lf 783720897659125804) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 9150404811357684154414) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105553) (lf 1157562559563251828) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 97867675353126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112710479126669) (lf 3473729) (lf 137452510462026) (lf 112710479126669)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9372063014101892137072) (lf 14027432081) (lf 14027432081)) (node (lf 69826438094895) (lf 801718802353127438) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282224791) (lf 3342697) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232283) (lf 7896017197248293535772) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 141298384551956) (lf 5973401673) (lf 5973401673)) (node (lf 1684415537923153974) (lf 882787994900283412) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 87421577519247) (lf 711652308504789016) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 9297996769550045495326) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 17248583748) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227619388) (lf 9076707893861119770646) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7181033517) (lf 927840484519862324) (lf 7181033517) (lf 7181033517)) (node (lf 129207314800843) (lf 9371765743541136310324) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 7453223270889304653832) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 130853024677926) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1216014783430770703) (lf 3162443) (lf 8560235117180634153034) (lf 1216014783430770703)) (node (lf 1098981675319574692) (lf 6641539518842936737816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 133055538430163) (lf 10805641224) (lf 133055538430163) (lf 133055538430163)) (node (lf 111225898279995991730552880) (lf 84671925010446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7969822190145161576584) (lf 3342709) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261234) (lf 8043699236229295472668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564270233) (lf 1125988427595989014) (lf 14564270233) (lf 14564270233)) (node (lf 1144050111280234678) (lf 882803388063301652) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319057) (lf 711654507528044572) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 7379481348182792060968) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 14093918290) (lf 8523603999) (lf 8523603999)) (node (lf 140204578889967) (lf 115459056353306) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 846773498580074636) (lf 981886979388497978) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432139) (lf 9372062981116543303732) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 127552476479496) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473689) (lf 9076870032243798425638) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1368207) (lf 3260711) (lf 9224281861844227407922) (lf 1368207)) (node (lf 7583703087) (lf 1144031961552699459) (lf 7583703087) (lf 7583703087)) (node (lf 12322920488879339945998) (lf 9298140900131284402234) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250187) (lf 84671790792716) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849055752) (lf 3342675) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968320663) (lf 9372026936926361485336) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 882794047046451212) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727597867061) (lf 7748515294555805351950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 882796797234806822) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732002875) (lf 1071972167417741332) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 11745435815) (lf 963857187447791646) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 7600842279266732589100) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 1157555960211685458) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 8560172045895129923620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3162419) (lf 9076707919149887209540) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 8043492064049366286352) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 9372062994310682837068) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063198040268) (lf 115458116829196) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 30238650343447) (lf 3490145) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 6862945485923151052828) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822102) (lf 10805690382) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 134705544077493) (lf 9224281842053018107918) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8117414157133615939724) (lf 774698305241579536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 6863008537417445982238) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 11946696754) (lf 6241869901) (lf 6241869901)) (node (lf 140204578660539) (lf 8781532967083465801750) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104984289447) (lf 837765192699297838) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 8855337970971087274030) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 23757406274) (lf 7231763262812585050120) (lf 23757406274) (lf 23757406274)) (node (lf 3178761) (lf 8781451911086266007590) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112160656195725) (lf 3178821) (lf 135254024044626) (lf 112160656195725)) (node (lf 64325255864357) (lf 8043618164838932889616) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 141302814277665) (lf 1728595) (lf 1728595)) (node (lf 140203907735759) (lf 945833992576466958) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386419859607) (lf 3342703) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3959840795) (lf 9371765730346996776988) (lf 3959840795) (lf 3959840795)) (node (lf 8120901705) (lf 1318932) (lf 8120901705) (lf 8120901705)) (node (lf 136905775538391) (lf 1098960780235292692) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191075032088930599054) (lf 819738699561877528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788214909369626001440) (lf 8043699237328807100446) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 1044942876494856260) (lf 16980353229) (lf 16980353229)) (node (lf 16980599029) (lf 90170288537626) (lf 16980599029) (lf 16980599029))) (node (node (lf 163834346455084) (lf 1080962874132160564) (lf 163834346455084) (lf 163834346455084)) (node (lf 128657491853515) (lf 7896044232040197341236) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642313) (lf 7231925392399170682888) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 7748542329347709157414) (lf 3178773) (lf 3178773)))) (node (node (node (lf 96217938927759) (lf 3375437) (lf 8781695125257353756746) (lf 96217938927759)) (node (lf 30239992635415) (lf 6641584554839210524696) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1157552656710696968) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194289) (lf 90169483231246) (lf 16175194289) (lf 16175194289))) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 8043744272225569259548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278171) (lf 10805788698) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528306077785) (lf 1071954575231434772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 160531650773029) (lf 837755297094647836) (lf 160531650773029) (lf 160531650773029)) (node (lf 9445588753034933305504) (lf 9371729708147047514152) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 15973228654) (lf 14967070879) (lf 14967070879)) (node (lf 140204310388927) (lf 135250265948186) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7449468967) (lf 954873077803057219) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 9371864823832450269238) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992018976014504) (lf 137448081276936) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277083) (lf 7453367409167124955186) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 40133852274697) (lf 3506473) (lf 9224443991430813040690) (lf 40133852274697)) (node (lf 7583703081) (lf 1144050653250650179) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 9372026955618059157562) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980467885) (lf 7231871351402665394188) (lf 16980467885) (lf 16980467885))) (node (node (lf 7674566190327676371080) (lf 3359063) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076626847213796245654) (lf 6641539521041959993372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854716100) (lf 17248124940) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1675405039931916340) (lf 111060204470286) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 33537051025421) (lf 3506557) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 7600842271570151194654) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 909818394999078950) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243499579) (lf 84672461881366) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 31338833174565) (lf 810740296400142376) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098593321028) (lf 8043618180232095678508) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1826977) (lf 1099005863232700520) (lf 1826977) (lf 1826977)) (node (lf 3260675) (lf 130852890460196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42333143965709) (lf 3309875) (lf 9076743947946906239044) (lf 42333143965709)) (node (lf 168229171789875) (lf 7379454313390888255504) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 9150666041026793046100) (lf 7583965257) (lf 7583965257)) (node (lf 1135035764260307116) (lf 135249326424076) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 1252030385236410391) (lf 3195235) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622837) (lf 7822194192156302082076) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 1157552657113350158) (lf 135804653068499) (lf 135804653068499)) (node (lf 9150688575524852891828) (lf 9076743918260092289038) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 34636696870935) (lf 900799095143686160) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 7379535385880762466334) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 1157555958064201778) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034555501134010) (lf 115458787917846) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128104447385737) (lf 963865983540813870) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081294923) (lf 9150539919346505515054) (lf 50033081294923) (lf 50033081294923)) (node (lf 16242262244) (lf 9126969352) (lf 16242262244) (lf 16242262244)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171471) (lf 3293509) (lf 135255500439656) (lf 1171471)) (node (lf 101716973740197) (lf 9371864802941729341456) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157846519874) (lf 1157502079175065608) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140203773255855) (lf 5682272792713718054926) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 48929945329673) (lf 3457393) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648923) (lf 7822257242551085383708) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 134151224066068) (lf 14564384981) (lf 14564384981)) (node (lf 136905775308983) (lf 11006148628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1318945) (lf 927825091357073432) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 8043744273325080887326) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 1157560357318737988) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345000124) (lf 9224119719063502241818) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4094009381) (lf 954863182198366262) (lf 4094009381) (lf 4094009381)) (node (lf 51132458688581) (lf 7896107282434980642868) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621361844068098120) (lf 8781451894593591590920) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326229) (lf 9076707902657212792870) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13892837519) (lf 3490125) (lf 9224444004624952574026) (lf 13892837519)) (node (lf 93694038668630720082395158) (lf 6862999526919656341528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 1157559253780561928) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 7231871352502177021966) (lf 16846332147) (lf 16846332147))) (node (node (lf 1270064574955225115) (lf 3408249) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124061) (lf 9150566931048665137180) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195803) (lf 1157559254988521498) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905775554793) (lf 909834881834975252) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905692598437) (lf 963856087936163868) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 7379535391378320605224) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 16509747233) (lf 17114587343) (lf 17114587343)) (node (lf 9445881518900173848766) (lf 9003056027753991962650) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 61026049777679) (lf 1144024264971190339) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 9371927874227233570870) (lf 14027432133) (lf 14027432133)) (node (lf 1925227) (lf 9224443968341068857352) (lf 1925227) (lf 1925227)) (node (lf 3473693) (lf 111062620389426) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1188989885655154697) (lf 3244331) (lf 127556503011396) (lf 1188989885655154697)) (node (lf 11879702673) (lf 5829873768000938803216) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656526) (lf 8855365006862502707272) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175112365) (lf 97865930522636) (lf 16175112365) (lf 16175112365))) (node (node (lf 29139004497941) (lf 3211609) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 7600770212876601507868) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 1157559254048997388) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 134149948997646) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280084) (lf 3441023) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 6862999530218191224862) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 1044926383820439590) (lf 120410684874907) (lf 120410684874907)) (node (lf 13946306040904549089338) (lf 8560027923010472411158) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 26940786647049) (lf 927833887450095656) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 9372026947921477763116) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810593) (lf 1157559260625666158) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 9224281854147646013476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1207006483456327693) (lf 3350935) (lf 127556905664586) (lf 1207006483456327693)) (node (lf 1089973376620331187) (lf 9371720687753653223440) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448521) (lf 9372026971011221946454) (lf 14027448521) (lf 14027448521)) (node (lf 62129856929839) (lf 8781695091172493295628) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671562903) (lf 3342691) (lf 10671562903) (lf 10671562903)) (node (lf 9150418326558640242840) (lf 7600842270470639566876) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917878962176150) (lf 141297310679060) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827109511255) (lf 9224443971639603740686) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431771) (lf 981863889644314640) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 7896044219945569435678) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 1125997774183022642) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 135249997512726) (lf 2072701) (lf 2072701))) (node (node (lf 8560118005452542083208) (lf 819754092724666420) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328519691929477186) (lf 9372062977818008420398) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 15638241445) (lf 82472499068936) (lf 15638241445) (lf 15638241445)) (node (lf 3293455) (lf 9224254833649393369126) (lf 3293455) (lf 3293455)))) (node (node (node (lf 43433863667727) (lf 3424585) (lf 137454926381166) (lf 43433863667727)) (node (lf 846777897163571364) (lf 5829873772398985314328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 133605361377491) (lf 1157516372826439688) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144046262788145326) (lf 8559964868217642598414) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 84628054252200188107194376) (lf 3178869) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001528610995) (lf 9297996768450533867548) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 1157516373765963798) (lf 14564368585) (lf 14564368585)) (node (lf 1144050661371822294) (lf 909818389160312852) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270353) (lf 1080947480969371672) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 9371927861033094037534) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 13557047370) (lf 6376054863) (lf 6376054863)) (node (lf 69826975227999) (lf 107762474844186) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11879686285) (lf 900822184887869498) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493458500) (lf 7896161325630509187124) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835899561) (lf 8560172030501967134728) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326231) (lf 9224317884044176670758) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9346855575561) (lf 3440975) (lf 9224444009022999085138) (lf 9346855575561)) (node (lf 135802102669491) (lf 9150395792063801491480) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 725157614727577612) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 9002758783581515202574) (lf 16577880275) (lf 16577880275))) (node (node (lf 120407194837147) (lf 3506553) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 6641584558137745408030) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 747687708901818404) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302812229816) (lf 14093533204) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125356406538405) (lf 1144000075715338268) (lf 125356406538405) (lf 125356406538405)) (node (lf 1459212463857246274) (lf 8855337967672552390696) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 778329) (lf 17249026170) (lf 778329) (lf 778329)) (node (lf 1056889) (lf 7231871364596804927524) (lf 1056889) (lf 1056889))) (node (node (lf 131404458746023) (lf 1080977167783411779) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 9372080996614564446262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255266891) (lf 7748272099076415275020) (lf 8255266891) (lf 8255266891)) (node (lf 3178789) (lf 134152364916786) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1237129) (lf 3326245) (lf 8781560004074392862770) (lf 1237129)) (node (lf 8781505959783715618958) (lf 1117009263874179139) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423588720623630) (lf 8043735281518988918842) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1925323) (lf 1125976880844013580) (lf 1925323) (lf 1925323))) (node (node (lf 82208726765350394861289480) (lf 3195219) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968418983) (lf 7822338305145354944536) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 747686058225090572) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 8560090969007209201678) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 981886983952629915) (lf 3277179) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 6862963501421172195358) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1098968479837356068) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827377979483) (lf 16778215444) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 161631833489447) (lf 918821190502998046) (lf 161631833489447) (lf 161631833489447)) (node (lf 125358017413317) (lf 9150666016837537234984) (lf 125358017413317) (lf 125358017413317)) (node (lf 1056857) (lf 1126010968322555978) (lf 1056857) (lf 1056857)) (node (lf 2105585) (lf 7453286336677250744356) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13490266249) (lf 3457325) (lf 7748542345840383574084) (lf 13490266249)) (node (lf 11879653521) (lf 6862900443329807499280) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 9371900864724097204300) (lf 5436465229) (lf 5436465229)) (node (lf 16980418733) (lf 8560172032700990390284) (lf 16980418733) (lf 16980418733))) (node (node (lf 1243039680132481045) (lf 3408225) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639513) (lf 9150296715071022415900) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 725164211931660302) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641074869) (lf 8781559984283183562766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121508719730843) (lf 702640711203520528) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 8043591150937750011934) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 1125991177113255974) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067032763) (lf 107762206408726) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335525) (lf 900814488306475052) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045380) (lf 9371765740242601426990) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1712289) (lf 1126035157578367094) (lf 1712289) (lf 1712289)) (node (lf 3514795) (lf 7453286337776762372134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 3506497) (lf 127557442535506) (lf 112711552868493)) (node (lf 29140480991253) (lf 7379517363785671557136) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 9372081028500401651824) (lf 16174948553) (lf 16174948553)) (node (lf 13503584177088541573198) (lf 882783596853755918) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 4228341811) (lf 8043591149838238384156) (lf 4228341811) (lf 4228341811)) (node (lf 5973401625) (lf 97867339808788) (lf 5973401625) (lf 5973401625)) (node (lf 1684412239320891446) (lf 10066509844) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 105014032031895) (lf 756688304778575896) (lf 105014032031895) (lf 105014032031895)) (node (lf 466993) (lf 9371783745845017919518) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 1157536168062566468) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 9224281846451064619030) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7181131821) (lf 954862082686738484) (lf 7181131821) (lf 7181131821)) (node (lf 1053962173398221003) (lf 7527109350565335220276) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16443547813) (lf 9224110701968642834440) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 134151559610406) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10671497359) (lf 3244363) (lf 9002956974950468698186) (lf 10671497359)) (node (lf 1098981675520925860) (lf 6862900447727854010392) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133055538446547) (lf 9127862280) (lf 133055538446547) (lf 133055538446547)) (node (lf 13577380161131920359472) (lf 7453178238191565750286) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454280) (lf 3162487) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9224227824150620029082) (lf 9371864809538799108124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 747686059164614682) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 11945787412) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 774704902311346204) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 8855220874082240544808) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 17248698450) (lf 14967070935) (lf 14967070935)) (node (lf 140204578824415) (lf 127553684439066) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1433647) (lf 1116994970222878778) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 8043618185729653817398) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 130851011411976) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490073) (lf 9224443984833743274022) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1368215) (lf 3309863) (lf 8560235103986494619698) (lf 1368215)) (node (lf 3288702993) (lf 1117012562409111619) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967755) (lf 9371927876426256826426) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175161549) (lf 7748326142271943819276) (lf 16175161549) (lf 16175161549))) (node (node (lf 79724190736521) (lf 3391829) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 6198817663272125448220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 9395511308) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528305913909) (lf 8560172033800502018062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944730714125) (lf 3416479) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 6715398556030482104350) (lf 12685058205) (lf 12685058205)) (node (lf 121510733373595) (lf 11141390374) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731871803) (lf 1126027458379579412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12282355879) (lf 1080950779504255006) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 8855220876281263800364) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827033) (lf 1157559258746617938) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 111061680865316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294652559497) (lf 3195187) (lf 8560235113882099269700) (lf 900812294652559497)) (node (lf 1466419) (lf 9371657637358869921808) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9372081008709192351820) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063198040236) (lf 127552744914956) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 7379454319987958022172) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 17248141326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513108) (lf 8560235084195285319694) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 990895282853224588) (lf 783705504496336912) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325103) (lf 7379517371482252951582) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 17248436274) (lf 8389369947) (lf 8389369947)) (node (lf 138005018534075) (lf 9002893895968383074326) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 101716168335497) (lf 900815587818102830) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874766045320) (lf 9150485876150976970798) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 107763280150566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112161729937549) (lf 3195205) (lf 137453047332946) (lf 112161729937549)) (node (lf 33538661720085) (lf 7600959357463881646096) (lf 33538661720085) (lf 33538661720085)) (node (lf 50033618231379) (lf 134151224172660) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203907735727) (lf 1071934784021889038) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 3375473) (lf 1253401) (lf 1253401)) (node (lf 8254873651) (lf 7379535384781250838556) (lf 8254873651) (lf 8254873651)) (node (lf 5973286937) (lf 111061479538708) (lf 5973286937) (lf 5973286937)) (node (lf 136905775538359) (lf 1125982378402168852) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140627843104918) (lf 837753098071392280) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564861) (lf 8043708244528061857822) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1157555959272161348) (lf 14832738461) (lf 14832738461)) (node (lf 16980599005) (lf 91269800181786) (lf 16980599005) (lf 16980599005))) (node (node (lf 163834346553388) (lf 1116991671687995444) (lf 163834346553388) (lf 163834346553388)) (node (lf 128657491869899) (lf 8043618184630142189620) (lf 128657491869899) (lf 128657491869899)) (node (lf 66528037642281) (lf 97865662087176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 8560199068592405823526) (lf 3195157) (lf 3195157)))) (node (node (node (lf 113810124972175) (lf 3391821) (lf 9003056054142271029322) (lf 113810124972175)) (node (lf 65424633258023) (lf 6862945483724127797272) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 1071945231127920648) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175145169) (lf 7748371179367729233934) (lf 16175145169) (lf 16175145169))) (node (node (lf 50031738724379) (lf 3309943) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 9298122869240100470812) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 17248239642) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950812216) (lf 1098976173398310932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 160532187643941) (lf 900805692213452828) (lf 160532187643941) (lf 160532187643941)) (node (lf 565315) (lf 7896017203845363302440) (lf 565315) (lf 565315)) (node (lf 14967038159) (lf 17248927854) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099734106334) (lf 137449289236506) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228243471) (lf 963880277192015939) (lf 4228243471) (lf 4228243471)) (node (lf 14832738507) (lf 9371873831031705026614) (lf 14832738507) (lf 14832738507)) (node (lf 1117020815994978472) (lf 8560199052099731406856) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293467) (lf 7748515314347014651954) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 40134926016521) (lf 3522857) (lf 9224471013028577312818) (lf 40134926016521)) (node (lf 7583703057) (lf 6420151563962208682000) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 9372062984415078187066) (lf 131406606491791) (lf 131406606491791)) (node (lf 15772262573) (lf 91268860657676) (lf 15772262573) (lf 15772262573))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 6862900449926877265948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 945844441829752844) (lf 1761367) (lf 1761367)) (node (lf 1675407238955171892) (lf 115458251046926) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51129237069837) (lf 3539325) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091037) (lf 8043564129339985739806) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 909818392851595302) (lf 122610245066907) (lf 122610245066907)) (node (lf 67627146502203) (lf 7231862349700968775702) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 22542605918217) (lf 837761894164414504) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 7822338316140471222316) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1810649) (lf 1157559260223012968) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217707533) (lf 3326259) (lf 8781695121958818873412) (lf 42334217707533)) (node (lf 168229171806259) (lf 7822176171160722800656) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 9372026969911710318676) (lf 5436416017) (lf 5436416017)) (node (lf 1135039062795190444) (lf 137448349712396) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 1252047977422454807) (lf 3228003) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416524441) (lf 8043555121041219354652) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 1071945231530573838) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298262528114529304756) (lf 8781695092272004923406) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52228882915351) (lf 918813493921603600) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 7527109338470707314718) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 1098976176418750514) (lf 6241820701) (lf 6241820701)) (node (lf 9372081034554964132026) (lf 127553416003606) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6789194545579406164104) (lf 981880382318731310) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 58829174317131) (lf 9371900848231422787630) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908965) (lf 1125974681820758024) (lf 1908965) (lf 1908965)) (node (lf 3293453) (lf 8781532975879558823974) (lf 3293453) (lf 3293453)))) (node (node (node (lf 25840603766799) (lf 3342661) (lf 137454523727976) (lf 25840603766799)) (node (lf 134702591025331) (lf 9372026932528314974224) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410953392339) (lf 141296371138568) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144046262788374734) (lf 6567716508253387145230) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 84626873552489231146975240) (lf 3482023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 8043618171436002656284) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 141303619682324) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421719) (lf 1125990074983677972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270367) (lf 954846689523949592) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 8855419026968287068190) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 1126007669787672644) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 7231925402294775332890) (lf 2089087) (lf 2089087))) (node (node (lf 3020201997) (lf 1116992771199623222) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 7822338320538517733428) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098088) (lf 9002812823478508863496) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162391) (lf 9224281855247157641254) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13892968591) (lf 3539277) (lf 9076897073632771997770) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 7379508360984463310872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1107974028146950152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 91268994875406) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270064576834273307) (lf 3424633) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9298140883638609985564) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 1157560354500165658) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 1044942872669356052) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229502117) (lf 981870486714081308) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 8043618178033072422952) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 16510099574) (lf 14966972575) (lf 14966972575)) (node (lf 2105473) (lf 9224416956638909235226) (lf 2105473) (lf 2105473))) (node (node (lf 91277957943850287122137102) (lf 1117004865827602499) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 9372026953419035902006) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 9224470989938833129480) (lf 8255299691) (lf 8255299691)) (node (lf 3490077) (lf 115460666966066) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1188989886728896521) (lf 3260715) (lf 130855037943876) (lf 1188989886728896521)) (node (lf 16174686383) (lf 6420169578360718196752) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 9371873840927309676616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517069) (lf 7748434228663000907788) (lf 16980517069) (lf 16980517069))) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 7822131141761518780444) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907539) (lf 1125988426924900364) (lf 65427317907539) (lf 65427317907539)) (node (lf 134706483601589) (lf 135249460641806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663781805736280076) (lf 3473791) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 7379508364282998194206) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 1157552658723962918) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204713140467) (lf 9002749780780306956310) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112224777) (lf 963862685005930536) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 9371756733043346669614) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777873) (lf 1157560360137310318) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 9224317882944665042980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530069517) (lf 3375425) (lf 130855440597066) (lf 1207006484530069517)) (node (lf 133053122248883) (lf 6715398548333900709904) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948559) (lf 9372062999808240975958) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574799) (lf 9224416948942327840780) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118208171548823) (lf 3178857) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 8043564128240474112028) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 88521021014036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511223) (lf 9076897040647423164430) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696838159) (lf 1080943082922860560) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 8043618172535514284062) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 13153894433) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084797) (lf 137449020801046) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8560118009301034123400) (lf 837768491234181172) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12175328519692063694914) (lf 9372080992216517935150) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007269) (lf 84671522357256) (lf 2007269) (lf 2007269)) (node (lf 3326223) (lf 111061815083046) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1215997190170869775) (lf 3457353) (lf 135256305746036) (lf 1215997190170869775)) (node (lf 9002857885867424759972) (lf 6641530511643681980440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089990970954121427) (lf 1157522969896304648) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1144045712696787118) (lf 9002686725987477143566) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 119309428007063) (lf 3195253) (lf 119309428007063) (lf 119309428007063)) (node (lf 138001528610971) (lf 9371783744745506291740) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 10805755926) (lf 16711885013) (lf 16711885013)) (node (lf 1144050661371822262) (lf 945847186716147732) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319071) (lf 1116976278525206552) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 17248632906) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 9076680874462378754074) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12684992677) (lf 918836583665786938) (lf 12684992677) (lf 12684992677)) (node (lf 100344237589254090412032012) (lf 9150539922645040398388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 9224254817156718952456) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375385) (lf 8781695105466144456742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 26939175854089) (lf 3457359) (lf 9076897078030818508882) (lf 26939175854089)) (node (lf 135802102669479) (lf 7379517368183718068248) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 1157503178955145228) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 7231925395697705566222) (lf 16577880243) (lf 16577880243))) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 6862945487022662680606) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 11007172644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302006923448) (lf 15570108436) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125356406571173) (lf 783713201077731358) (lf 125356406571173) (lf 125356406571173)) (node (lf 117111747322053) (lf 9371846801737359360040) (lf 117111747322053) (lf 117111747322053)) (node (lf 778321) (lf 945866983227408458) (lf 778321) (lf 778321)) (node (lf 1056881) (lf 91270471270436) (lf 1056881) (lf 1056881))) (node (node (lf 131403384938639) (lf 1117005965339246659) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 8043681238323460374586) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 8559928838321111941132) (lf 1007723) (lf 1007723)) (node (lf 3195173) (lf 135251876560946) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1368201) (lf 3162407) (lf 9002920932959310135346) (lf 1368201)) (node (lf 3288719405) (lf 1144030862041055299) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758551566) (lf 8855419042361449857082) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846282987) (lf 82472767504396) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968418967) (lf 9371864807339775852568) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206597) (lf 1157516373094875148) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 9002812826777043746830) (lf 2007157) (lf 2007157))) (node (node (lf 119859250954395) (lf 3342715) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107357) (lf 7527046288075924013086) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 1157559255659610148) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979451) (lf 1044946171204288532) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 161631833538599) (lf 927828389891956766) (lf 161631833538599) (lf 161631833538599)) (node (lf 125358554284229) (lf 9372026945722454507560) (lf 125358554284229) (lf 125358554284229)) (node (lf 1056849) (lf 1157552661676752978) (lf 1056849) (lf 1056849)) (node (lf 3162371) (lf 8560090981101837107236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187435657) (lf 3506477) (lf 8560199085085080240196) (lf 110511187435657)) (node (lf 16174686377) (lf 7379409277394614468624) (lf 16174686377) (lf 16174686377)) (node (lf 5436465225) (lf 9371927886321861476428) (lf 5436465225) (lf 5436465225)) (node (lf 15369609389) (lf 9002893890470824935436) (lf 15369609389) (lf 15369609389))) (node (node (lf 1243039680132513813) (lf 3440993) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 9297870667660967264284) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656897046) (lf 747686058359308302) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 139104664461525) (lf 9002920913168100835342) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990879889489084556) (lf 711647910458277904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341871) (lf 9150395795362336374814) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 882803394304573490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578857179) (lf 7453367393773962166294) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 92919941079177) (lf 918828887084392492) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211803272) (lf 8043618181331607306286) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9445732885817342951584) (lf 6567671468958578475016) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 7748434242956652068902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552966797) (lf 3522881) (lf 130855977467986) (lf 112711552966797)) (node (lf 64324987412517) (lf 9371765723749927010320) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 88519813898248) (lf 14027399313) (lf 14027399313)) (node (lf 13503521126143666798638) (lf 9529622542) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118209782210711) (lf 3244399) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341787) (lf 6863008536317934354460) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 141299189956628) (lf 8120901717) (lf 8120901717)) (node (lf 1684415537855774774) (lf 909809593067159572) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 122606218076311) (lf 783709902542848024) (lf 122606218076311) (lf 122606218076311)) (node (lf 1056825) (lf 7600959365160463040542) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 945863684692525124) (lf 16980353237) (lf 16980353237)) (node (lf 14020102025499227422780) (lf 9002956946363166375958) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7181131823) (lf 963869282075697204) (lf 7181131823) (lf 7181131823)) (node (lf 119860593524939) (lf 7600896326860307644468) (lf 119860593524939) (lf 119860593524939)) (node (lf 15369543845) (lf 7231871349203642138632) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 135251071254566) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11745239183) (lf 3293515) (lf 9076743951245441122378) (lf 11745239183)) (node (lf 1499191) (lf 7895918115857467949080) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 17248092168) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 7748326143371455447054) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 3211639) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 8043708243428550230044) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9150562459341049888920) (lf 801729254693158938) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528440393833) (lf 909824986230177812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29140078370853) (lf 783712101566103580) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 9150368779262130241576) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 15570575464) (lf 14967070927) (lf 14967070927)) (node (lf 140204578824383) (lf 130852219371546) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288719375) (lf 1144016568389754938) (lf 3288719375) (lf 3288719375)) (node (lf 121509793849541) (lf 9371783759039157452854) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621449416) (lf 134149546344456) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522841) (lf 9224471006431507546150) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1122313) (lf 3326247) (lf 9002956961756329164850) (lf 1122313)) (node (lf 7583703085) (lf 1117024657037197379) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 9150666026733141884986) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161517) (lf 90169349013516) (lf 16175161517) (lf 16175161517))) (node (node (lf 97316510998665) (lf 3424597) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651925158) (lf 6346391615862070296604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109380) (lf 10805673996) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329169461) (lf 8781532962685419290638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025429) (lf 3441021) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091061) (lf 6862972508620426952734) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139035) (lf 17248337958) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243630683) (lf 1099009158747635732) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 100067236446375) (lf 1116979577060089886) (lf 100067236446375) (lf 100067236446375)) (node (lf 48933166948361) (lf 9371729710346070769708) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827025) (lf 1126015366369067090) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 115459727441956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155085) (lf 3227955) (lf 8781596042767016542276) (lf 1155085)) (node (lf 32439284441139) (lf 6420223621556246741008) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 9372026966613175435342) (lf 7583965261) (lf 7583965261)) (node (lf 1080992568731861164) (lf 130851279847436) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 47832447000599) (lf 3539297) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622761) (lf 8043537106642709839900) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 909815644944941070) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618513076) (lf 8781596013080202592270) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 819734301515366416) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8043600158137004769310) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 1157540564901183538) (lf 6241869853) (lf 6241869853)) (node (lf 138004481663163) (lf 9076680872263355498518) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128105521160359) (lf 918829986596020270) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 9371846805035894243374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990885) (lf 7453124191697502322696) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7453367402570055188518) (lf 3293449) (lf 3293449)))) (node (node (node (lf 112161730035853) (lf 3227973) (lf 130857453863016) (lf 112161730035853)) (node (lf 64324987297813) (lf 7822320286348798918672) (lf 64324987297813) (lf 64324987297813)) (node (lf 1522263958689046594) (lf 137449759055994) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 132507191861423) (lf 1098956382188765198) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13745439023113) (lf 3408241) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949019) (lf 7527109337371195686940) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 115459526115348) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672215) (lf 10334978068) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843104910) (lf 900803493190197272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 8043735266125826129950) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 1098986072023400516) (lf 16980353181) (lf 16980353181)) (node (lf 16980598973) (lf 7748380193164053757978) (lf 16980598973) (lf 16980598973))) (node (node (lf 163834346553390) (lf 1144013269854871604) (lf 163834346553390) (lf 163834346553390)) (node (lf 1679437) (lf 9150422829054728552500) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 7453286321284087955464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 8781559997477323096102) (lf 3277077) (lf 3277077)))) (node (node (node (lf 113811198713999) (lf 3440973) (lf 9076843030437243453514) (lf 113811198713999)) (node (lf 65424633258007) (lf 7822176175558769311768) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327672045589) (lf 1157555955245629448) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445818464106941382832) (lf 8781388847497343172622) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 3342711) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 9371909845535072895004) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 1071945232335880218) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445145505848) (lf 1125997771565187092) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 160532187676709) (lf 918820090991370268) (lf 160532187676709) (lf 160532187676709)) (node (lf 614467) (lf 7379517376979811090472) (lf 614467) (lf 614467)) (node (lf 17114587351) (lf 16375881844) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 8560235090792355086362) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7449600047) (lf 1080973869248479299) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 9150539923744552026166) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621220008) (lf 8781695088973470040072) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3391773) (lf 8781532982476628590642) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 40134926082057) (lf 3162411) (lf 111063828348996) (lf 40134926082057)) (node (lf 11879702701) (lf 7822104113566684741648) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065200842) (lf 9372080998813587701818) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980517093) (lf 7453232280287582666764) (lf 16980517093) (lf 16980517093))) (node (node (lf 7674638256168252850312) (lf 3473751) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653868811560468630) (lf 7379409283991684235292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 1157540562351046668) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641320629) (lf 127552879132686) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537050976269) (lf 3359103) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298010295745849426076) (lf 9371729702649489375262) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003676356811) (lf 945847192018108454) (lf 138003676356811) (lf 138003676356811)) (node (lf 13946306041455445885018) (lf 90170020102166) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 57727112241189) (lf 900812289283219496) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 8855364991469339918380) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810641) (lf 1157560359734657128) (lf 1810641) (lf 1810641)) (node (lf 3293443) (lf 135250937036836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42334217805837) (lf 3391797) (lf 9224471022924181962820) (lf 42334217805837)) (node (lf 102816619602099) (lf 9371702673355143708688) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 9372062998708729348180) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 8560199054298754662412) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033067543) (lf 3260771) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622825) (lf 9297933718055750565916) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 1157559254183215118) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 9224416950041839468558) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636696870927) (lf 927820693310562320) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 7600896314765679738910) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 1157559256599134258) (lf 8389369933) (lf 8389369933)) (node (lf 9298289549712696230074) (lf 130851950936086) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8560118009301034123428) (lf 1080959575597277230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829979623499) (lf 9150666020136072118318) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443580645) (lf 6051207670890045292552) (lf 16443580645) (lf 16443580645)) (node (lf 3211535) (lf 9002893904764476096550) (lf 3211535) (lf 3211535)))) (node (node (node (lf 43432789811215) (lf 3375433) (lf 134156391448686) (lf 43432789811215)) (node (lf 134702859460787) (lf 9372062961325334003728) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605092925651) (lf 725164211529007112) (lf 133605092925651) (lf 133605092925651)) (node (lf 1144046262788374702) (lf 82472901722126) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 84628054252200188107210772) (lf 3506545) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393243) (lf 8855274910680699322396) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 141303753916436) (lf 16711885015) (lf 16711885015)) (node (lf 135805995245751) (lf 882796790993436692) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270365) (lf 963853888912908312) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 9150566932148176764958) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 13556596769) (lf 8523604059) (lf 8523604059)) (node (lf 69827243729007) (lf 97866870046746) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11068316686594672459788) (lf 1135007169977540662) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535388872717) (lf 9371864822732938641460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551554600) (lf 107761266884616) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211543) (lf 8781596026274342125606) (lf 3211543) (lf 3211543)))) (node (node (node (lf 927837191354318991) (lf 3359055) (lf 9224471026222716846154) (lf 927837191354318991)) (node (lf 101717107957927) (lf 7600869289869380583448) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 1157560353292206088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 7453232281387094294542) (lf 16443662515) (lf 16443662515))) (node (node (lf 1270064576834289691) (lf 3449251) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074925) (lf 9371927859933582409756) (lf 4094074925) (lf 4094074925)) (node (lf 50033349713947) (lf 1125988427864424474) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360920) (lf 1107993268392067092) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1026919682631073957) (lf 1080949679992627228) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459208065542299714) (lf 7822320299542938452008) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 17114587295) (lf 17248993398) (lf 17114587295) (lf 17114587295)) (node (lf 1056895) (lf 9076897047244492931098) (lf 1056895) (lf 1056895))) (node (node (lf 131403519221927) (lf 1144026463994478659) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 9298276005921082507318) (lf 14832738501) (lf 14832738501)) (node (lf 7449960523) (lf 6567680478356856487948) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 127555295051826) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1188989886728962057) (lf 3309867) (lf 134153572876356) (lf 1188989886728962057)) (node (lf 11879686313) (lf 6862891436130552741904) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200782) (lf 9150539933640156676168) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16980517037) (lf 8560090967907697573900) (lf 16980517037) (lf 16980517037))) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 7895918118056491204636) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 1157562552583929868) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104933028053) (lf 137448483930126) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736230924) (lf 3506559) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 7600869293167915466782) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 1071947981584711718) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204713140443) (lf 91269531746326) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 89464347826477860678582280) (lf 1080956277062393896) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 7379517380278345973806) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105561) (lf 1126030759531855982) (lf 2105561) (lf 2105561)) (node (lf 3416479) (lf 9003056033251550101540) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1207006484530167821) (lf 3408193) (lf 134153975529546) (lf 1207006484530167821)) (node (lf 133053390684339) (lf 7379481334988652527632) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448465) (lf 9372026973210245202010) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574767) (lf 738668406630416398) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282175639) (lf 3211625) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487963) (lf 6862999529118679597084) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108007568621101206) (lf 141297579147284) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 66528440148023) (lf 9224470993237368012814) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550798350) (lf 1116971880478695440) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 8855274911780210950174) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 13154656324) (lf 14832853197) (lf 14832853197)) (node (lf 68727329235005) (lf 8560199059796312801302) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8560118009301034107016) (lf 900818886352986164) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410416455883) (lf 7600878312461798129716) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876165) (lf 7231862342004387381256) (lf 1876165) (lf 1876165)) (node (lf 3375377) (lf 115459861659686) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1216014782356914191) (lf 3490121) (lf 137455329034356) (lf 1216014782356914191)) (node (lf 1098981675520925874) (lf 6862891440528599253016) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119861130461395) (lf 882794046778015752) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974385) (lf 9076473702282449567758) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711134344) (lf 3277173) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001260109979) (lf 8043681221830785957916) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564368537) (lf 1157552657650221078) (lf 14564368537) (lf 14564368537)) (node (lf 1117028513516011702) (lf 1098969576328445972) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319069) (lf 1134990677303123992) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 9372062969021915398174) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 14093533217) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186097745982) (lf 9224254827052323602458) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11611185293) (lf 927843783054745658) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458444) (lf 9150548929844295155764) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803273) (lf 111059801817096) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408153) (lf 9003056034351061729318) (lf 3408153) (lf 3408153)))) (node (node (node (lf 26939175837705) (lf 3490127) (lf 9224471046013926146158) (lf 26939175837705)) (node (lf 105015642841239) (lf 9371765728147973521432) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330785989) (lf 88520081440780) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 97866064740366) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 7379454321087469649950) (lf 8389107757) (lf 8389107757)) (node (lf 104575551798932480008470554) (lf 17248321572) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854496202495295672) (lf 15972810772) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368103) (lf 810734798842003486) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 9371864816135868874792) (lf 125908377215173) (lf 125908377215173)) (node (lf 761945) (lf 1157552661139882058) (lf 761945) (lf 761945)) (node (lf 2105599) (lf 7453232293481722200100) (lf 2105599) (lf 2105599))) (node (node (lf 855780697969049742) (lf 1144027563506122819) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 8043699252721969889338) (lf 61028197556239) (lf 61028197556239)) (node (lf 876619) (lf 9224011624975863758860) (lf 876619) (lf 876619)) (node (lf 3227941) (lf 137450899849266) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p31870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a287cc58921f211e25a3cb470a45445e1be83a6a22b136c24651078876159c88691070b4e0efc889c4db0711444633c8290a21f0df42a283faa21b14f429f8388a2170efc20c483f907e0d2a849c5ab2126072a884c23f0d0619dc2465107887610625a3c45f08c219fc2934b11968e016402b8b10968f2d1c02a8ba8a20b106420f86090cad440e33e823ea2031e9c45750ff83120a3287ec7a111e943ee0c581fea1f32294446c90d111922ae3d288ab0b1143de17f90f58a6e075c1f0882710e722b443949179232245a879c3bf0a451f5e48087d68fd323ac3f450f18b720e1a877c6030c6543b63408240a1d7179437f50e98c0618ba873c21f061605c40f150e582c2038c2cf836aa1c719e42d950e182e20c2c12e50df8b6a16ca0a4c15d029143661be83ae99873304661836aa12f1d9c32b4d8b919220726a6c6810b65038e0b080e29a930cb41734d4582ba0cbc0a44d3991d61ee23b0c7770aba1d82699c7630dc534be30385b29a5b1ddc3b04d29921a1fba681c34b11a623544214c4191d6240a60bc5c50b652e8e33e85b29127246444948b38cfa1b7a43bc91910ed1f6640481828e2b22cc2d5470f90161c2e46487d88e131e043bf87090e161c4438a8c408e131e043bf870f181a1c2460b470f8e1e1c0c605445182fe1e143c0877f06ce0d54228860717461a0439982bd0caa195c0f281ff0826340c2ff8d5c9a07421484f4ced83d2073a5fbd0c3100d1e763ce8820901f1e744074ba388a2181c0bf87830f021dfc5d186790e621ccc5fb86db0dba13a415e849504ce34b486b8d648f6f24043db478d8f1a061a5d1c35508a2181c3c0877f06ba2e8c6968d030a3235946bb8ced05960dc4864879590621e5468cc7930001340e1aa84510c0e1e043bf85990b220d74291867f21b12ed63c2877f0ca92e8e170873490cb23ac43244518f021dfc1ae83550c06114439a87310d020b8245bc37b0f13212c3c488b58f0e0002347c48d17e1114630187810efe13a445a88b70d1e16bc3998ba308a12e0e1b88469182111466c583711a9a05fc3c187810b3e16641b383630b7a17042da84891b36340c0db8d9108d2065c5c18b8108a21a2c445816d100b1e744024ba382fe0af45d18d4906da34645d9c5f9213d2e8e15e85f906e2425a347c8b70d1e166445a84e90c0605fc3c1877f0b3e0d9c1b18355040216cc33986790d02122469c828f1a5e34cc69b8d2903d611a45d18bb50d7a2eca45bc68f116a13a4301817f06ce0d5486f85bf040216cc3408d330bf20dc40bf87830efe0d8c1aa86790d0234e414785ab03d622dc5d18795110e351422950df9a5e1a0486ec5bf0b65303e3c28781181d436e1f58388a14b078c3164da186e211426cec5f9212d33d6859888299af0004852816e8f9723fc3e54c15821a03d2444c8a11111214642885aa982316ac2288851916e1e6646488868d1f22d430190db0ce619e43968d651ae216642c885230f320dc40bf822d06aa0d8c1478c1109d21a3c3ca88510b5e30541b887850f0218ac1e783e91a9a11a41bd4c1589d205fc1b3835504022e8a347c3710f061e04418888704621a3c2284ba386e21e0c3bf85f903d616ac5d28ba3116e1aec3ca888708a530466ce8cf50bf20b2c85e48098b56202448088b28f3309b467a82cb0f31303e1f4862a8f3309b46d08d9d06e213a43c287830efe335c228888711121e543cc88b7106608cc6088c15181e18e42d54c118f0a1e043bf868b0b56305c31c8c1099af11b466b50db845a180c3c0877f06ba0d5486cc2e10e65435e1b88453046a435644488a11065434e0f98186916b180c3c0877f0cfe146445a8732a1a3065c0c250cf84da42f62d590bd04692fde3c1877f06c60d5436d86dd096e0a32347c68d0d1e2fda3c6c8090f1a20b411a50cd821a029a865c78d10120612864c26d0469431e45b85aaa18b20ac861c8ff0ff5430685f90bd0b5542fe12382328f6323fc3d850bd916e423e4648830a10f23ac3c74d8383a2354e84a81cc9a8b1afc3608bba87770dbc1dd4d098f061e0412c86ae970b42dc1de48b5857a16cc45a8d8290cf228443348b582fe0d541b382010f061dfc2de85bf0b8216d445a86dd04ce07ac5b4d08f211122d65b485f903d6422440d8791116a35145c28d09032e365a5c2c783170a26e42d54d459a0e065c6ca4b858dce42f41b78d7e96d30d8c1b3817f036e2e145b48d451aa635441b790bc96d30d8c1b3817f036e2e143c2878106da42fc6d08d970bf207ac8438b6516d2205c2e586890f12212c1bc50bf970a1dfc2fc81eb210e2dac40c86bd0f1a20240c050bd8dce35fc2fb9096970b1e143c1877f17122e1431f8b669b0716cc27487850f02360c1b785ff0b8216d46818d91032e16ac45888b50f121e443fd886502d60eec0e883cf0c6142ee1dd88650f2242e63c78000a16f426c43250b584ce061a859c8ff109542c60c390a1a1422022857c5f3215b16ac45c90ab8f321e5c00050a982da429e00090a58ff623fc3c350a3821a00fa850c78d0f171e2c000509f8b56424c0e7509d91d6206a84dc791213322d42d55097a10e42562d590939036424647588b4a11f061c846c819211724044044ce183d63382844c1eb0bf2073a843c1eb039d42161b78d5c9a33362c0f58d18a1070d9c1b18189036d) (ReplayFast.packedGroup 6 0x2c565c36706c6000c0de481580a60a6c0ac87850efe1dd43e1884101120d2c52a831f00d62ee23c8c39906e6124a3c7c7a7102909761be8492808f1dfc3c18bf90f022fec2cf859904ba011c2df85b50b7a3654344849317e1011e3c8877f0f062fe43c287810b3e1664315878f008e131c2658bf117d20df42454a7f842a10dc332468f85f61d22023c78f0f0a1e043c8862b0c5a1dfc2cc836906ba1a3c53f8acb008e04b253fc25d0efe1e0c5fc878517ea1e045fd87750b3e0da41b1853b06021d245f3890b068a0a8c152879f16e229fc46780e50cca00ac2198be88d1f1dfc3c18bf90f022fec2cf85990d0e1a243474be7860214ec3788749178723cc523c90d12151e3e3c287810f2218ac316825d0efe1e0c5fc8bf517f61dd42cc836906ba1e3c5b882a304262f0c5f386f111e623d43cf87a1121623443328581086e1d245238301008a44ca5f3c77f0f062fe4267913514fd2f0e3c787910f0a1e0431681d10c5609743bf878317f22fec4ec859f0b320d8c1ae86870d121a2c5f88bc30926097c1f4837d0d0609042f882bd1afe17fc6a94b3190aa20140b748539006206e45088528f1f1e143c087910c5a1dfc3c18bf917f60d8c1ae8355103616cc341867f21c22f0c3458da3227109763c8878f04ba208e2de881b8cea16ca12ec78f0efe1e145fa878317f217345b887910f022fec1b1881b04ba18b48708bc30d1616cc896867f1b462f9a12ec81b0efe1e0c5fc878117f60d8c1ae85c104ba2f0c3458d37225e341a40dc78f0efe1e145fa878317f2172c5f485cd16e217243c8836306ba1a0c11e881b0b82099240dc7850f020d9c1b1862d02e2206a3c7c77f0f0a2fd43c18bf90b962fa43c8878110462cc4316862b17d60fe41be87810efe2fec3c18bf917e21a243c74beb8efe1e145fa878317f217345b8836306ba2fac5f9c17104c92cc6411877f0f062fe43c08bfb0b3e16642df848917e21a246c68b311aa11f9e3d387e697d71dfc3c18bf90f022fec5e1868b1b1a167c2cc84891aa22fc4598c46b19a9208e3c287910f0216f43168b310b6619dc2cf859909161dfc3c18bf90f0a2fd42e68b710f020d8c1ae88230d6d2cc63c287810f2216f4315862d0efe2fd43c18bf90b962fa42e68b7106c60d741be86ad0d6e19dc411c17104b51e463bf878317f21e145fa836706c6208c3c885c90b9a172c5b88be9103700940df47919036208c2d687830b621e043018cf30d5a1a1c3bf86050c021e142cf85990f2217a42f38bf309160fe431a8b3117d52fce24180251723168c2cf83a68f230d8c2d687830b621e0467986ad0efe168c2cf836906ce36443c88b910906000c07281bf075e31ac89b8a7e972335fc6cc877f0b3216442908d8709ea2fca40dc5ad0f0616c43c08603104633cc35686050efe2fe43c28bf50b4616642c8836706ba078c40d863507f6443c2418be90a42172c5f98d991afe13d46c348238efe1e0c5fc878117f644fc41186870d1244c45f8913d1ad21dfc3c08bfb0f062fe4411868917e21a1c898913f0c0a16b43c28bf50b4617342e58b7117222fa289ec6050b5a1e143c187810b4617a42f38b9182e2443c31a4823a282059430186050b5a1dfc3c28bf50f022fec3ba85a30b3e00bc89881df1a122e4431a913d041e0bfc0eb83f9104620943cf87a3119e24443a485810cc219943c885c900060eba8a0d13f0c0618142d885ad0efe1e0c5fc878517ea1e045fd87750b4616641b4835d025a2b2c29d83010e92242c3cf88cf0f1e3424356913d221e18d45f58171085e2dc410985cd0cc944fe2d885ad0efe1e0c5fc878117f62f0c357868b22621e3a89ec77f06aa0d741718be70f062fe43c28bf517d2179c2e5913b9a620b346cc513985c62f9a89bcbe9002e2dc26d1cda3059a34da898c5b10b5a00bc3bf878317f21e145fa878117f61dd42cf859919e605940ef8b910c6a083c17f81d707f2209424987a317e2244434485330e9133ce3bf878317f21e045fd836306ba09945e1868b1a0e3354122823d1a6d2cc63bf878517ea10bc3c08bfb0a6e00bc3c18bf90eea16641b4836306ba1abc12d8cf3159601040948a4702b6085412080fd01f244d45f98b3114fe1564267858911521e8c3e288d3010e1984029879099e714dc3ba835d06aa055c180874912261e943fa811d01ce2fb61738240909716ac4258ba591fe22c240dc77f0f062fe43c08bfb0f0a168c2cc836706ba078c31686350b6218142f383fb06fa1ab45f8868922611e463bf878517ea168c2c8836706aa18dc101841d174a19045f6478f99aa1dfc1ae859906d204b456591311936043467989d90b46167c1b38363226a29fc04d809d17862fc4000825f091a124c3c7912b0d06171c3c88da30482206c2fe82bd039a07440188179148e008404c51358b3e0da41b180e1000a0392899c12d159544c664d877f06ce0d7468381e303aa2e42897c24519a944b61ae83550cfe0b8a895c68105be09021dcc36f077134262e286771a1144a63c287810c0218aa443c4530f27000444388c90f25449e16f81008f0f000400f87870f5723fc3d551259012061a891c00903fd4486127816ea23f1dfc2b985a6a23b178437f511b843e05c40da4ab7a2360bd41788ab6a2372ac417f8adaa22f110488b51058b221dfc882511982be)) (q (ReplayFast.packedGroup 6 0x30bc610804108320fac1d34839923220e25a8c36906c6167c0704b29915a1f9258bcd0f03d635b2060c0c101c5295e180811e885f1e143bf842f084a30ba347c68b0d1d28ee52b8d42945b1e143bf8a2d0b9628ea516c7850efe28b46104b0b8b122c0e3f088f7114d2bbe3d187c48177167c2c8836906c60d5405d80e300060542572c7f7027d2a1e06d885d023d296641688e79202239a52bcc67072235a2529c5b10d59290e04c8a54947717445c34a378b8a05ea516c5cd16f923e63c287830bde1dfc6218a8b170e30842e8801718d520de3788837121a23ca429c36306ba096a425c3a307091f261bd87a790a605b239ec7a70f911ade13382308be3168c2cf80250759160e2d1836906ce00a404c44298b761e143c181a90bd1084e425837a83df22c42d540418f061dfc615878518521e041b3835d06aa18c402085f103de16f4315860303c6439c2f48d0916fe0b8c2e6913b180107be02087810f0a18c41b3835d0b06078c3bf878318561e046168689184a17c402087850c6230a43ba836706aa05940b8817516fe18ac89482a304261734301913d189636446cc873d0d6e003c0d088110f422104468834b0cca07bc21484371762308c529806f04051ade02085f10f0a1e0431881750c5644f43c1877f185630a40b88b7f0b9a168c2cf836906ce0d8c04c8c6b14a6004447c45838be201043c087850c621dfc3c18c2b1852160c0b8817516fe17342f48d948be301043c0877f0f0630ac61685a306d20d9c5eb85f10d16326c2c185c1225205ec35b81a7013231cc529807b001632da35bcd9b0efe0d9c1aa82011a4607ac5d845838f021e1435b863080831e043c286310efe1e0c6158c2903be160c51d8a37008217c46ca85cb0b9a30640128b7e8be31e143c187810b7a1abc2d8862a808300bc3c087850c62077c2c1800f14761dfc61487750b4616441b383550be216f431591290c0618145168ae50082294c0ad8215086e022c00187c7040610743d28bb11846235c32086608be31e043c2863103be17c251dc7830efe30ac3c08c2d06c60d74343868b04ca2f5a42ec7ef121a1f7a2c1c7830efe30ac3c08c2d0b061a2c42e8bd68b071e043c2863103be1dfc1b38363146e06fc2c18b7e946f1e043c28631005e1dfc61487750b4616441b383550b9216d431591290c0618145168ae50082294c0ad8215086e199446b87a50f8e021c0298203083a2ec402c8c22945b1dfc3c08c2d0eea16642c8835d06aa055c29d83010e92244c3d287f5023a039c1738527180203b461345838f021e1431887830efe30ac6168c290eea0a8c10985cd145a0104572853b06022f9c3a4858312221994469c7a311a528b63c1877f18561e1461485cd04260a8c3ba859f06d20d8c52984370cca23443d088f50de2133c47cc0e5150d21763c083630f0a18c40ef835d0c6b1a1c13246318c6a16b431846b786ce0d740f145f186c60d74132406b8152011c055850105361e143c187810efe1dd42cc836906ba01ac34385f116c22d745af85cb17ce1bc455488f5025a1e844688665041e08545858041145917c603586870152011c0558501015e0a6c2cf859106d20d540a8814d0be21adc34e88f9048203fc51b885d097e119251bc7830efe1b7247cc0470f061dfc36e80030016317462d826d18ed21763c287830efe1dd42cf85990b22122c25e8373187630f42e586f1073223e439fc8d510b91ade1c580a9008e1e143c187810efe167c2c885bd0d5e19c433a86770bce12f461d8c3d0b9634c41378d968be31a1c02380af01520a6c3c187810e7e17c4358c6b70b5e1ac239fc7850f061e043bf8775013a30d461c8c370b962f9a2f8c7830f020d8c1ae85f104b619dc2de86ac8be31e143c187810efe167c2cc859106d20d742e286ad0b6219c433a84bd15de04b40ef862c80d702a402380ab0a0202bc2c8836906aa01ac2f8873f02a117c61c587850f061e043bf836306ba2d845ae8b5f16a2172c344809f18e6365459485b50be206cc132473f808e1e0c3bf836306ba1cfc12f80030016316c1388c77102b19f436e473f808e02a405580af0a0201ac40a87830efe1cfc61b809f17c51cfe1c587750b9628dc39f866511a21e8442d8396946f1e143c18d950b6a179a40ac7850f061e043bf8c45188630d4344800318e514063c2877f0b220da41aa8433086a109c5ae8a55185e01b40a8406b8b3e1664249848d05361e143bf85a30b220da41b383550a0201ac0a88b5d042608545818a2d0042025a035c7850efe01ac5ae820b042a2c5c0338a2c80d7167c2cc849306e61e143c1877f17120e6442e87a311f22054621820b042a2eec0358a56902b167c2c887850efe1dd437886ef0d721cfc25f8c3a8e7f1e043bf820b041e084c10a873f0d1629640358bbc8e7f1dfc1b1835d0e7e01ac5218a3b17e628da39fc77f06c60d745ce8b8f17e62daa280c3730b220da41aa873f0a02054239fc7850f061dfc3ba8b5d16be172c1cc866510b623dc468450180a6112c1b9829b02b21e143c187810efe1dd42c8836906aa05340738b890732215c42d885d0f521e843d1889d0f86234447c80890cca29546228c431876205403686f108aa1cf439f8c2f187e15542804b898f0a1dfc2e48b890b9617445b88b86971317243c287830efe310c2e78b8916e3) (ReplayFast.packedGroup 6 0x44d401643dd8f521e7c3bf87850fee1a1c21487e100ce1dfc3c285a306ce0da404c8a550f02311429d81570f521e7c3f787f70d0e10a452b80330082114461a859f07ba4362214c7850efe114461a85a306ce0da4033809914aa21b43c08c450a76167c2cc842909260dcc1be8041006610c41f047f78f0a1dfc3d4879f12161f963c08c45060214ec3ba874888531dfc3c2836906c6167c0728a8b01362f842d1836700ce026452a8c2111f210a40b8803117351f86610877f0f0a168c1b3836900ce026452a859f06c6039462a8013151511463bf878512161e0462283010a761e0c62187750d121d22214c77f0f0a168c1b3836900ce026452a859f06c6314c00980e515150f76214877f0f0a168c1b3836900ce026452a87a90f3e21b43f78781188a0c0429d81570b3216445c8837306fa01040198431023a321c1ee80e708a20ec464f852716c11f163478be08f531e043bf8785188a0c040ab80670f06310c3ba85a30b3e16641b483670fbe23cc3d48be1226a2a2c26782a501b2035c007809d013230d452a801100262e1c61087e102ca05c45cd80310fca0ebc3e284928fcb08341b9837d008210c487a47e18eea0d9c1b1835d04ca06fc3e2c6870b921bc23d4c77f0f0a1e0c62187df0f5244d454547a9853e055c267809b01ad196e0ac853b0136295a18fc7830efe0a1440a42c582b22a1a146c7830f02120c33a86ac84a30d2c06c8841031723dc3f0413f89161ac209ec841069504a663980cf19a902163c2877f06ce0d54029808481f3180432a40718c02195a033c77f0f0a01c407c80090016019c0348bb90cb604a46708cda82531dfc3c28071226a2a2c07c806516ba01a4617856100ce2ee4192800300162e742e4800900a61e0c62182a5099e05640178781188a1dd42cc836906c60d741aa8b7f01561ae402386ef051a23c447987a90f3e1fdc3f7813f01ce04a457c853b01d2295c609809b046e2f8207cc77f0f061e1462185a306d20d9c1aa8097000e008c0108a2d0bde32cc68e808583fe07a45dc40718f0a1dfc038800706ce0d5400181ff17722c5c3c2877f0b46441432d40718efe1e1452a9135151601c403acc210026319a038c13d01f21dfc3c28a550f06310c89a8a8b054a133c0ac8781188a1dd42cc836906c60d742f885c90316014c004800b00ea30bc21582c5177201c45ae8561010a0cfc1068b9b22362f84345809b0de22be447881290f52039c57240858efe1e0c3c28c43226a2a2c15284cf02b200bc3ba836306aa021c3e182510f420c8404242c58efe1e0c3c28c43226a2a2c15284cf02b200bc3ba836306aa082404387c304a21e8418f808591ea011c37786b9052901d60c5800b00a604f42f885c90efe1e1489a8a8b14aa03e43c18c43054a133c0ac802f0f0231143ba859f00e601d45ae8bb9064a08241288087010a15f421880cf0082050488b87f7186a1ea434488f10de109463bf87830f0a310c15284cf02b21e04622877506c61f0c3e287a10f4623d442186f106961a2c17f8be122362e6a0c5c785027a168c1b38355031643ec882418b827a1dfc3c28a55185e062c5dc80591959062e1b3835521f504f63bf878514aa44d45458159005e2e1c0088211027a23e40c587a10f86022c042805316bd062e10880110efe1e0c3c28c43054a133c0ac87750b46167c3f0881111ea036405483ad0b92067c377817f0d722dfa09ec77f0f0a29545c38211226a2a2c00880f90f06310c15284cf02b200bc3c08c450eea168c2cf85990b220da41b1835d06aa000c0028007005a05445ae813d01161f0c3d087e111ea03645bf80ad01561ae461d80470dde1bb425d828d0b921a2434583a5186a2f841be8455046e012c0848128827b1dfc3c2913515161e0c2d1859f0b3216441b1835d086210ac0208c2f08320fac1d285e90b6e16ec132849317c2027c61a40f98efe1e1452a8783188644d454582a5099e05643ba85a30b3e16440c580f9086210ac21a8041185e30841288b870022036c62a87e50006001400387a5083232ec47d83eb16fe04f41d242518f0a1dfc3c08c450f06310c2d1859f0b2200942f88b5f074e445c2ee807507d630d420b86890cae294c66a418b8efe1e1489a8a8b06ce0d541048211041a2ee45c38b9b0316094462a800303fd04f635c85c90ddd03e63bf878514aa1e0c621913515160a94267802f0f0231142cf859906ce0d8c5dd800f002600446108b870be217245eb81b504a22e6c026804901f21a1c344825d186903e61ae859906d204a43c0877f0f0a311417f8783188644d454582a5099e0564017877519aa1bc468488f5027a331c3d08b5d108203e41a582c518250946007836306ce1dfc3c28011170e2f5c0da8165002630842f885c90f06310c15284cf0f0231143ba8bbd22362f84345883704a12f5e3c2877f0b220da41aa800b001a062c6518151177201545ae4bbd8f021dfc3c28c450b320da41b1835d06020bec17a8af917c2304c094911b01f2002c0c58b5d194601545dc4bbb82b2036c0458bb18fc223dc3e1413d82b223d447d87a10f4a1f0c42087e5010e0d2c09e80d6973b168c2cf836706c606f41d688f896ff1e143bf859f0b220d8c1aa84bf052a2dae61d80af008d2d8627d8c3e96bf1dfc3c285a306ce0da404b8a550b3e164421584350862))) (q (q (ReplayFast.packedGroup 6 0x325c63480810b11008e013808501521e043bf8785188a0c0429d80670f06310c3ba85a306c60d540078075186a046c3f08a8b099e0a9402380230d0e08dc020910f184201ac3a4890b0f3e23cc37686b9000e0a5211bc5a306ce0da4033877f0f0a055c3c08c450a760c040078075186a046c11b811d00660a8a011c1570f021dfc3c28c450a760c040078075186a046c11b811d0fc22a2c3c18c43099e0a94023809b17c2167c2cc836306ba124c13285c707ba0104011838487bb1e043bf8785188a14ec180800f00ea30d408d87e115161e0c62184cf054a011c2cf859901362f841b1835d092609940ab8237023a019c2d1836906ce0df421482a394aa000c04a42378efe1e140078075186a1f845458781188a14ec180811b0f06310c26782a5008e026c5f0808501521dd42cf85990b220da41b1835d06aa1fbc3fa879f0f4a216448982a30d0e1234249825f06e60f74020837d184201ac3a3823718261c3461f8455187602b45ae850102a22e241cc43dd8f021dfc3c28c450a760c040078075186a046c3f08a8b0f06310c26782a5008e167c2cc82a30d0e026c5f0836306ba099424985c706e61fcc3d18871004e0f3c1c28023079e168c2c883e1085e44a420b42a38fea1e94489877f0f0a1f92023c157008d046e013808501521e143bf859f0b3216441b4836306aa039c0a68b5d01d203ac6098c3f0a4e1cbc31a4075804e021405487810efe1e1462283010a761e0c62187750b3e16642c8836906c60d5434484c700ea039c0a68b5d01d630fc29385230e02112c3a2890f0f42223c23b809d0b0501d63bf87830f0a310c3c08c45010a02a4180853b0b3e0da41b18583098e055c152809d008f036c42e811a804f01d401387850efe011c61f851b010a02a43c2877f0b3e16441b4836306aa000c0a884bb16ba30ec0568582817718142d94075810a01d43c2877f004e039c1ee8c3505461e143bf802701ce02ec3c18c4306ce0d541ae8363010a02a48728a8b054a133c2d1836900ce026452a8047187e146c28f8781188a0c0429d81570eea167c2c880cf0022046c5c387ef0f3e23cc2f885c90de21bbc343868b0d722f8434284bd04722daa1eec77f0f061e14621836706aa0d741b180850152439454582a5099e168c1b48067013229543c08c45060214ec0ab87750b3e1a2404e845102361e7c3f887df11e61e8406d86f1111e004c2e4847918420dcc1d740bb8efe1e141b3835506ba0d8c04280a921ca2a2c0138047187e146c2cf8591097602ec61d80ad16b90a8e3bf87850b460d9c1b48067013229542cf8c530066445c02040758efe1e141b3835506ba0d8c05490e51516168c1b48067013201d452a4047810a02a43bf87850b220da41aa80470aaa15646178b5d00e60542023c4e9004e042c08384e9004e039c04280a900ce1e143bf87810b3e16641b4836706c60d7402383dd01c20a8c545809b013a2f8461a860507960fa424986ab1a12429205dc59101520d541b481510f0a1e0c3bf859f0176002c54584bb0db62dfa1eec35d06aa0b8a151c0850152019c3c2877f0b3e0da41b180e119020a8c545404789d2009c04280a90f021dfc3c2859f0b220da41b1835505be182c39886790cfe0a4425e8047187602bc2c14027810a02a403387850f021dfc2c8836906c60d540a68b5d004e30fc075855919061f8454580ab008e0a8c04d8be107ba33e430587350e6208dc88843dd8f021dfc3c28c4506ba0d54380870d182608dc17242a38efe1e0c3c28c43054a133c3c08c45060214ec0ab80670eea168c1b4836702361fbc3cf87df114a036c2c4800f0102290a013c08501521dfc3c2859f06d20d8c2c180270efe1e141aa8591010a02a41b4814d16ba1e042cf8599015a02ac61d804705461ea461a84550a4a12f430586d70e650a8e3bf8785004e0f741518c350f53027465f40278efe1e141aa8591010a02a41b4814d16ba0d7409a80e918261ea461a87e115160274013870105cd1f8604280a916a11ea63bf878506aa164404280a906d205345ae80e918260f742cf83630c6b0a8c2c1c0e115150a8e3bf878506aa164404280a906d205345ae8781188a1e0c62187750b3e166426782a5015a02ac61d804708aa12f429286b90dae1c042d982a30d0e1a2c2448be10b8e08dc42942a3860214ec3a28bc30dd9009e3c0877f0f0a3114180853b02ae019c3c18c430eea168c1b483670d12131c3a2890b121e244c3cf87a10f4a1f7c452888f0fea162423c8a5707ae01041df8c2f0856109c52a8c210132160c013800f170e2a2c15180da87bb0d741aa860b05cd02163c0877f0f0a3114180853b0f06310c3ba836306ba1ea43cf890b010a1a3c3a4863517c102163d4879f121621b43c0877f0f0a3114180853b0f06310c3ba85a30b3e16642c883dd010a17043a486870d1230d43f080410c5644a4302849306e6105c21783e1004700cc0118a548fc31e143bf8781188a1e0c62183010f521e7c485853b0eea1d243448c350d0e02142cf859904b91f162e38386810b1ea43cf890b0f021dfc3c28c450a761e0c62187750fc202143e247e187ba1e143bf8783188628b42f7800519bd02161ee877f0f0a05c40d381b317362b2c3bf878500ce168c1b48367012a29540188c87010a31f2214c7850efe01e40188b9b02e2) (ReplayFast.packedGroup 6 0x1a045f54bf983d2061a5fac5eb0bce0adc5f8c4d70df52fae2dc85b297d3091c1184be7832a1f625f1c2bd04ce09025f0c1e903952f5e0c88178978713dc6d0846d1de12ef63738692977324042d54bb7819e02dc3858d1885bb42ac419823085af0b5c16e4bad849208c25d4c5c702f92e96221809685bb0b741b54b9d8e3a16ca18ac54f062a04b25cdc2bd03992e463498b8d914e20aa5c5c83504612e261998150970f033c0504b7f89423c5a5b5c19d02d5237e85c88b5213a430c0e6816f057a237a5b3c88910052d9603d90b90f6600f25b0c24716bf08c45aed0c502dd2d46141912a810b19cc0424b0388d2113a57cc5c7071124661b88000921b1a0416f823e9203222422748ff889e23de67a837a91d719cc60b48df848608fa46dc4f708a523561b890ac9193198445fc8d3114522f636384530eaa13a439c47a186161e823f7c4350fdd14060ac8500851b055c14648b98ef22f9a1eec4c907b91fd626487f484171df410547758ef21dd2347c77b0d1d22b63c1911c91430aa487f487f8f0643aa1bdc36d06f51bc63bd86f08ddf1dec377411d82ae047208fc157023d1d763bb875c8ebf1ddc3af437986da0de21bbc36d06ed1d0e3bc87428117056c045408782b6021a332c77d0cc9036e0ac80da81af056406b40d582b2035206cc15901b11d163bc87448e931de43a447418ef21d023a3c7790e8d0ef61b783bc8cc31df4330485f915a21fa41dc8ad10bd1fe645687f8800320ec0004835907620d23edc83b0fb51f4e41d87d28fdb22843f647d191421f423dac8a10f691ebe45087ae90fb235443e487191aa21c2414c8d51051209646a8824912b23dc44a488f91ee223a42dc8f710b5227e486889e90db2434436489d92322272457c8c911bd1fae46487ea8f9f23243e747b391d61eca268c90109a122a648088be8f5b24043d648a791fe236a452c8ff117916ae45c85aa8b1322bc2c448a39152162244dc8a70b11211645285889087228c2c444d1913613421a5c84506951e6e421834a80031e6c000444f86e2113a229c37108a502260ad8088828305540a04a538c16294a3e3c5670f8d1f863bf87e08f4b1e043d247e582c61f92263c161098d0d8e0ad836294ff1df453f4af789b6445a572c441221d2b7615790e08133058c04c409382c6024a048c1630121025e0b18096812b058c04a412782be049a095c15f025505460ae8150829b05740a6466f8f0a19ba565c5ff077503960b080e481bf058406f40e182c20382554c605181d1bfe3c186fe8ee71dfc3b946fd8f061bf237dc7830df51be63c186f88def1e0c37b414b82ba052a0a7c15d029d1dc63bf87708edf1dfc3b7476d8efe1db23a9c7810ea50eae0b183aa91f308d441881cc908f0d2c2c49101108d22c62d588f9116120f641e834a90930d2c4248846951708d40e788319b1620c2543c08d0099295e0a1810894ab16ac45c879791421e5c1b78000918f0dbc85644218b564244463441b8842163c20d46498bea1922228c7810efe1142529c7810efe147c33c87308f7b20ec3de47bb91421eea526c5bb04c9290e37386c4945b146c1e6490b8f021dfc28c8730920b2324482485d8f06217245dd09519d9217642e88bb16ce172c5b1490386da350a3fdc5ab174a1fea408c7850efe204247cc8ff0ff605aa47ac71b2136240a478c4f910a121763c2878310b92316167878c917717342e78bac90bb2edc5b285d117552086410871b1076241a428c85108a5202640481848c931d5c324485992022312429c8bb0b55212e5c6863d171521061b690948047190c3208022906f0dbc85b481580ae016458a48119752307431f8c1a8fef2c4452647b98262018c00090870f711fd60ab809d0542036a3f7c013041a00c45dd46a78d321a9c2d947e5844202523f0c5690ee50eae2248229012d0ea61d4859d07551f1e21c910a8f53110429f85a68cc71df4331420b841619823d2c6a90a8e1d4a3d1c78105661a8437d412d82be04b23d0c36b04a6078a3cfc67d08c91dd618087468e6b16e442546ed8b7e0e1236bc5bf07111aae26a856d0876169a342c6010cb918d60ad80330a72047a2f8c15705fa00c408f4583848e093c7724501854a133c2c48b0301ad131e26c80e088a319e4399442f8b7e0e1a214c3eb00950f7604e853505890e5e456885f072d0da645687c686c7085421b8086854719c414ac5b70b650a3629d8a570e92244c11bc8ad0fe904a633885b2823716f42d940858b8616ca023c04715ee2b740778aa8808f011c5a280eb181901d63c2878100d716f431640679a061992023c0ed01d22d6a020c2d10399008e3c2877f0b320da41ae8067004604b457c40278c061cd2011c0670efe1e142d1836906ce0d8c1ae8355010a02a4011809921ca29545458027008200cc62980cf1901009e3bf87830f0a310c1b3835506ba0d8c04280a90046439454585a306d2019c04c8a55004e1e04622804700d61a243458c3517c2443c61088f90026314c0188bf3173501ae023877f0f0a0d9c1aa835d06c60214054802321ca04a454540478b46019c013859907f616fc3bf87830f0a310c1b3835506ba0d8c04280a90046439454582a5099e0da404c8a550f023114180853b02ae1dd42cf85910d0e0a343a4890b0f3e229447986ed0d7212f461d84a10946)) (q (ReplayFast.packedGroup 6 0x542872c5750aee1972870c21f060a0ba2865c1a90bd93306672810d198133d667a837aa18b222c22750bb879e0dea67accf51b412a261c5802c94cf0b8c0804a1982c605740b08a891432015c53350b78d061182852c30f0c3a1e9457c421d887a193c10e866ea13716a43c550978ae2052a84ac4d3212315b417545a38bfa168a843c7630db542163958240a1071a0411f4da38d0208f26cdc26b123936660468a870096365e18891189b2b182c1e54d91855a0a5c37f86cd024536363038c249b1712dc33d846090ff0adc43f411d8a76291c694874705a20472107c20f0cc1361e2b783350db21dba6bfc3e919c135ee27282b901c935de114809886ab06642ec8355030935c627280e08bbb17742d94d6d8c36183c2d94d6989ca1bfa6b2c519079535761fc83849aa7199c6a883390ca9354633386589a8714fc2a284629a6f013c0258221012d1ea6333862e8247180c86f40238046048a289c0230a250b5e01182d68f43008c3d446ab80461aaa2d3c0230f410dae011910685d7008c2d342e980460daa131c2e9069a0baa130c26306ae0982698c6c108a52fbe5f78b5895b703ac56d4d2390362382690c6951b42347644488e09a0f2d9c6d04cff8f4e0de2649c36d215930de194875e91ff11a447f4b0995c62d2c0748bfe960b2a3c58480ed160930ce0cc818298630b440e748c78bfe231a611c26b0461307e3ce81cc97ef429c60c4bef981603a457a4b8f8f6e01823fdc7fb02d910862108648970311a41bc4b71a18e2d16847823095530f3c0284a53879e13a41e248518942214251dc7bb1005242e28d83ca9207308c031485d96762cac0578a648f0b42cc1bd47838e0a2d123c0c3eb07911dfe2e385c304c9168e16690bc85ff1ae43ae407585fe211a011c075004635722cfc19703051666127816c8b2319c408d4451971e08ca1b3c19702d62fdc0c14355901e230a011c36f004607943c287810bfe426484e81cb03a218c41e783b907fa341c3c2877f01f10c7e13382430479069e30085b280eb01d42fe890280eb1814554807516e2347418f81a706a90d7642e866086ab167c2d183a50d0e1e0c2cc8d7b1ad235dc48586e7091211446b241a7863e008c30283551a3a2dc403a868715521e143c1877f0b3e16642c88a3b1af6242c24484b91ad235946bb84690dce30cc61b8c310b9e1b045c08bef034e420a18fc9030bfa008c3028355063e0d746bd43558f0a1dfc1b38355040207fc209865488a311a460f435d86ba0d542288a5305c1240e5548605004607943c287811926170431681d11205324e554802303ca1e143c08d210c620fc46498cff03aa240a68ecaa91a85242e33f890a9a1f0fc40f14d038262018a5dac49308c120862fc81ca8e1320840e740759a1e35c4302802306ce0d5403a8bb51a0501d630287810f0a16f431583bf0e020d741aa8d1d0cee0b8c38480751a430744554802303ca240a687c6050f0a1e046b885bd00ea18ac1f88d0f1af5347630287810f0a16f431583f100ea0d9c1ae8bb703c5343e1b3835d11d6078a684c3cf06ed341e1b383551a07080c67cc00b040133ce0f9818298df07ac0c14bb78b8216ca5d7ca4710892eae27a845297330dc45db4b978c7216aa47cc2cd11f12e3e86a8da096fb05ac5bdd0cb0ff924768508184909742840c1407183d6424a011c0231aba01c44258d6c90bb234c48e484b804617dc8428a549023180c475402380e22dc442e88110b822c5c6b6835d06ce078c3c2877f192633fc0ea802310962e3a011c0230f0a1dfc5cb863f17312c5e30283f1079120465b8885d0b3e168c55483a50c0a01c43c287810c5a07446b68811147617e40038b17120520463c2877f1022008c5d5863d175d240e481909296e32aa430287850f061e042d1859f06ce0d742da85e70c5a18ac2f483a707e206cc0f148b183aa22c242ec5910b4601c420f8aa916e22172554c5bf155121762cf85a3074a1644038841f0016000c51d8b7b1a1e2df442e8d6896fb31bc6c881991a412dee2cf85a3074a1e143bf8b6316fa2dec31f8d6c90bb07ac42e40718f0a1dfc03841b7837e001c0db4ce18c0a0f2266fc6530ee5336e15686fc99ab14f42934cc7866e053a015c02b056a039265fc67f0a3a118a2eac6e70ba92da611f823d057a099c5b44c0d8596303265dc573082d2ede2508bb6996f07ac3ec4cb3948e20fa656c4a1089d328e1368184993f09c40c24c9b8a3a30aa5ebc1d117ad325e1ac835f04bd32561378234990f34643f580f29907325c64a836a9903181c0fd909698fb19cc3548736987b074461e817898ef09b40c04c7384da08c2635c1cb03a205e40c8818298d311a476f4c67848605ea432c8650775317615781bc98b712846134c5589d236823f2c4430fc9314e1d190f098970dbc27490ba988b429c0b54c438a520dea14bc2ad0df50a4e14b834f052530fe16590c8987b06443ec4c3b8332061261cc467116d30d62e18483071130be39f88a28a27141c28985a6985b120c2304c2b8cfe119241bc78906ed0ee641b83b89853181c04241238206057c09185a6984f11b42274c258ce60a52611c7bb103d2fa61378be89843119c6d04c1d854a211a60cc19502d5305e0f881ca982707c48494c0f83d209c40c34c0d84da2a2a600c7f90695240648088ec97f7) (ReplayFast.packedGroup 6 0xbd43a189091222245c469875d0ebe1ae431b86fd0b9229fc55185e10bbe47dc5464c7582ba05840af8a5b0d3e1a8454e8a9316ab027c66c4af182ba057c57880e916a929460ae815f23b6164c1a9876f008e16841b086fd238e058c0b086670bc2177c01691fd18ea004400b8a50a3fb05740af8aaf01d22c028fcd1f523f147ee00882a10116044c42451f98b420d8437e81631496058454086670bc2177c5ba91f7805a004463acc7918ea1d5c63651f58b4a0d9433886f3034e19ba8f9c59306a61dc43b78c098c021642595d1db165630225f7d1db02ba057c5f74be5863a1d725abc5a106c20d6c2cd809d0136097c2468bc8965705740af8b56958f476c0ae815f17ca2cac0758ac6a3e316842c984b8a3df180c39b873923db180c3118b9ca3d717e40384be1a13242745f051e58b6a180c8f251e98c0646ba8f3c62b0e3a19528f2c66721be479438e862aa3cb18043338656a3c719f486f51e18c02437a8efc4132321477620983cca3b705740af810519d5476610a86609193085421b88c8983b133c60e46c78eae1b1a5adc6050f070fc41e5470d8f061c343838b5a8f071e0c59e51d782be05740b08a5b098a133c54f875b154947563f3873d23ad30de2b18c36827704ec21b8215108e0d2c088811506d22ca41b1813101ad04ee10a813a8593085426782a50602475409dc13b027204d41a5836916520b228eac3010a7610dc10a84cf054a211c2c4813702661cf41b1810d0a0146de0ae8b3d02be0ca419080470da22f928bdcb2906d213348ec4da58b420574150829d16022c94352887e924316841b0815d124224543ae86b90df61a1c34f91da8eb716842c9836106a61b3c37e91b70df51d1636880468cc70a841088011069645ec1b491d4852f05740af80e90da2011c0b18a2b086e0bcc2d0836102a61e8c37e829723922d6401385c90d0e36943a289111226234c455875b0cc51b462d0859306c20d4c36886fd236e0a5a8edc74516b14766009843523af036c8eac10d011545ee008821122f6036a8e9c00f07591e7e33e82410db21e7a8e8c6a515d112a644d88950951473e0ae815f01de03b43868aa6a39b058c0ae8a25042a2cfa8e5c15d02be2d040758ad895b705740af8ada95eb058c0ae8a25086e10ac59f864b166d2bce0ae815f02c2297c0758a6485930d8c08680d68587058c0a9815f02c22b5457a8af31442298457882c305921de41528215086e212446c866096af2bcc0748b56a39303a429d8b58a38f05740af816114d203a453051c595de1e6a600c0ab053630040a051c382ba057c389870717dd2d0e0ae815f0e0a2b6e56d8b4284770a1433e823d0cfa0a14303876304761b7469982b309ae16cc3518a4d0dfd45be33e824084770b548b7830f047530360f58c0c8a87150c6cb47938f2636828e0c1d502d546fe15891bd89be03928ddc1f10bf2191a8dcc543025546de3b78d8d0ee5031e0638571029946d615986a50dfd46ce1108098a363121424382eaa35f0fa41e54b858bee2e128d6c313042e078a8d5c6790c061ce2481c903039d46a61e584390799469e1f1890aa34b180c339874b0e6d468e45487fca34310f433750a583be17048b583f90c5e4294319519f8cea2eda5c2c36f07fe2e128cec5770edd466e2348bbca33317e42d5425984b219dc35a5197945a146c2d88464a32b0fac1e35095887219fc6a1867f1856425423150f188f643c28c9c46b1b41464630483cca31f0754866816f231b1f3c400421386da084a8c5cd7f0ace0f2a608c371182129be0b1815f009528d651a801314dd46263b18654946f096451b4cf982c605741b2835319f201da8c3c4a121ad461625c80ca94cf05740af835b06a6299a8c1cd610a3633aa8c0c16302be01225aecb5d046545fe33d85b2a2fb19ec37141b786c20d940db517b831604f28bcc7ab116945de3ca8234a2eb42cc8618379013e05b2628c16302c20644008802d18a12dbe04e809b19fd29f60b1816116de29f40088a44a2e70e44631517187e218c439283caa2df1a0416a8732a27710fc89d516d86da42aa8a8c3910dce0de48a885d8a2d7077c0be516989f2114a169c2e905a60a428b3c14314ae459608091638a8604b234bc5e90bd6138415986970df619f412f4663842a10dc3314bb1854a133c06c8bb1011145861e883d3113508661548219031206f28afc57702a145761b6915b86de405a8acc68322b209048abcd45065e053c25a9156a2b31a0c19990e7029e455e2b58464a2ab07740ec82e8a2a70cd42b786d90ee51e9618787a4a2a3206c460514f8c12104c1e4514d8fa62152048c091034608840bc514b887e45262b3841ea28f0fc40ef804ca28b171c0bd51439cfe45067fc83ff1fe544fe19d8577029d44f60d485bb056605ea89dc21b00de025289cc46919e944de2b4872b0edd44d619c8cdea2670cc43b751318b8e2be41e5838509b6159c29e843b05d543ee2b290faa25f19c437e512d8a9a04b2894c549025944760be82af02f1446e6d08d1d1779445e1c88376a223134c25f401d80f60072887c4450cdd442e2a282eaa20f05e4185817aa20b1b7437184d70dfd337e2b98cde803f033c00f402b89c600aa880c5670ada119287fc519185543ee26a87a0a1eb0ffc1de50eb855a336c37f86cd0235439e19980c70ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x18845f78af10e8e4764380870d0c6e1dc2087c16302ba476c06b80e914560bcc0af8431086e2c24578861d0c422fbc58280310239035e8ed836102c605740a9815f0b4a0d941a98161167a2a04525810f01ae047c1468b2b0ef6133c08985bd234a47dc02383290ac604ec60383470b9219bc31b86010b0a300c10e8ba70b2216cc10480550cee1e6c6008829158e07d40bf828e8b0b054c8ed815d167a058c525816115020a34595877b099e047c087815f022616f48d291f7008e0ca409d8c070ac6035c2158057059208345c9861f17de14ec45589130e910b263cd884715de0454043411382c22a041468b2b099e1dec08f810f02c6292c0ae8b3d23b6054c0af835b0b36044c60382c9042a10dc09d8c0b065204dc099832506421d4c0238bb1174e2b1c301871d001e00440098b7517fa177410c411382ba2cf48ed859302be16941b2835302260ca41928047174e193433783638ee21dcc0b4c6790245044e0b08a81051a2cac267877b023e035c08781631496054c0af85a506ca0d1c2e4866f022621240b48915172600c464c80510c3a2fbc29d874882270584540828d1656133c3bd80d7021e058c525815d167a476c0a9815f041a08245c98ba7022618843268bef17fe011c29d87490862158c5d743478ef622e43788c0b11fa187c424820d17250a3608f80d7021e058c52581611502476c2d0836102a646dc1468c4d0dfe17240338c07115a177c5ba802d002231c2146d1db236e047c06b810f02c6292c0b08a8102ba2cf40a9815f0b7a46948fb80470eee0a346038215027621242bf84c9122a30143a4869f18150a360ae815f23b616f48d291f723f2011a08fc0d7021e058c52581611502057459e91db02a6057c1a3829b054a0a745638b2b179a1b440238563023e1a843528bef180a14ec264809d0e920a344898031006622ac5c98b09086e1884603411f82c22a041528b2b05362b1c1508b75068a16841b0835b0b3622b46c88c070ea6047c5f740d782c22a042d0835b0b361a1c1b18c0b0ea6035c14d82a5158e364459540d786b6166c343836318161d4c30181611502168406b809d180a124c24685bf05f319fc2d940d782c6292c17c8b93041a043c0b08a8123b6054c06b85850afe133c2f88b2b046e46dc1a540d786b6166c343836318161d4c301816314960be45c98031041a058454091db0b4205740af85a50fde2ff406b85810a7214d45dd8b09180a003c008837d16ea0ebc244867f0bb9035e0b18a4b02c22a0417c8b930fde2ff4018820d0d0e043c0ae8b3d23b616840a985f1058a1fc411b801103162dd406b887f02662cac3bd834a86c718d45958689180a1a2c5e6816115020a941b1816314960be45c98031041a1a1c08791db0b420d841ad859b04ca124c0b2837d03ae2ff48bd88268c6b1a1c0b18a4b05f22e4c106811f180e1de408781611502476c2d0836102a61bfc8db88ad0bbe2dd45fe82a122f60d2a1b1c68702c6292c17c8b93041a047c603803102c22a042d0836102be2ffc028836316561bfc45685df18a22dd21b1c163149610c417c8b930062083434385a106c20d6c2cd868b0d122f346028265092605941b990f685f31a1c0b18a4b0b420d841ad811317de05a4108821516ea301c4568b2b0d162fcc5e6416982262fbc29d81631496057459e85930b4a047c603862117fe10c4019816915de21c404383df00a6015402b83b1174e300c327841c82d3058c525811317de047c603862117fe00cc0878161150216841b0835b0b361fcc31a865b013a2f3412f8c05091a1a0c6b6411f8a761de4087816314960584540815d167a476c2d0836102a6057c164843716561bfc8db85c914fe235c46c88d306d221248fd829b16ea2b1c43f86d117fa011c26685631145044e087816314960584540835b0b36187c30986290ea618946038bff006614e408987f3023e05a404d8bcc82d30d841ad8d4d04bd044e0b18a4b086e08542c985a515de21c4469836307be198402983ff076218dc20e8c02821f476c0b18a4b02c22a041b0835b0b360d941a0834305fa044c17c810f06022e4c5e68c0b0c3e184c603869b001e0044009816916ea2ff4343817115ba1d4c0df86810bb91a6e0b18a4b086e058454085a101162eec1b484c9099e235c6028b2b0cca17248da41699726184c5e681631496058454089e306c20d94007801100262dd45fe90ab02e2200c0df81690bba1a6c68252018e9210c45d74067842a10dc03351ff82be058c5108ad523b6083410a8ab50c3e2bc234cc16102be298433b86990d362ba4562809f198947de2c983530ee21dbc33881a6999b18745a148bf886e22fc53f4891886200cc422878390da0f7a040c15d02be476c8d28c7508ee03ac8f980470aae1ddc0b18a250a5e2bcc34381530d3e1a8459c8b1b0992027414e808088ef476c63a8af3234a1a1c0b1815d02a6057c50f8a9523e61564023877723ee1a7c3508ad3157e14a4264829d013e020666c84fb09f2333423b86050f0622444468c7f0fce211404080daa3ef05740af8a95065215640b18a1f15e616841b0816115b62d0c29687411212244448b88d30eba1d7c35c86370dfa172453f8ad70bc2177c8fb8aaa98eb469434391db0b420d840b1815d02be058407680ef1436296c8f980470e26155c18e8c75154e) (ReplayFast.packedGroup 6 0x288402a8abd00ae2b9c11c80470eee075c09c813115aa0c6c0b08a610b420d840a9823704a22cac09d883d027a245c0c5875d01b21ae426486fb0d3e2ba2128c4cf054a094211cc36506a6194c101423783ae057c06b815d1542058c510814100aa2af48ed813900a6021c56a831b02c229844ba836102a60d94007801100262abc56f90ab046e2cac3bd82a5107a04f448b90fd0472180c160829d008d0b060af836506a61d743af86bd0c6e2b240c4820483af057c06b815d23b6021c56a897506b6166c0eb4141810e057c06b8ad523b605744ba835b0b3605040ebc7010ea616f48fb80470e2242b20a0c15f01ae2b548ed82c102c2057c06b8a61010e058c51081d700222abc0098adf046e2cac152877b15aa057455089752156003c18d836102a60d941a5883d027a1fe448b90fd0472180c0a0829d8e3a177414bcbb7037d0506301815f01ae2b540ae8aa10636058453091db06c2054c1a9804723561ce42b18681028230040548291159108e60b0815f01ae29845578adf046e2cac15284cf11822b540ae8aa1063625d48ed835b0b361d4c34385bd23ee1bc402385630ebe2e5c2eb423782c2057c06b8a610b4221fc8d286a10d3e2b145aa8ae883af021c08f815f01ae2b540ae8aa10636058c51085a106c2054c044836903ae08dc59586fb02761e8c8d28ac5189e0bbc1a5423782be058c06b8a21023e02241b4808715aa0574550831b02c229841b0815306a61dec1528bb1069602a405582f105de2b2455a8ac50522184c31281f5847216ca0ebc15f02c6035c510811f01121efc48b836915aa0574550831b02c229848ed86b903ae2cac5d880ab015a04d45648aeb0eba1b6402341d7810e057c06b8ad502ba2a8418d81530276075c1a582f105de2ad456286130c4a044436485b283af057c06b8ad523b605743be8777189e2bc402386030e3a185c2d9413b82c2057c06b8a6105360a745648ac50da20442043c11f02be035c56a91db02ba2a8418d816314422fbc09d85790a6e14cc5848ae903ae021c023802703ea0a5c04487bf046e245c17f429782c2057c5308163144225d40098adf106e0a361be8d54846f075c0af80d715aa2fbc17a877902ba2a8418d816114c216841b081530f820da4523834b0e860a9434386fb165507d60ae815f01ae2a840b18a210b261694029805715ce107c06b815f02ba2a840b18a2100ae2b9c02a8abd23b6021c02381d7023e2b5431b864f186e0d74578408782be05748ed8bef027614dc58480d71542058c510859306a6021c57381f500aa2af43298cdf0ee219e48f741f581ae057c5f7813b0a662ba40ae91db0a6e2c242bc8ad505ea1de408f8aa10636058453081631442054c6008ac90da22cac152879b15de0224007801315ee2b7a043c15f01ae2fbc09d853315d205748ed8537161215e456a82f50ef2047c550831b02c229840b18a2102a6015c6008ac90da22cac152879b15de21f40448087002600bc56f8ae5076210120ebc15f01ae2b5416891da8277057c06b8ad517de0bd43bc811f02ba2a8418d816114c2058c51091db02a604ec383804702262b9c02b85611802307456486d11655044e380859306a605740af91db17de035c56a8707008e1dbc3b886370b420d8408986510b220b0c37f86c921bd04ee0af80d715aa0bd43bc811f02ba2a8418d816114c2476c2d0836102a61d1c4848913122a245c424829b054a0a745648b2b158a1b4402385630eba22ac35c84c923a21bea08fc15f01ae2b540ae8aa10636058453081631442476c2d081530b0e1604218843708562c245788ae70c42183430e8bef156e044c3a3891510920a8414d82a5155e2b2459585e121d5044e8ed859302ba057c1a987010e0e043e023864b0ee1035e8ed80d70226047c163810e823f058c0ae91db01ae03a4515815f0efa1de45788b590c3a187c5a5805100663122089c16302ba476c06b80e91456164c0af8353041a082410a8b05162a2bc4307861f022619343b88773023b19e439b411382c605748ed80d701d228ac10a8af102be08345828621169600cc30f91c917de186c30791c706c20d6c013870d0eea327448981df046e196c16585b3164a34ec33b8264821f05748ed80d701d20bcc8e3815302be0d6c2cd810f0af615fc26284c9099e13345a98b4f16562d243ad8da5008e2124490870123861a7c3a9410f82ba476c06b80e9238e057c087829b054a0a745978b2b164a1b44023811117de472401391c30eea244c4848917022615745a986d314a20a5c578411382c605748ed80d701d228ac0a988ab086e1d7457886b914a104462d0835b0b361e8c35091ab0ea5043e0b1815d23b6035c0748a2b05e6471c2d0815302be16943cd8849107e0d2c412887111a624546948b2922f62d2408786630226047442391c90a72044429a8b0901b62d3c30e800f06fa2bc41d785c900cd04768ed80d701d205745808b4902c628ac17985a506ca15e408e866115e2178c337811f17de1d1c386864b0c9a20545a6411f82c605748ed80d701d228ac17991c702be187c30e8b05169600c40eb85f116de0f8208ec05302ba476c06b80e90b26169431b8401083e2d32089c15301ae0bcc41f810f109224543cd88d315de058c0ae91db01d228ac2c9815f06a60b240438579006200cc5828b090c52)) (q (ReplayFast.packedGroup 6 0x164c1b0815306b6166c1a981611156244c3ba8adb0ea6180c8d587390d0219fc5ab850101520a4425e885c823f0d6c2cd87010ea62d0a088c15d02c628940a985c90bc60442089c013086a03568ea8588810301f40ae815f152a14bc0b18a25007e476c57982a5099e1dec0a9808101aa172406b8111917e2cfa06bc59306a6199c1b140d582ba057c54a8163144a054c2d2836501aa2cfc33780870c6e2bd43268b3710862c3c43b8059081103562c9836102a60d941a984371192162431b91d50ee61dc400786030cf20a5a040c15d23b601f4579803f0b260d4c2be85550aa62cdc59d8081010e2cfc06a87730ee21b543018bb7036d03560ae815f152a058c51282a5099e16842d2863723b2235c46c917b23aa474c59940878b4a0d94325866e810305742a98b3b0afa164c1a985c90102199459f86670ee61dc436a8122810317240ae8555166e13cc0af8a950a5e2bcc15284cf0b260d6c2cd8353119e234452390fd0eea1bbc56d86b90ea647b466f91e50ee500fe03e91db0b420d840b1815d02a6057c0b0803f01d614bc0768a2514ca2d0406a808110fe1bfc4568b330b92021c59f91cd099a1df453f88d722f622ac14d85570e8a2b1a040c0d500fa476c01f80eb02ba03b45a0852f02be16941b286870b7a46948fb8081008e2b6c2ab8b4306021d24484891701ae0cfc8e6875f0bc218dc33740d78d0e00fc8ed807d01da03ac0ae8b4101022b6c180852f0e9224444698909122e057c2de91a523ee011c5a1855701aa058c51285a106c2035c19e875d0d721bf42e485e1010e199459f40d78d0e00fc8ed807d01da03ac0ae8b4101022b6c180852f0e922454489815f0b7a46948fb80470eee03540a9884901ae0c8c56340d78eee16f40ae816114ca058c51285a106c2054c1b2835322f6212459983270bca2c3c37e81890ce2069c10040d580fa476c01f80eb02ba03b45a0816114ca058c512852f02be2bf400880d50d0e16f48d291f70102011c56d8b4306021d24487818b0fea2ce43528b1b0136336206ad1db00fa00fc076816102ba03ac5328163144a00441088b410b420d840af86fb0dfe021c06a808b006200cc5828b350c52185486f8adb0d921b3436586790e1a21740658ce281ab05740b18a2506c2168437f80870b92058453280110422166c3e183690316216c46b87f50cca2ce459f85df166613343c84087886e10d459f85df166500fe03e91db0b420d840b1815f022211dc37f8087007e2bcc50f80d501ae10dc21a8ad70bbe2b3206bc16302be287c55580110422035c04440d582c6057c50f8aab00220844150815d152a0d842d086ff0b92054c1ad80530262015c09b8ad102262b5c3be8a7f00ce235c46c8b290f1e03540d08165049a099455f41138b26169406dc667083d035e0b1815f143e2aac008821102ba2a542ac83610b421bfc2e481530b3605843e183690e7a216c46b866515ae177c0168acd188e13341cc858906e614a42498ad2807f0d842d0807d08ee1bfc2e480d70d72476c0b1815d02be0d6c0b080ef1436296c0898a8d05420844008803f1546177c333802d152e31b463884cd086a047c40981a1033e059409d80890f86062c06d824f04ca2a4a09dc17f02ba057c1b2835300a607cc1028a90823f057c0b1815d143610d40b08a5b099a0e5a01fc15d02c2057c8ed807d01de296c0b18a1b00220844150896302a61df421b8a7f119a235c46c891706d21e3c04581a11a3242e43e787b3007e475c023871317c900fe59482a11156036c2958529219a059c01f4087a3b601f408883610b4211dc37f85c9010e21fc08f816302ba054c0af8af3143e25ac54a8ad7159a15643be843714fe133400988d7107622ac1cc852b0a5222da08fc3610b4201f423b86ff0b92476c0b1815d02a6057c0b080ef1436258c52d8aa3152e1df421b8a7f099a004c46b88d310760e6400088550226228c2958c42822701f48ed815d02be155c2a980470eb62a7a088c15d02be472c0778aa481af01f42d0836108ee1bea043c07d0b420d840af808715b211dc456408780fa476c2d0836102ba057c0778aa518ea22b203ed1db0b420d840b1815f01ae2b545108087041a084410a8ab5155e2bc430d807d165622b42f091f50df901f606b808723b6057c56a816314420854578807d23fe2fbc1068ab50c422b8c29b84310c36183c1088aaf04122af41a2834902ba2a840b08a6102a60d4c267811101b202a40558135159222ac45089130d1e07d4562411181ae021c8ff8bef02be058c510820d156a476c56a821515e21884571853708620d0c1a4815d1542054c3ef818b148e226c3a3856102262b9a03fc13102722c2c06c407d82be058c5108211155e082455e820d156a058453083610b4a0d94007801300fe01f456f85e3037e06f433781df03fa31ea043c15d02be035c550816114c2058c5108ad523b60d841ad8365010e0504029813100aa015c55e8ae7047204ec1a082f1057e0bbc55a8ac50c26044459584cf023e0364007801100262abc56f8171037e099434c85dc823f057c06b80870282014c0ae8aa102c6288402a8abd00ae2b9c11c8ad502760bbc56281111656476c1788ab50c3e2bc402381d70272047c18d87dd0fc6245c46982c10cca17348fe413b82ba057c8ed80d7010e05040298aa102c6) (ReplayFast.packedGroup 6 0x20418e85570e2600fc0ae816102be296c26789630ef6054c4218917113a1d7c3ae86b90d762a7c8f8844b09fa020e2fb90ac8103057c0b1815d143610c421b8a990c3a2a8a03fc03f0ef601f48ed816302ba054c0af8af3099e0a9403f86870b7a469404080eb0a5e28948fb80470aae020c00984350226021c4558343041a244c3a48b050c3e2b6a041c07d02ba057c8ed807f0b7a469404080eb23ee011c2ab8163144a14bc343803f15e6133c3bd815301060f3c2188033112222ac27d84f7122632746c7874100a219d456d86130b65020e03e91db010203ac0ae815f00fe16f48d291f7008e155c0b18a250a5e1a1c01f8af3054a133c3bd8b350106021c310860d160a0bf401882c501362c6c1ee85b30d3a2ce2043c15d02c628940a98b3f239a10dc06a408382ba2cd4599898102c62894267877b0b421694007801115fa42ac41b8111010e0ebc479837d111a2ce404e8478810301fc8d291db00fa2bcc0b1815f143e25ac0408013159a020c295852909de2b3c41b828d15a5020e03e91db02ba057c54a8163143e2bcc040896b2156004c008807f0b7a46948fb804706521564343803f054a133c3bd81530106021c47d88fd115621242188437159e2b5c310861d156d021e46082a5099e1dec0a986f10bae2e5c464408382be058c50f91db00fa2bcc0408013159a0044555815d152a01fc2de91a523ee011c1948559007e133c3bd8153042a0834104808315ae2ac455c88431156178c30f883912262b6c347811e810305740af91db00fe16f48d291f7008e01f454a855902c6287c343803f15e60a94267877b02a602040438ad701ae0d0c1068ab10c42187c567920115b5035e0af815315e6058c50f815d152a15640438ad7065204f421880d7199a2b3a043c215086e04f2040c15f23b601fc8d2807d12d614ac29484ed09de2b3c6c283e9116e355203fc03f23b601f457982a5099e1dec0b1815302be02042ac80eb143e021c56b8215086e01fc558810f027a14b42958adb0c522b3a087c15f00fa476c04080eb00fe2ac40b18a1f010e2b5c21b896b0ab200fc57984cf0ef616840a985a5001e004c566810f15b618a4567852b117e228c2e48871075e0dcc1ed83b72159043e03e91db010203ac0af8af302c6287c0088aab001e01fc558808715ae10dc10a8559007e0a94267877b06c2054c1b2852d117e162408785c9109206fc17d8171157d01fe0b1815f00fa476c04080eb143e2bcc1ad859b00fe14b4295852909d62b6c5678ad30ea618440a0801102662aaa0a0d1db00fa01fc04080eb02be14ac567852915a6058c50f808715ae10dc10a896b007e2bcc15284cf02ba0504029813100aa015c06c8ab915a21f8c11c88d3008e198431c90ac8267057c567896b02c6287c0098133159a20dc2ee837d0cfe351a0a0c16302be287c21b82150b42166c044836911ae29fc2e5849306fa2b32099c16302be287c2d085a5001e004c86c8acc80ff058c0af807d23b602040758a1f010e2b5c21b821512d6156401f8af3054a133c3bd81530282232445f88430b1222ac55585c910721cf4087834b05ee01fc08f8ab90c7642b203fc07f0111047e0af807d23b603ac4b5803f15e60a941b08365001e06f410c90ab02fe2b1c41980ab046609ca087c03f23b601f457984cf02c6057c04080eb143e021c56b84370ef615640a985890e7a22fc2e482a502822aac10a8137064a0c840448ab9158e003c10c408782c6057c03e91db010203ac50f8559007e2bcc15284cf0ef6164c0ae815306a606240878aab010e162445188ab0e7a21c4489818b156208340998acf0c3a047c56d8ab70e021c144238047064a1dc43268ab8831706240af836106b6187c56d868f17e62afa099c16302be287c2d085a5041a00d404583e1001e004c1b98acd0bc60eba08fc18902be188430e8ab70e8e2b6a043c07d23b60204075815f021e2aac0b18a1f007e2bcc152877b02ba10c42158435159e2b4456686210bc62ac4043820d008e0ca408f80d6821f476c03e80eb0312058c0af8a1f0ab200fc57982a5099e1dec2c9815d02a60d4c0a0843108562b3c568861d15b604cc3808705021d04ce075815f02c6287c0a98af30ab206240a08431159e187456d8621156e004410880d70e8e04cc487818b01b106260af852d0a562b6c30e8ace82830044108813d80fe162439e808881af058c0af8a1f02a616042188acf0c42187455b8adb109224543a34081807e476c03e8af3054a16840b1815d02be166c5128a9501022bf400880d7008e04f408f8431086e2cd459f86210c3a2c1401382fd006232741ee83f909262ce206bc15d01022bf40b18a25007e01f48ed859306a6035c218843715ea2cd459f87730ee2183430e811c81af2bcc0ae8163144a0044108815f152a14bc15284cf0ef6054c1ad859b23aa245446c858909e615543ba8b3715b61d4c38e80d7167e048c04340d78b9a29fa040c15d02c628948ed815f0b4a0d9404091cd041a08245828b0f0c422cd4218813d01ae1934337408180fa05740af8a950a5e058c512803f23b62bcc15284cf0ef6054c04080470aae044c5998111023e04f4218843708562cd459f8b370c42187410e8b0515b62c3c17e8747064e32ca09ed1db00fa05740af8047023e155c54a852f007e2bcc267877b0b42))) (q (q (ReplayFast.packedGroup 6 0x42cc453816d06f2174434944f19066206c44484ed86f60b4c6d044eb971a1a521b1c4f70bfe30421aec2b70dfd0a0e141823c85e30a1411e427b86da09ec178835d06c63ae40418ea686c711c46498e4d0bee39221aec363058e0d7417a84eb09da11c475c85f51d7d13b672685f51ca113ae74d836d08e23934429880f0b6a3a5c0f5859e86c70d8c73842f1899209ec1788e6b1cf23a942ff8eb906da16d475a819710a6201427544cf8a3a1192178c2f104f6133c64944eb8b323932267c2f5092317e42fe8eba85e309ec1788491099317e46494491875e3a92178c27b1cea12441788eaf1d6217e41b690c70b56214c457881b100a0de4264869302da17442da8eac85e309ec17885f90b6a11e475a44c9849e392a248ce6d05e217e4737433d8a7a15141e5427b886209ea17fc0011116236a13dc27b1cd60bfc1b68e751d263a6c74e85b51d2e065c37385ff218e214c38a8213115e201445483cf0d2205ac2ea873b03a2197c31842ff88620bfa163c33d058e3ac219ec469067910c674d84711c8d0bfe735827b06da16bc73a8491092a3a7474d84c905fe395c00284651b5a0c6c0ca843085ff12542d7827105fe0c6c23242ff86da214c4078185032e0bfa264ce950942395c17884c91b4213a45ad44cd848e31ca264c8851106422c86180051b5a065460c81c3030512462488c9316b60c6e28c831a897b0db400044919d2a0db4177448f9cb2146473044778a32082484a83cc84f709ec23b8e6a86bb0d7473d44778b6a0db423b8e7488f3065c1b68479215a070c6224479a142167a23bce931d363a5c2ff81970863214c40285991c8d10260b690c3105642fa200c4e903750fbe1238c2287c312442ca848e87bf05b434685d887bb17fc52a43af8bfe0db452a434b84ce12540fe42f389ea17ec608427b84f60d2c73f82f31d3639ac1b6831b1d3e0b34860439985961e5485f4397859a0da62fe90c086c711c471f435d88e239021a5c27b06962d6c274851f1cd60b1c73f8da1111620d474d8e63059642fa1a5c31b058e0bc21a4c3fd03ca19721a3c2cf09f2435a1a2c3ef05d50d0e292803e867f34743494281859e13e4228427b84f616bc11e910305020bce17a8e9485030a0418e82f31d290cf62388e4a863b0b9c1f8831c865317f4649431d86b20c14183807f8b5a0f2c1e4807f00a10a862fe90ac84f70b1c2d782f1047a440c13d828105420c6e2fe8e9e85430b5465582e903b619ac15042f18b5a0bc2180c3fd162d0bfe2da8e9685ef0f241e683cf09d233d217ac51916b50bce2d785ad0a3628b48d484650822439c257802285e3304410982d389d20b4a177c00121890b4e1e783ca85930e2c0ad42c788d211ac72742c583d62da2161c3711771056e1b6883680cf056c03342c186560b4a15fc5fd0e11024600380908543180c8b8429da2620f2214bc36d21710a361b687c8821f10e408742758cea30b209dc637027509ce1f4918a84b3181c87142518c0a46ba126c5c504b106ee3418464837306ec1af81b88473181c8c44237873e43c210ec605234d08663008d50842318046a9420d8b76432a104c60b1ac907f633c8d3283eb19e484340818b820202023c331008d031e19980c683af13748da41bf8b8245aa0dbc33b2339068619d915e833f0ae46b4418b889235da0c4c5bf1ab9054e15c8d7082830cc489b413d8d060902099c5c70709047e341823e823b13a424a846482270e441bc41118cce17a2087c5970b3a10ec1c283830b86123206bc46d1821035633e82870479021e2a087528103077c0bc407f887e02543e3804e80fb036413a88390fb9011e39585690ee100fe2c9815d02be0d4c8ed807d00fe03b40778087008e043c04085790afa155454d803f154e0bd43a3891111a603543b887730c06047206ac15f02c6057450d86370c964764551403f82ba057c8ed8087008e01f403f80ef01da043c04084f10afa15e401f816114b60a940b18a1b0ef6054c06a86030e3a47b42d98a990c4a2c1401a83df10ea0b1c06b40d586b6166c06a410f86b6166c38091cf01ab47cc3a94081a3b601fc163815d02be476c0438047007e01f403f80ed02c203bc52d84cf02c6286c3bd859306a6035446c810f160a0bc410680810b0214b42958aa71532187455186610c6e47b43b84081922a05740a9815f0b121d1c0408aa6821f057c0b1815d1436054c0878589086210dc54c86211545043e0ae815f021d035601f91db00fa01fc076815d02c2057c0778a5b054a058c50d877b02a6035c58280d5021f14b42958aa70c522a6206ad1db02be057403e807f01de054c01f877b01da058c50d816114b60a9406b8b05010e011c267859306a6035455386130c3e189455188c90c6e2e743b840d785e2083442440d5807e476c03e807f01da05740b0815f01de296c15284cf02c6286c3bd815305ea1d1c4248913042a08344558aa3160a10c43108a98810f00fc8ed807d00fe03b40ae816102be03bc52d82a5099e058c50d877b02a61c4c2ab831d010e2a9c29682f50e8e244c48a88ab109210c421b820d15322a8c3108b04810f01fc18e807d007e476c076815d02c2057c0778a5b054a058c50d877b0b42054c2d280870a5614a454c8a9d0c3a18a45518b0505e2019c2e485cb152e0df41d24087a3b601f403f80ed01de) (ReplayFast.packedGroup 6 0x22da279c47109e51dde0ea8cd68eeb1d8c39c476b832e47023afc1d522411d76127918e8eb71f2c4154749916e00041e7888b18aa0f2a3a2c5c11e351d0e12382cb03aa2d7202fc7b700bd1d0607b87ed10651c76419823283eb09240fa4711848e42ac66b8833217e07142d5470d96f61c12384c51f07991c1e0f887b88e0b09140b646f1848a09ac36cc1950dab2dec0b646d19a72018a367c19702d91b367af82cb1fe11b2e2748450811b023402446a58002222c8c9469d8596073234dc24302d91a667c381991ef11a3e0cb859887bf06741ef4651849e11b4328468b84920292332c835120d198e1d083828cc30674854465b96ce1662328c0a5231a166231dc5b520a118e62da903a8c6b136406f46258bfe0ef230dc46d0f25184e8a6837a8c2311a42358f008c1f1e2408945f190ca213a218c4f311690a36691869280ff01245d2804e8047008c03f828c863b0acc37f41ad8c620eac026407f886216d4121836d00fe06b213bc39104ed0b1e2ff85fd1d5509de0ce8cfe80ff0b1c03f8b5b04c209941a78277063a04f203fc3f106b20c340f0807e8bbb0c0c09e450184ee063a1dbc4d309250b1e16383b689fb1ebc40144cf8792159c29243b784860db41db85b5035b39ac74d81ad1d2e13cc0f7448f850a063a1dbcb5b09d216d41218e6b1d363a5474b84fd1c8d0a36011828d04860db47358e75091e3a4c2da83b71d2d123e6558e7504860db42d684771d3e16d474b819702da430c1f2c5fd03dd0a36163828c876f17fc0cb87fa851b008c121836d0b6a0f947358e751d2a3a4c74b8197051a05b440190c3111207bc1db8da087cb16d45ad84e91cd63a541218e751d2e065c683816c876b435422743b396620dea011c43100450da600083458bf2214a19bca5914850c6e1f28344862f365c02642c185964302144c19d22a109ee2ff85f91d4907d6165823281fb0f348d49090804709ec0068022811f19a432a402384f614041608e6b0b5e0c6c07e8023011e11920d6c5ff1d25023e29685b506e60db42d781f509a606b42498d430a92151c047866f0c6207440b788031002430c3e8908f03de14a411982bd020e425c20d82890be2391c05380a50a5208c40558b2501da398a047c1db00a218c404783aa804703f428085af0046119213ec58b0b1a124a0d6c5970b3a124a011c27b0a0203f418d82c11cd614b41b985af0b5a09f426984930b16165c2cd8d430a92151c25f8419066e008c0d6826305771d8c39841ad8c1e0a242f88e4706d21b643b586cf062e0ba40d6800701bd06b61b683b3057606440d6816d051a200c86187d103de02941da80cf1b5d0c5e0f0831687672efc58f80ab14ed0da62d686550c36123a144cbc716362f3455f8bc501d60ecc732427d8a0203f40fac5af08c505062d785ad0caa185c39840fd863609ec28082c10b6a39ac0fa80fd0a5a0db431240fd8a5a0dcc2d785ad06d217742bf859d0b1a136c26f84dd0832183c14484cf000e025c19b827d028203f432a86190c36014219bc5ad02a2068419b865c84fb14b413e86111caa0b34730461186da184c73f85a31d3d0a2620c853d0a5a16b466a857b0512050432e865503f6186430d82e1060e123e028800707550a262da82890ece123c72e8e5b1cbe17c43738bce891f184c308848f17822c640568a70891f0a441ab82a9223218d42478afb163a2c9c2e88e96891f02b452e8a7b14ea123c535463597a62c8c5ef8b6d091e2b0a308cbcb163602b4539457b8ad6052a1b4c5b506d1123e2e880e91cd10a262d785ad0caa185c39941f5863609ec28082c11cd614b41b985af091e177429e857f0b3a16842c684df09ba106436f86db051206840fa80470ee2133c13e85f10c2215ec8a1461197b22c7c0568a7684fb2f2c58d8a73015a395a0fac5af0dbe09f4144826703ea149c003860f05d2025c0f0812100a20f3c1bd821310aa2e2c294460f8b5a19ac0fb86588bbb16bc230457d8f2a08ca247c27b0a020b042da8e6b0a5a0da622a8e97000e0dcc1d48bd1072236b218dc27b0a020b04735852d08960db42d78b5b0a32144428d814b04c615f430785dd0636184426f86131cba395424785f106d1184e2eb8b23015629e2308cbdb16422f2405885f08c1f14b42da84bf08aa135c308457d84f614045ad85190582146c1318e6b0a5a16bc2be85dd0636099c36f84dd08c10c6e5ad852d06da0c6c5b88e7e8be339541658e528bbb0dcc2bf457d88aa2f2473f857b8596398a160c5b506e60db42d7811f001a08f413b82f10afa0cac0a08e6b0c2642dc2ee853d0b3a168418e857b058217c430786259d3a3a6474b85f9218e3a6c4578bbc8c2716d42d7800d05e239ac11e82770df20dcc2be84550c1e18465ee8e971d361b9c74e460f9c8e093c74d45f18b5a19ac32a45e5855603822ebc0b1015e298a2bfc4610bae1192160c32b05d20b0416a857e863b146428d831c8bc3086c04b452d8a5a393c1228e868bbb42dc0dd85d78a7a124a2c4c1e5031d161e0b68b451001161619c87708aff149c2c68565176915f60dd846309a6124c2c584be8af710642b3856d037515e60f081db05d1158e45786928a5b091c1278e428a03140474a45298bfe3a02280ce9b06da14041ee8e928a0339ac2da8b5b09d2391c74b824f09fb464c44184f3a186)) (q (ReplayFast.packedGroup 6 0x2b8c6348edc95c711c42358fd895bf0ccc120454d8d0608f2095c54d02552b761ac911895b715d4036814a845308a404a4a9f8cea11842e18a9e95b319d42314ad789c21bda563c5b5158d2b562da8667159f18bc31583130a8e1d4a557c4d301f90aee30382ba953f2a7c1c34aab87aa0eea54fc38921f6118a54ac387070a134c88547a78f4e0dda27cc4f90fb9046e33b811a94b316ec2d940ef8b7a03ba039c0730211221e1b683b485830dbc160477d86e2221a033c77d00cd1a5e2d7869691f317f447c44778c1611da020c5fd008128b62fe8c30945719ec17841118b6a0442139c60504e524060f585f9224923ce15e810891e31e2c42ed08b17f120ee03184e910630af40978108902713a408447df83d222423e4c5f918251c2e2748b5b1c5d0ed68568839038e22421a3c6730c06046a169c5f3176d0a061b68347076a0a04169903b145a4104250826f0f9240fc33982cb11e6119c2de8a58876b0db41a383b506da1c2c68c908f1202000414080e7015208b422590430cf20b2c1a287dd046a40f427482670c0e1d8c39c87310dc61b7418484d705c212ec0fd856d0cb91d263a587308e170db41a383b5050210c60058e92876b0a041b683b5068f0b2c1a343b590763ef21a3c4f705fe42e45158d1885030d1c1b68281120202e4830860b076a3e5c15088eb0c210a0614084310c161c2a140c34705020b4c0058e9d1d2e1f2474d43b5876a182c21843b5876a10c4385c673023510c6165834706da02e485c8d1920c21fa484784f90fbe23c21dac34705a60db41da8431155d0ed682983b520a100761c8819d003900f600a803c868f0db485782a108d611a42c88f0085430db43a442818e160a041b68fc7094209bc1a38fc90c162aaa140c28105421c2c2e08f7c85430db438582a1159e0964418428185020b4c3858fc10862204a418c3691f850a0646d836d050220ec19490ab154621747f2428190621c2c7f382811dbd28b654a904120860b3c54f42d386da02e416982cb145a2b548204a2d95ae0b4c1658a2d09f22b448304ad785a60db482e82cb215620cc11982491e052b5627b8a2c95a3182c61242d385a613dc1658a2c85a705a41694a4b836605ea276c73309d21cec69044c99116215427642d394961324821860905460b4a567c83b1f910b4e165905f08d218241b688b705a628b2264c4c91496416a566c74b21dd2b261368bf8958f199c2f34ac58bfe17e481e40ef8c1603ba3cac795187d2b0e1e687270ca92af6445885508d213b23fac60b0fe91c263058708956f17fc8204ab58bfe3ef2558c80310660712077c67301dd29663a58a58955f02e482e4a598d6a1ab412186e5046229643624aab9f8e0b2c250826f192a2a7c484883509d213dc73a83451f7a47747e1415982ae05640514aa79d7617dc7554aa58486029a551c60902512a8620988f69143423c482823311421c62483cc41120d2a7e137918691e317f44784a9d8bfa17fc8214a9b8bfa17e482d4a978bfa3cf254ac4f909ee410a549c4f920851c5e3ab87169523180c302900a951b13dc1de4a81844a025a3b6c56f0ed929fe2fc85fd1e9129ee33385ea8ccb199438d40ef8e9603ba53cc471177924462ff8fca8e170db441d46af86761dca1dac4a108d20ed45f440ef8d6a1abc19e8910817312841378d19110e1c2c84780b901de325253bc605079529d63398122917f1d2c45f91a491ef11ac1e483cd079e13a447b47c185961f02539c5f9181929c6390863294d7428486947c184da1f02532c5f91f9d23de47b919294c7033c05b4a618bc618c252ec523007d296e2fe85f920f529562fe85ff20d115062a0862a94a30f2c01f83ed05d5292e16784f9145b0db414b8d19110e28ae3f4908f0fbd288615a80e2943f07c40e749758bfe3c22255c89309550a06122846b050122ee2fe88ba918317e446048bb859a22ea1a1c3530b360d6c1728342924317e42fe8f10923317f47a24917906a245616682329227206c089491189ba122a161c46b0585243e2b7877085f3181c17c4909826223f468c49078e761c62480c4f9059e1f7609887dd1a3123f638580b88f9311a43e448fb8c160f32479c4a1076a325246dc60b21c523660f58c6a91a711a416148d18d0234ba467c60b1a9923263ca8c94918307ac61e91ea917f1cc445cc3310ee5228639d88a0915b0e2c68448ab8c160be2450c2430d69226e84e8296912309ac858487f8b6a41122bec2cb0af921c61248f9490cb11ac089891910a9203e0cb880e8e8b16d43a2485d86da46622bec24906da15f2423c3fd0c8d20fe13582dc907b0c0c12f483b859620e61359176906f0e440ad46b784921ada309c24f08e20f54309483186da0e62414c5b51c59209e23890cc904b033c05248158722007a409c5bd1f8918ee2de863a901f428467947fb8a3e2d6a218c46906da091c21847418e8208d23fcc1e90b3d17c62f8837a8feb147c1e544218bea10823f9c5bd0c211fc62de8f688fdf20340c247e386da22da3efc0f7016208d23eec7eb01ed1f26250826f1202290a3e1c2cb21110b0e25082c28f8307a43c647bf88da36823dcc2ad0dfd1e8e0cb8c44858317fc160469d85961a7441890be8f3717042de85b51f3d1e4623482c2838b05bc0e282328f1f16d42de906c8c27184c866478988e2) (q (ReplayFast.packedGroup 6 0x1dfe1d383ad0c0a2faa358c36506a607fc520813f0d620d841ad877e8d632e8c1e08384878716e43588384827f19f409f8a27078628642d94a4182c605745228b9f00aa2cb250cc36106b60a8c526413f827e289c67086b18782437a0bac15f0b4a34dc8c086b1078205d45d1494b86ca0d4c00681ff161a16842c9816302ba057c2d28161230a252c214804b000a0a3c1df80c91a1632a462f83a7143207a409f80131481252e1b28353001a07fc274894b0efa32c24a5c1610b42164c0ae9185001a0014064894a942f343459a8cec9297058c6868c8f18c607a403d8a4090bb16fc319484182ba057c1ad835302020b8c28f8b0c81d303a4695428fa3022104537420588522c32074c005001a343455d8009195603a442e882c81d303a4116836106a60814147867b0d72343455d815d02be08d415e810119d6332c1678bad1671081650b838b01d200246868abb18c605740af81610196081459e8a7d08aa332c4a58bad219208c46b782bd048a040467e8ceb0f8a0b3c5138d8d1af129f60b0803f057a08d44a5c82d1066422c0c28017129642aa50bc00901d2343455d8c63045a05740af835b06a605845868ac10196081450b8b210cfe116c01f810305c9285e2d083610b4a0d941d681bd14f908166558d0d0b26058c0ae85a506ca0d4c6b58205083e07cc50b4b218b420d842d283650c122fac2d983a70b7606d453e4ac181d200246558d0d1576112c116836106a6032414790ff0cf635e42329183059e08d4416908b1876434c6b391e11ad52aee074815d02c2099c1368b3d019528761368bac8f3719fc091479382ba057c08146278c064372290c3e90dd90d0e0ca90a885ff0d0c46d8626827734346b5859302c6057c2d2836506a632ac20f820503e604ec50e8057157503a60748d610b42164c0ae815f02c2332c17f85210196461400284950f262cc4081479398c60dc411685a10b4a0d0c30580010546222c1d68d67089e21942338d3f0b860e1a290c2ff199603a46b08371045a099c290828b1a1a00240028cab18c61a1c68c90ab211e203411890d3187609146b5879b154514861b083530f250bfe6b0822d06c20d4c6ac82ff0a421e4e006828e8a4335846ac82ff04ce0a2c2908d0c85ff0dc40ae815f02c2032c24a82ff0efa33ac27481028a43332c6b08371001232ac68c90ab211e203411890d3048a35ac2908cfc8d97180c2c840e9999603a45608d611ade05740af846d0202040c15e86ca81d308b46b080e919e211b41b8835b06a60b8401f84e90f2503a66b080e9158309246b7445186e21e4a074c22d06b60d8412f859b0b421234074846d1add03a60ae815f15822c8407580e908a12cfe53383438b260d0a59ccb3d1ade35d46bc90ff08ca356400484e9167216f412c4b3d896e35d2290c52114791f660f487d88a4319f42904b3b8cf21fda290c67b0cf21482513ca271a7d2ce66558b851ad52cde2ff81ca86ab1b9c1aa4b35a11a2fe2599ccb5058a329a598c4e90ef92cbe300917e961b356430a83dc94bb1a043fb48118b260d6c2cd8353102129468458c0e947b18045db4a17974228f402b8b0c8a43164c1ad859b06a60b8c290803e8c4f164c1ad859b06a6189a44dc67f0fed20461738527007d1fde3018bb68f1317e460b46fd87fe32aa1b3c1e906cd1ac61ad83651a1d1a5e1b8836f1af9189e1708a5c8c2b0dbc6ac43a586da1e2215dc67905750b260ce819919f5093644d804082e3005c50b4025879e00940ad413f82c605743fb4025827e0094513413f879e21042cd85a506e60fec1ad83650c2a189c3148621027e078c16483730b3616941fd85a106c22edc2f386fb0cfa19ec33c83a4827f0d941ad81e306e604fc34b85a10b3605c48cf848b01de09341d2413f86ca0d6c0f18373027e28dc408919f074b16842c9815d02be0d6c2d2859b06a60b8c52881738202149209fc5a106c2166c0b88129233e1bf409f402586e621041ad83650c4218a4313861503c60db41e78b2f187216841b0816302c200940168171036605cc89786b0804b16841ad85a5004a0e9434bc17b0d2e2eda597c3cf165e0db445b84711add2cbe003836d06c2058c1ad836506a60584661815b21560e2c406802d000606446508b2b83d2060a588cd171b3a3622513d1731acd1fde58887f7147e016c51347f782c605743fb484190820fc46ac4b2989d20af401f484183a20f3c2ff8841039a0af4625803e949716ec5254b278cfa08f2592c21f03792c8e19882e68c8b1d5c3224b1f89be037a2f8c3d50be12b7e341832f15bd038658a80e08bbb0a142ee8a2a963b06ec57a84d30ada12fa58dc7730fc215bc0dd4b198562153258ac4d909be1182587c67d0dba2b9c18ec4d706392c2e36b83a48133089404c417382e205cc35a4b0989a6151c1754b05861e1d4a549c6df0edd227e44f8f61152640e244fc89f209a13ec7b1489f89ee13d47b64503908a227c2814b018b8205e257ec31103c504ae2e381788087010c0954229889208a257dc6050c5d14f6186812c81830aac06041f786e242aa0d5c53d0ad20baa0c7c1f70356063a57ac68308c52abe19e8aae95e714fc1df852695e317043164aef850e1b8a575cd8b096e0a1c06a800515d346fc0654ae78cfa0a14371464990b21922571cae31f623edc2368ed695c7) (ReplayFast.packedGroup 6 0x250463180cf19951ece147835306b60b9c08f82430da6164c2cd8527007a19f468c87cf0f66315c3f58cbc8f6734643e787b30fd60b4466c47eb970e1dfa3d9ca4918d9124e0af896b1572346424987eb01e90b8e1a9835b05ce1dfc1b0815f06ca05846428cc318b2330417180cf14bd04ee012828f0da6164c2cd8527007a057c0b18429000604ea370c3e90c0a18aa369c35b06a628cc01285c70b860a3c2c9836106b6166c1a9852504ca2862147c28f05ff16fc01242e18c1216ca14bcacb1ab10a3e17f867b0b66181417f867b0b66180c408413f8da61ab2038c77f02ba344c6728d1f07fe04c40f88b12807b18245d1402f8b260d4c12086e10e562a4a012cb0d004a039c69f836d005e0f3c45b8ccb08d603ca012c02f1a7e009401e85c100e205e2050c0cf1a321f3c0504071807a2c3401783f119d634fc1e7819100e2318c41b8d67051e06a41708d7480e334fc1b68003195604fc038403d99fa34fc586802f07e20f3c0b181611482064401e8d0d02b60654533403d961a00bc1f88a411a7e323c1e781d5000e318c14b815b0f6600f2533ca8918c5290669f8c8f23821fbe8b6880285c31dfc686916d04e21fba147cb0d0c0a16d486f8ba30cf60bfa078c36d079e22da017c02f1a7d026e2ff8a4080e31dfc68c87eb01e100be1b6809b0efe0d6c1b28353161a1fd4147802f00e2299c0988a2303c629bc53e82e1007e13a4352810d0efe33141408cce94fb2c34038836506b60a3c017877f14ce04c451181e30b82233c04d4a6f8b8222ac04d4a6781362c343fa8cea80e3026c58687f519d6026c586820900e23582524cd9d03d61e2c15e908b143742d41204071961a1dfc140809b0c160f2c104828f06da03a42d08593097629242508d75195634ac8a78d6b0bf21e2c8458a4d1a1a01c40f58a1b0162061a526c67915ce0a148424a49961a026c3058b3107950a3e04d8b0d051e0db41b0835b06ca0d4c000888b1b2a13a428c8c83232631fa514c01100b9288e50d8a2281e304c40788b290d49286e0b1815d02be286c54c80311451286e0b1815d02be00dc01a8a1a948b16f456644fb89f61f720b9c2e702e529060b1815d0002427c43481e5077a0ff403b4a3989421df2511c16302ba057c5838a8f0066288a50bc1311301026e69f8b0d013617f46bc409b99c2026c52040f39ac2285c675409b813603cc1b68a390c12360c1ad859b2156207c0e681d519fa170451e86330cee1d4a520ca410b26169420f4a4181e6058c0ae8a41147e079403b8413001634340f58d6a948317cc2fc85fd0792104c6cf4a3f86da427a51cc28f191d21061ea8aca81e70af40ae815f020203cc67482d11aa91fa63ab899081e7057c0b1804b057a026c0ae815f020203cc171836d0fd20ca467b47e9857a00fc274877f05a2336464e810d0d4a002c65c46a58262321a171cce505a23492079ca6f06da1dfc15e803f02ba057c0b98101116a1f2c85c87e90b26166c293813d04ce047c12184e905c633dc66c8c9d021a03cc0508131019e32e40018c7885c70db4855880d05c6061c168849383d633ba171c6090792104c168824d97f232920b9c03f0b2605740af859b02e5027e1b686a4813716841b0835b0b360d4c1718a410136097c2498a67049a21040af8161147e28e46788cd3021a2b4c52f809f157d28e651f8a39149a32f251cc15f06523364086847115a521060af8d4f19d233241248a3f021a2afa126ca4914ce29042d0859b09260d6c1b0825f01360d4c171824d051e210464c424d82c6057c65e8c7f049a3362420ca7d19391a760ea869c81370d6c1a982e3007e210452085a10b36124c1ad836104be33146938d3508e2026c69d835305c6339c52282d1147129f61668a4d88e209245e44a41967e0d6c1a982e302ba057c0808a40949329bc6454a4582c6057c6938d3b1912339c126c05103a20932520c8110cea16f405d4a3f85960b3467b4a3982c6057c524803315a528de3d9803894670b9c01f4a2f8b7a069a513c3e915f1026e0af816117aa2b8404d8a8494330b9c08f4a178a361e4a50ac51923d1252e04e89488eff03a466e46b1848e161a1e1c3ff0bee2a3209dc13b059333ac09fcccb021a323a074cb0d027e00fc2c9836102ba057c1ad85a506ca0d4c00480e9001a001408182e70d02182c1e583cd083e47840de82c9146e09442d085a5075a0d841b281bd079e05740af810306a607fc51386b107861dfc685819918bd1dfe0128b008787352c66883a51b250b262d085a5000a0024074813f007e0d4c1ad815d02be040c17386810c160f342c9841f23c20eb41b0800d06ca06f40ff8251144e318c35883c30592346a358c15d02be2bfc5568b790d6203ac65246b182c605745b18aff00aa28ca1e1c1950332340209fc009161a03a4006835b06a604fc22586830a361464173824104ce460c6558d7905a21ac209fc00d1a1a04fc6b083c319551ac66bc85fd142d0f0e0b0815d092a032c1338bf903ee20320bacab3006628e209fc00d1a1a001463180e9001a2c340b085a10b2605743588267230a001406a836506a607fc0ba8cab0cfa058c2d28c8f03d201ec09f877f147d04fe0b1836506a607fc0b08a150cfa0d841c5813f002e0f0c0de8a2e8d6303a40068b0d12960a1c06a8005195619f42d085a50d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238a54fc60b07892a6656b86f708f60e1a54ac1970da92a4e26e81d719b608f23a4c6730c061d22547c6050d55103e2418ad886c309cc1b0840f1afd150e36f86dd0662243a025c04b0a860132546c28522552a265158285047609040238b0e950b103c1e4401ba2f2006a53ed0db07d629ee2d683c894df06448a2406f887e01ba534c78b0fae02d23edc7db11dd1ace33a86b291670a144594a678c02170458b83f103be451c20983ab0c5d29860d8817894bf17dc87a4a4d8ad6331a02fc07b00be1e2a520c5f50b5528ce4218893094d289e2b38439051d1d6e27086fa8bcb0dc43c5432b8ada009217fc32b02fa05ec15482fe846308c43ad882481c3038426f85e51631288e1fc8734943319ec23184610a0a12bc147491b8212040c183912c80df01bc2f0410f96b62c5c2b383f10a4216fc08786d709b6443414748b7848e07545af489583aa2cda410c1eb104120461368c3a8fd70fa48a747b3912a246a0a8c10302a2041a3d3c391033a05b43d0d1a30bb11e4e1368354851b0a341bd477f872206743d3477d9f1e091c824437786ee0e446f047298b5e146c394846480cb01940804775a0821cbe25b8f308e5316bc2d6851b0782118a391c4610a0a0b8a355c1bb07822bd207fc0ff22b22baa19dc33b0d551bf63b186070cad12ee30584ba8da7030c5c44203869a0d64101421b8436025219cc3390edd178e23f86d689cb18ac8d6862e865f09b438642b9844e178c887414f8ad6053a071c2b909ca038a0a8c32f02a11aae2bb814c8d331514220828e811310dc04446978cce03e2325cd7f0b7e094415585208c2b11ec14745d78b5a2fd22d3c43b075916961e482ab07950ef624183bc8b4316d453d459b89c210ec14745939fba06747c045798d3206540ce8fa88a4f0e447f445238c9610f465d451383aa424a25dc50b0795124e315822303c5058e32587308113085404440e589be039207fcaeb096e058c07f81ba857f0b4415f44778cf2181c3ba442987360e12012c025152910760128b088783009455740fd804a03f21dec025153d06ae01281aa86d7009423b431b804a0c6a1b2c0250af10d8601291b086b700948aa4353804a425217fc02521c10a76012829c85d7009428942d7804a0b5a174c0250f410b8e01286aa859300942d342ab804a0daa14bc025223d0a3e01282ea84b70094174420587d21b5a0b1c28722dd058602291b282bf04ac2dd81330c4217aa0aec1d9044e04aa079c1bf0102077c3d28a6081cb0aac07240e98b8604a2017c60321c5009601284e901d10096102802f004a058c0ae815f000242e4445909d01e605846958b0d0852323c0809127057a35e42fe8da1039a119c0ea8a2719f90586102800102c103ce01780e701e62c32102c02f01ce0dc4079861482c3222c586802f01ce03cc6d08467051e1dfc01780e701e612846ba8371045a0814012836102ba0d6c0b08ccb08da35bc2e1829705ba02c42eb8a6904b604a41e08af8852f0a3c3bf802f01ce03cc2508d7508da35bc33880250b86119c12182450d6a33f40be862915f10816012816302be0814147877f015a00bc073802506b60d946478b0d01e60dc4000888b052e078c1f48c2115f10a5e01283e914450a3e01780e7161a1df4079424d90663252074c793005f0934408802502be058c214828f005e16840748593097e1dfc0ae815f02c20b244a08963015a25ca147d0b9213a0a3c126802f0b4203a42c984bf004a166c12882750a490a3e1268d7919d600941ad859b0ea616fc30283e90c660744020424d805e35d401785a101d2164c25f8b0d21fe1dfc6b084a11ac200943be817389d2094209fc243175104ee2ff81ce813719fc22e40718b7e234201fc6810c4d00be147813b007e00941b0835b005e01c404d817304c9026e2d6867d04ea120c231872f0e4604fc09e40718b260a3c09d803f013616940178607082e185433e816302ba0d941a9854d1456099c1008071215601dc4068bf9166505ce59d813a805f0a3c09d803f004a0d841ad802f15ea06ec2418495049a09942e390e2805f009401f828f0276026c30a8297149a000443490ab101a19f45f585a106c209d437f802f04ce13a40b982e302c605741b28353040201dc038818703d232bc65a85ff0dfa0ef2038c16302ba0d941a9820100ee01c46534297827600fc04d802506c20d6c24a8455049a0bfc1328af9079e13a430a800110d20a5a17fc08500490936147813b0cfa00fc0b982e3013618543bf816302ba0d941a9854d1456099c10090ab00ee20345998909049a01c20b9c09b0b2616941718416813714646ca83e9004900fe675813b051e03a42d085930b36026c17f86970a4600fc17182bd02e62c4217fc13b0c160bfc871409b851e04ec04d82ff119d026e09d828f0b26166c291809b05c700942df8258813700fc15e837101d216842c9809b1b023674689817389760b8a04dc03f057a0dc42c985a509ee05cc04d841c82e733e40b942e3850a19f401285a106c222cc573872917d6021437f417386e21dfc01f82bd09ee1f74655413b86b60d4c0b9835b06a628cc147867d06b60d4c09d828517d904ee09d83530b26009414786d30b36149c01e815f02c610a41b2820105c60b241a9835b05ce0a3c36985930b36149c01e84e90efe057c0b084930f66) (ReplayFast.packedGroup 6 0x104c1b6901d06e24064257902109a6221433f90230eda1b34131875713cd22161b6837108c64062441c36d1eb60dc480c84b11e4a12bc81084d70b3a3a2420f814b02622abc4c7901b0dce407c427c675145d141e33f847f0a0e118a214c5bf046e213c1f98428909f19fc14782eb096a1192414c36f11e11a8656b86a10e8e06747d944f985a213e23f7c241060608f23ecc51116611dfe1f683e3051d1b3636682d1059a3d5211cc61904711de623587e28e8f0654350472394c2096a388c2450eed068e0d181a504b50d861f48ad304a20e24886836109191c0e79c84691e651b0e1bd83b3109e090c84e8b9b023d1a462b084028a6f16bc2d68537082e128c39184628a6f16bc88044a3867a136c147411d8b5e242408e87dc867f11a419f8b02893716bc2d68bb70142383a1c6c5f91c310c7e18f816c86eb22948618391033a0f7c8a843418486099c2a64331832e1f6217dc46909420bba164c5ff07a1028641482c901421d1c1a085af1c3638cc71585bd0b7e0a147188e21047a11a4003824304ee36a2164c0a10e8e0d0470d8e2b0b7a16fc0068e311c42381c3738469094232b4442888311ce430c362826705f502862de8e31059238cc3a380a1001a381a050c5b51c5a1b9c388836d0e8e0d046488c8d1c36324c00090ab11de22d440182fb04ce290c36184950946126c85b84670fc642cc453869106f214dc381838d108a291c05042fb8b5e08f40038243063a36a2164c7110e8e001c164834106620bec3078da686630db43a38a2b048616d48548e2d033a36a2164c4670b5e118425984af08c616f43a381650b6a1de43f7828514561774120824315e6001c0438331121e1aa43948509051e19a4132835f055e0b242478631079e0dd43bf8da886eb0dd471b47ef8682386a3bcc5af08c616f41a08e1b0b5e2a223a3ce1510521d1c86885bd1c62065c40390c30b32380a3a3c8291c2a0d0438882670b5e1d1c11e8e1a8e8f0db40cb824302da200c86183e51c6a07dc71581ef06d617fc714434186821c462df8e2086830d042de8e30868316d41a087110e8e065c0ce8e15000e36a23a3c711048e1fbc0b647118b5e16b45db8e0e8ddf1a041208737004e181c8a943d199da2f8c5fc4341868216fc712836d0e2218ea1bac2bd03ca17fc2df8a3f1c490d062d785ad0b6a2edc70842fb8b6a387a14fc05107a2458442290fd148e02843778341053e1d1c34a40a18d261a4417d874680a31de43bd869080370f3c1b68cd7166602840e883750216006c03c805096af07545fb4b5588d613225a9c5af01aa0a1c0fe48ff894223fa5a7c4d915d92b9657287e58c0a0f32022c0450fc928ce2ad84c314650aa615482af0a992d3622180928d6b16f435a863308ce42ea3d4c6010b6a1ea25a5c3f1229d212e0f4884a969317042da8f9083fb1d8c0fe825905361b725a2d1a907960fb4147464985a21922534c131019e29a230dc3710c352d0e208828e968316645b38c26967f224c25243dd86e20f7259ec197214e1c1232dc65b0f7d0da61b88368967317047c4408386de020a59ac4f70f7d22f6473879911792cce68c87cf10492cc6282828e965b091c18e47738ce628ba3b8c7710cf21dca594c4db03551a8e6fd81d51cd914d6261839482af055c29a884289171804147848b07e619a4315431d833a05b214dc6a3063901f614d807c95d32ba42a64b0d8d0e2c32559c16515652c3e33d86de81c31a0c07045278a4e373227dc36f09f52bce1428b0e89f30dc427c4ad58c022b5205cc371017122fe30188be8c1f0db43074aef96522ea212ec4db04b92a0e2ad8a828e2f17d438b4ac38cfa2bba37ac5c70de906be2db81ae943f17e450f46e18b7e1b82513c56715e50bc633e82f08d5f14fc513469989b61a622bbc5770d5d23662fc88d89503182456148bf8ce622fa37ac18907f2077c04081bf057243a459441af835e1bd42f44029888e00a45404b298256171c36b81330f4a18c4319860105712ba60028009216e4564574401b86da033c00d42ef86e20bba591c38b03112c862ff8fd4963715b42b7865c96330b2c84f4b138ec64412588c61d0bcd2c363b0846d08e23fb22c1c8711ff6160c7c14b0988261c22583cf1f1f8e12847df487190e209141238f0090e321c47694b0183ee20ca57fc2eb185512ae2558842886b10d421b842b183522e62b788b88cdf088c3374aed8a7e1594147485186e22142575c53f0ace43ca570c5350a662bb256bc6a11bb6065c6e346a98ec62c8a12bc4f71709095612a825704b50cd628e8cbf121a0b7c89586a918fa009c19a86070f3e2c6a332c665192926d63058519078924ee4da893b0886086a275c2cb048e13ac85f4ad387d216fc88985208c9317d450f81f10c922062566c67b08c92b060408021228d03ce2e3808107f206240ef82b915f218bc30180f282bf06cc1d1815e957f33cc846878880d71d2c0354abb95763b2c796846b1e8d2aee55d8ec908e23ca255dc46d08d23b0a527c531149d0c8e360832295730fc404a4a83884e100a527c42d06ea0f6a350cdbf1f1606647bd417185661a8437c4011802205c45274011802a00445414ab394da164c6e44a6d832a065c6f74a3196e629b40098a308ec33ba477684691dc50c8e1918760955f135426b8ac6955b0b8c1c247d38fa6)) (q (ReplayFast.packedGroup 6 0x23e012807506da027410e8f5b09d2116c28c9023011e0ff420686492039023e302836d0b522c5c71080bd103a241438d87550eae023c80e40bd86da287c020901d03aa28f47c440ab86da009403a809d043a3d6c1f1858f0c0a00ec0548131097e02ac1e4836d0b520ff4206890303e24072055c67b06da0af416882cb20463fa428c879f0e710276012860500761f6404e83ed01f90276012803b0fb229da03ac3e90b7e18141c484550781009601d836f06da405c2df8025013a108c1f980b501820e241b78ddf019a355c6ad836d202e119c22a8483163e46fc8de903f1df235ec05480bd0a9a0a6415a87751fe6451434582491f1a1f3c3e889c91376264c4bf89cd13822004470826903361564374852b224201d434a409d804a0db41b7901700761254055847f09060a3c2599041096a038458f809d1fe502ae1b7836d202e16fc1c4802506da0dbc80b85bf007612541fb8b4f051e2bd42599041096a3fcc26381530c6a0ac4359809c804b0dbc77c836d06de405c1de80ab004a0db41b790170b7e00ec81f80c701a60a3c1fb838881a70db41b790170b7e0fcc05a838115f2377c1c5839b1f1a033c81d819d049e0c743ba86e70f41031e1b780ab004a0db480b803b08fe115422b828f08460fcc05a8ddf019e034c3ba872f018e0e6c33685d717d5031e1b7903f1aae356c01d836d20761b9c37b8a0d13ea14ac1ed887310da235c42285570ab21554509898f13fa44d429185771372283c31b820a816b0fcc1ce86ec815700941b6836f202e00ec24a858b0b1e12cc2b2856d0ade15c482084b51e6202ac2418457207e3be40678ddf013a3fcc05a8271016f001c7de40b586da0dbc80b8ef908ce16fc05a903b15261b9c52189d511ca229c3498243049e442417f8f8c816b0db41b790171df20e8c39a8a230d2e001c0af8e29207a3ef47c6824f0daa0644016800312363a4c10d8f61024e07cc0868966813b0dbc77c903f1e620db480b822d04de092404e903b000e057c1498261137502ae1b6836f202e2bd47f9826f1df2033c6ef8c532076027456c903e814704344b5409d866e2eb2012c36f1df20db41b790170076125401286e5013a0fdc1f9828f15da12cc82084b51e62028c1378ff30d062bd45498beb09060df430685d6814702dc3ed86c4813b0db41b790170b7e0e244a880250dca0dbc6ab8d5b06da405c23f80c7084a0dbc1b68371092a119c23f845508ae2564295855507b621ac4368877113a211420284ff00a6039c04e80a312821f340938b2309a1027607380eb01da250c8ab894c804b0dbc6ab8d5b06da405c1b8895d013a40fc055846708fe11544ac802512a214ac09a815712a6155421280b507b61f5443587cb10ee2274345840509fe3fcc02980e701d645644a1415786da0dbc80b803b05c615b40c4828f1c5210fc0198922826b254422a895908fe119c05187cd0fae02d4063c95305c61bb205ac52b06de0db41b884950aaa10941ed886b10da21dc44e8845080a13fc3748775026202d2012c95d013a02ac22a895908ce0dbc81f836d202e16fc6ab8d5b092a0fcc1be80250656253c2a884b30ade410425a8953099625843738f31084e1af41c980b70e7e1f5445187cb0a5e028a055c36f207e0db480b85bf12aa1a24346895f12920e242a583f9160a38a418a8cbf128204347b0409d86da0dbc1de901680771354269842f09b2134c26b84d5098216341b7836d06e212548ae90190c0a12c42578f25204208347ad84750fca13a422d85190a62014c1e480c70c6e2abc80d85330ac204d401d89f113d627a4373840b203e21e443b85bd0d5a2234466861d0c5211cc4f789a50b02083a01dc36d1eb604d41e7915d162e38846a0836f013a1b9c4ae8a0513fa02ac20584270d8a21ec43b88ed10b6055c3da8395002600ea04ec36d22ba2c5c7108f5b1a8234f41b7901f0b7a1ab430e8751237202742e58433140a27f44bc840710ee055a04ec36d12ee27ec501895b022a027421390f88ac30db44c789830dce172c80f898d0b7a1874356453386da3d6c7928371203204bc0a6800b15be3eb47f486cd04e21d02063c36d20460dc480c84af204212c47928d411a7a136426984d50982163424a901d0eda1d5c4ff8a0713e6258421385331322031c0a689d915be09bc7f4453386de158405584050d8e21dc4748843188214cc38b453186da45741b8901908ea1f9428c9023041a3d6c257902109623c942bd8e89026214c480e876d0fd114c68ae84750fca08341b68371203212c42bd8f5b1e4a3a2409884d7131e116c2579021155e406c3738a2f203d11d61b6820d1eb60dc480c84af204212c4792915d09a6135c26a84c10b1a0dbc44185ed08ea2abc209901b0af63a240988989130a263c4c18531149e1b9c437888f08e511d61b6915d06e240642698209204612bc81084b11e4a136426a84c106de40743b6875713ee281c4f98961085a293c298886f10b6223c1ca80cf08e917b62c6915d041a220c53b420d86da0dc480c84af204212c4792915d0c0a134c26b84d5092a32fc394890b0a36408c3558ad91fd2407c13788850526361c106901b0dce290c5098a0d11de1c4c41a8c94841b0db42f6820d03221ac47c4488586da27544e986e70d12406c58889d691070db41b89019096212bc1df8b1d1106) (ReplayFast.packedGroup 6 0x26ac4ef805b1d110396076801502ae009410690ff232e0fa41b680e504c61b34054913f06da279c4d589df0272190c4e88333029e119480e85b10cb904e61b889e71356277c4f086430d82156c19187b309590396076802502ae08348cb801521fe0fa41b6814b02923514072858f06a21b344d589df00b22ae449840ed802a055c012820d21fe465c1f4805301da01dc00480e481db055c012820d21fe465c1f4836d08860024001800b1eb6408c6eb8fe91e4a05847d682cf04d608d4416908b030a30ec0c8819520363e242dd817881cb0dbc1b6833b04c61b344d589e713be278419386430ab6102c42f891f1a5a0c8c35c86bb13a2279419982ad0521005600a83e906da055c012820d21fe408c8cb8f5b01ca03b413381e506da28b440c908b030e032a076c683027a1fbc6a440e586da408c7ad8fe9059e04e40058fad04d6002479240cb80163eb2063c683216e46fc072823c81130b44498401587d2055c012820d21fe0db481191971eb602240f28e89022a00542208af7074e42dc22f84e31fd22934167819b0196248c063878d125e06347d640cb804a055c044811507d20db4744820d232e005457b845f149a066c7ad90ff204642dc7f482cf08820e9c27181530272031e1b68267015e032c7924015811204541f4836d1bae055c012820d21fe408c8cb8f5b1a8234f41b880c70b1a14440dd815f04c6277c4f189e113b624c421584ef002a004c5198995129a02a451040c7811204541f4836d1d12375c0128157041a465c663819b01da0c6c71080c700f6130c49940ed804a055c1069197198e022408a80ec82a7250c02b8952822b110c2f040ed82ae130458b80c7804a055c1f4836d1d12066c0448dd7041a43fc81191971eb6350469e81e506de0dc4710807b126624dc49384270ab604c42538a33112e13bc08a887d1276249454191b90c6e080a044c0890882083c0ab8025041a0fa41b6901d018e165426d845f162e054a063c157041a1f648c84089841e003c0128157041a465c1b7836d07c6087407684c1011227e44f68427072a215c43b84070d22014c663898a811300940ab820d07c6003c1b6820f07d2407410e80ed21fe408c8cb8f5b0112193406390b71fd20b3c09c8267000a3c94137917d204104e60f285a91515031e2ca9197162e031a076c7d901d90226007802502ae0db410783e907c6087410690ff2046465c7ad8139011108762c6821c82730db480e860903ca477c27482bf0eaa1952044c02502ae08348cb800f041e0fa41b68f5b01120f8c58b821a81130dbc1b68269086a04e42ad840310f6220442d873d04fa27bc0448053198e0a8a134c36f06da24cc49b842704d22a0a158c85b10f50a8e1b7836d086a04e42ad80570806260c134c87b10b614d209cc36d06e227e44f489fb126e130c1ca885710c2224c39e808900a6331c4c381390262129a107c00f041e0f8c134429386e2156c252427d884e14d2134c3e902ae009410690ff06da408c8cb8f5b1a8234f431b83f107da08742c684c10b0a031c85b845f1fd213a4167826904c6277a134c26904c6276a134c36d084e0e5442b873f112609a45058a0113c21d6419682e511460c1c1848ae084d30dc42d4855b094e1294075c7570cc9031e260836d1c423d6c1b884dd1de2049c086897112e625b4063855b084e03ac1ca421d87d2055c012820d21fe0db481191971eb6350469e877f0fb215440dd815f04c6276c4ef89e313c2130c213839509de30ba107c157004a08341f883ed02a62b9422f415387d2055c012820d21fe465c22085110fb21a64270836d216e3fa450c8152841b0db41b883e92031082e23d87d8833724e44fc80571315057e0af82cb05a23ffa0afcf57059a3db20abc15f04e6055a0afc157077e00941b683712032119422f867504f9055e1df83fd004a0db41b885a907d240640dd8fe907e20fb43bf90ff159a119422f9023204216bc33a84670d32137480f8ef10492054c48d81b702ae042c08382bd046620b44158859114e2ef480d8ac70bce407432f864482af092405380c70fa214f441989cd138e1afc5d6415386da3bc481090231c423d6c093810d059e031c899896a826b256c4b0863f128d03b6147854508bd03ae59f885681c3284c50486c113a9034e5d4911d1079031e4b9897b0d7625e2060c0ab0bde406a05ec24f12d2252c4e2408f90061ed404740ab8156283c4f885cf134102ae05589970b96267a055c5d10b9a27ba04ec131130e249c02c897c811f428c77d407586de3d8477c8e29024e04344b1403b8eae172437386f7142500c601d80310066269a01dc96f006a2592012c03b06de0db41b88025203240e42df83e90c0a023c25c810f1c5601d47b182511afe143414782e3016a0e24542843d087e37842468e950dc201ec151869f127a24cc49f85cb208901d6012837106da40641b79039021e01d4012837100760dbc81c836d20320fa4302808f097219c4824867d1fea16a4715829d0d3a3e3a047c5650ada0f1203ac02506e20dbc81c860506da437480c402586da00943028075013a0f8c5428e8906da009403a809d043a3d6c1f1860501563c9404782bd05a20b2c8118fe90cfe14644da873921da10348a9408f804a01d41b684b72042027410e8f5b07c6023c3f283fd081a407432482092045))) (q (q (ReplayFast.packedGroup 6 0x2ce03a8015017a1bb400a8371208e02cc1ce8605018300541b880b7208d02f603a80150dda16fc1ce8015229e18240f2838907962ca4155865c816f1f641e540b388f6198a04dc60907920f2c20687d880eb0dbc81e807501363e34058c36f000e3ef41b783712072171c17c9043002a2cbc51e8aef20821a0c0e88ff304da23e204dc36f06e240e404c8ef908fe11ec2338015186a40fc39a903b049e009404d8599100222bc5de869320821b9433d86db0ed202d4147409b86de065c05b4099802a1b5a03ac36f207a00546ef807502663e3404c903b013616fc1c0409b833a0dbc1b8903908ce120c77c903f049e166440188010fa222bc4128bbd0d263cc482087750dca19ec36f800d04ce2a547de409986de00541b890390b720e0417c848315a901d600a80750b720e241b78371207240f403a85b905f20054012827515a901d61b78ddf00ea0eb41b7903d088a10ec0f286010cb101d61b783712072005423d8af91f1a01d41c584d5073e138413a90b7207640fc7f9819d165a091c3fe85871152099c2ec86e7161e410203ac36f06e240e423d80150702015e2d7802508c1010e00a86ec807716b41c2401586de0dc400a9039004a0dbc00a809900ae010c207903f00763a4c64d81bb08be2b348218ff31df2119c1be904104920b34119882b105e229c84e8693177a1b9481d8ac7143e40f2021c01506de015c04c853f00863fcc01283f300ed010e0128043002a0dbc06f84610cf6410413780b11e61010e01280430cf6037c2304043802a0dbc820822d00ae147401d87c71ab6355c04c8275207e010c09780fb036e01d477c8bad049220b43eb80df0f8a03047c682610166033405e407580ae0dbc00a809904ea40fc28a803b05d208dc270903b0dce1b4c070404386de005404c805704ea40fc28a803b0f8e3a4c03a80c705d208dc27083a109c640ec02186e70135031e04c80c701bf015c28a80df013101d61b780150132015c13a903f045a145401d87c71ab6355c7988ef9049201d406080df87e603b2060c3710f8a09844e189c7137e2714213846f146501d604c801506de0e2c174839f074240ec6ef835500e902c61b7826d00eb00347de405b826209bc3a04057804a0dbc00a8f61013209d481f8ef900ae06ec7f9845f08ce016c615904280b7092404c801506de0b3c11988330fa243341fc8e2880af026401280b1002a03042b5803b0f8e14fc04c83f9002a0dbc77c8f6100763a4c714812700ea04344b8805700b6249410d8966818314fc0768b4681630dbc00a809907ea38a422184390b1e165c7b0803b1d263be4093810d12e2249402b805900ea331c4b3409b81362822021c03b12a6250c0a9805b124604544a3403b86de0db400a901701ca010c21c801506de00ec2dc80c106fa11ec24180ed06561abc77c903f0aea06ec7f9824900060dbc77c84671bbe002479880df019e08c44ab80b11285030601280eb0076314c1b780151bbe039485b81391fe60e7c13a87c510e2098477c8ac71af600244a480cf1e6100ee00a836f2076010c21c802501ca00541b7803b082a03b485b8ff304ea118481f867b000641046ef86e701821f144388f8d04c206744e68993056e1be2060c01506de039485b8ff30716030209cc043087210541fb828e81db151430a403b808610e401280e5002a0dbc075854508f6120c3578297207a0dbc81f8acd15fe410401d904281d7005402180e5004a10e422f8567082d039600a80d986de0dc481c409b815a263a021c01506de0dc481c801500860264004809b06de3fcc241903f1df2119c798836f01b209ac0058fbc81b309241b782310006377a04dc0250132026c063c4610b5e0e1a04dc009002a0dbc79880431fe6009404c8441018e0e7c04d904307ee0a3c22f836f0b5213a42b485150d2e3d84230903d059e19ec075904081370bac04d40c786de005404c8025018e09d481f40c7802a0dbc81d838b00863fcc01280c186de000c00584611bbe3ef433d8793208102661b7836d002a405a021c01506de0db480b804307e61a0c6a1802500ed010e0048003004a031c0214077837642dc28a861480870dbc00a8ddf1e623d848ae86831a863be41fc80cf1c52049c0868940802b00940ab820d232e005407281bb216e1444021807708861f6426e802502ae083407281bb0a2242dc34c804307d2465c00a8077088603040228003162e0262060c157041a00948cb801501ca06ec288804300ee000c58b818a80ef01dc0048adf029901161b680c080870fa41b68e8901b203940128157041a465c8ac81bb0a2242dc34c868306e203b44fc898713d2157c0aa832500aa130c49b8443008a1f644d48b1509ba081c4a989fd015a1dec15284a71132212417682fd008625c2076c0d901ca00940ab820d232e45640dd8511216e1a640a7805b0886262c4c187d909ba263c076898d162e08a2076c42709860dbc1b686410b962a0c158839281b303940128157041a465c8ac81bb0a2242dc34c8683002a0fa41b68371136226cc4be89ad0abe130c21380ed00ae24b422187d9162a13744a389b9015a0a942538899112e1f9c39f80d90726003c2e583ab136d03b61b68e8881cb00540ab8025041a43fc8cb83e906da03b407286cd04c604e20a7c05b00b2249a0a4c6430c82284209cc36d1302) (ReplayFast.packedGroup 6 0xd62df90e915dd00ce04e836d06e240643028033006a085c0e880b3008a00542d481cb1032216405d80bd053a078a05dc09d06da0dc480c80bb0dc2197c02280150b52453c82388471afd02f604e837106da406405d86e10066080c3278d7e817702741b880bb0e961d3401a803301660db480c8015235a2be4569848c817700d430f809d06da0dc480c85bf0c0a00cc0598015235a2be43538ace806b02741b880b31c5600d40188315013a0dc41b69019002a0256302885c806300540184035813a0dc401980b322760db46bf9018806702741b880b31c560db480c8045002a26bc04a87350b7200cc4d18035125a062c57d4033813a0db41b89019002a025439a8045135e02cc71580bb125a00cc4b3831122c6094205dc0e52365025600a8045135e02741b880b31c560db480c86050b7e02ec370862f07920c544b38033125a088421f8361012902ee04e836d06e240643028015053a02741b880b31c563e3c0ea809d06e20db480c8059002a01144d780b31c56268c3378223229e08a4496803315fa259a059c09d06da0dc40879018815b18241e280a3881a2d0a04ec0bd008a00541b685a90c0a242c04e90231eb628b4168881910b202cc05180bb135602b42d7845901960f1432f864f07fa0382056c36d013a02f481180150c0a242c7ad82d10176277401289e10146407c0598467008a28b440e8905211e205c453881f0fda1f446a08d3d06e216a477881f51fd206ec08f857f09d2090c26084db057e03dc07a87190d2602944ed855d0a761aec056842d095102ee022836d013a02f481180150c0a242c7ad802504c606ec27482bf0eaa028c341901f0166119c5168817114e3bc42bf84dd017616d459c86db2036093c5de902081c3191c80e40a3817a0054302890b013a02cc1b69023008a3d6c516881d120a207c3f682d1004a12042de847d1de2038471080a3182a100413140e18c0a00542d48b5b162e13a43ec8719087a1cec31540a386da3bc47ad8e21024e028a059c36d204601147ad8a2d103a0b4401285a9216e3fa405986750b7a117427488a081670db48118045145a207484790b71fd2407c0fa8ef0813b0054302890b004a02f413a809d04c6057c0598af904c2160c4de40b3817a0054012827500ae01641058250813b09d485b81bb0416015c02cc43d1afd01562e1848304ea0b8c1c0404b859e08ca01bc5bf0c0a1b8412880370c5d01160598045017a016402a8015186a012c02bc5bf0195012e0598055002a015c1c4403b88fe027401d820b0096111c21f8a7b070900ee23d847f037603f48ca82e30075027628d872903762ab48ca408987060e2421d8536808f091477c404581c20dbc7c680b300aa011400a802504ea3be481f824f01c60224320804704c2270c21d86ec808f0dbc02a802501c602d40598683216e02747de8047163e46fc141404786de02747de8025016642dc23381bb008a015407180b51bbe03847c68275207e3be412780590c6e07940068f31019e209409a87cf008e20044a681c102dd02261b78055004a038c05a8ddf01c23e340598275207e3be41278059008a272c13090b7237e256c0678f31001a0222071c0e106de3e3402a80b304ea40fc77c824f00b2011407189cb04c206ec85b847f08f60a3c0d58567029227ea071c0e106de3e3402a80b304ea40fc77c824f008a190431f80e3138627fc13081bb216e11ec0d540e381c20dbc7c68055016609d481f8ef9049e011431b8cbb082e273c2b381bb04c10386022836f01c207ac0f884311f79038602a801515f202cc61a85c700b202f4065c605159d02ce0598371008a07c40058e94818f18bc31580378626021a018c031126a249401b892a818316e41c240b386e23efc04ec1eb008901d68d08d7e80b3015400a86ed008a01641b78075011307ac7de4075802a015436b844500b201d4139805480eb136c02a804506e20a3c23f81eb1f7d016602a805900b7002c3254059802a015436b836f1df2011431b800b000e0034749841b1bbe0eac7988b1f019e254c02c892280ab0154022836d03e23a2202ac04506da07ac065404586de0db403a901706da01d480e804506da00548a78e8903d2001c7d6404586da00548a78e8903ca009402a805b008a07a47d6404586da0dc480c81bb0a220054304890b229e45646eb8f5b1d1200347928131008a0274493840d09461f644c184df0026250a022c609002a453c1d586590cae103459481ab012e1374112804480b70154012837106da00543049019121602f436680891f5a00341b683711fd20054304901912163d6c05e914f1d123c94098805b078a098c208814b1301016e1b68e891eb63c940988371203213a422c857b00b61d044c5902104ce02bc36f80e3128502261b68015229e07a47444055802a182401283c907960db41b89019017a242c85b86cd1eb6408c8a78e8904c607a47d680b3011201544c0800d0af502ce1b68f5b1d12003456d8a171e4901d603a80b30182005436b8015018e11ec04d40c7818e0382072c43f1afd0386304833d0b7e005488a838481bf162c2c6848c818f16fc3048015229e07941b88483090a121c74a8de1021e38ac03d86a709161b8420890e50316053c49b40c180ea010c04c8371208e120c1bf847b017a00543028acf088a030205ec0150411)) (q (ReplayFast.packedGroup 6 0x18c825808b1c56023c5a58e94811f07a42cf880d100e1b2c58b87bb218641241fe86cf039e340c1218ff501aa3cca045c0991d2a453c209823880c7018c74a914f08260f3c0458b171c55022e3b581d5011d018e6af8d63032e014c0f480990b3e38ac4068807162e192c1a387bb218622941fe90192092018c030816b0d9e17541ba8137042a10dc04581d304964712056c47f015909e61b59044847b09e411e435583aa07340b782bd0486420a0a6c5ff032e05340aa908b21864344133869b1b450d462ff81d507aa1b0a1a2c0ab103d0d0e0f58236867707540cf433783aa0292199c191091d02be13780ae8663199c31642a3849e0a8a196c4a117550cae3418114864f0bec7b4432588d6044a191c4f510a10c7e3408122863b47847b8431b8de6099218cc0e31ed10c5612782b0862302ac47642958cea0a52179c46905e50c26402816081d7099c0754307859a0bfe055871c85fb19f42a1824085db0af450d42eb81562032095c2bd0255004e009871085d3004c45842e580260cc2171c01317ed0b760098786823b004c08e42cf80260f9215fc01314d10ae60098b3c856b004c42542b1802642a2156c01317cd0a9600986608547004c599429b80262d5a14bc01316310a4e0098a4080bf004c02f429180262322145c01311e90a1e00985128507004c352427d8026292213ac013123909a6009879484c3004c3ee42378026224211ac013107d08c600987de8453004c1a24225802620e2110c0131b3908760098be08437004c407420f80262302106c0131175082e00989088413004c383420780261f22101c0130f4507be0098cd683af004c3bb41cf80260e620e5c013233106de0098d9a8357004c210419f8026237a0cdc0130f15063600988b48317004c85c4183802634620b0c01310a5055e00990c682ab004c0f74153802642620a7c0130b55053600987148003004c000414b80262d920a4c013217904e600990ce826b004c0cb85ff196d04ae1219102823f0f3c39a41158b7e069a086c013068502ee0098853100a065418f80ba81fb19dc51740fb83a2168445687a881ef231c7b040f59cc6000c6de40f388ce13a457a40ed98e6059c63b40bb832a02ea075c2430db1039637a86012149038e009839681c307443d440d980260ed2066c46d049e16645a086d510021afc2b140c1894209c4531870f193d02f600982dc8177004c40440b380262402058c01314d502be00985a28157004c85540a5802647aa04ec013176501b60368092813307541b3407d875e3a4a03bd165021101162338362808719ec23183c1159900d600981f1176500ce009909e804b176c14d401f8e9215cc45f40178bf20056856801386da00cc8ad801706de00cc04e8099090640fc2338013208200542df8043071600d40e8801f20762a643738bbd139a237445485d30cbe18c487487a4803f010c04e803306de0e6c00f879b2085007e2d48045003e073c012809d013211fc019836f145a0b347b080771fe5007e01a81d1003e005c1b7803301323be42338015103e1f44053810b009d00d600f801706de00cc04e8099090640fc23380132082011400a85a90396205c86188a702de2ef47c6903b01e600c60ef87a8803f010c012801706de00cc04e8099090640fc77c847f08ce004c82080450b5238a400f81d10396207c40b881d0fa2229c84790cd177a3d8481d8c9b0736410c03b89151fe5007e019836f013a026477c8483207e38a4018875f1f1a010c2df847f002a2bbc5d480350256180c29e82b90162007a018c025002e0dbc019809d01323be42338045002a16a440187ff0fa2427486681cb1ec207440ea8c9b15de3e3200fc0150c5e062c018401786de00cc04e8099090640fc77c82430492093c7f98f8d0d06153411f85c705fd004e0128013013a09d433d8acd08c211ec0d580170db61ee4371401786de00cc04e8acd002619ec230847b08fe0a3c28a8f6115fe410c2b381ab002a3be413a80450e6a1b6c3718d7b04ce005c2ef801f05162b0c7de88c51fe5007e1b780331bbe005479880cf15aa256c4a989610c7a40f200bc0150181004e04e867b08c2004c233836f0066005404e8ef904ea40fc02287350b720e6c6ef81331f1a093c00f81910b321ff4400908b115e060c3498fbd0dca005a00fc66d0bd5004e233859d0846027413a803306de40ec009843b073a377c00f807d0dfe075c1569145164e3e342c1819d132501f61b78033002a027477c8275207e1ae46ad8d57008a005c7de8199186626644d0899d1336203440386eb0ab60a4c3e890c3112616644218f8d0a722a948a2401f871600cc1b7903b0b3a3be481f809d008a06441ae80171f7a30cc406880b0f5e423c00f8f31161e099c1438bad1fe5005e04e867b00660dbc4598ff30dbe0924133828b04623cc2009c03306de40ec233859d002a027477c8275207e19ec02281331f1a093c00b8013032216643fe88012116423c2cf8fbd11663fcc35b86de802700cc1b7801502663e3402280ab0892004c06680a50f9a1f3c84588010b3e0c747de802d800e377a009c03306de00b46ef819d1252265c0098944802f00cc1b7903b08ce40fc35c86e506ba1bfc0cf81d7055a1a4c5938949138e26fc4c989bb11c63fcc2628017032e02bc41a8233063201f204ec03301b1) (ReplayFast.packedGroup 6 0x1cc7fa406386d6018c0298f62814b029417a805300c6029406ac7fb1ec5029602980d5014a1c243fa851f06a603bc07a832f000a036472c40f580a60354052851f0e121fd41a980f507d2388a07ac05301aa02941da80ef8a3e1c243fa835301860fa47f640d580a6029406a87f50a3e1c241a98e950e121fd428f8353076a38aa06ac3730fea147c061870906a60f3c1258e1d15a207548078ee9161a093c1d940a580c6014c06a836b014a399a06ac06300a60dac7068e671eb2075404c8681043a3dbc2fc831c814b0ed47064067a1fe26d425884b50efd014e05287fb02560294029844b021d014e052806700a603bc07a821516963d9a033c0ef00ce3d6c731860b03d200040cd8abd21162b242cf834702123dca033cf571eb6398c340860b0002066c55e908b01aa16ca030c5f903d608741cf8001056a066c10d80b103a60c8446581930f6e46ec0338060814b029407781fd1e962c240398f931f0600240f582371e2d07f605281fd0e12147c3fa83fd073639aa04ec1e9013a20c41cf41fd814a04ae0778f4a814b02941d1812a833306545be412b825603bc001839c814b02943fa83cf02562c240cc8e2f1c4217e41be821280e7147c38482df00e503ae48680eb2255066609580a51612066419b901c833302943fa83cf02562c240ea87e3031611ac84e88211dfd02960778e0b025603bc7ad860b03aa3b3c47b80a508263d9a084c60b072a0d1c7bb40c38a3e1c2430580c3021104ae077812b03320e8c0fe43b583aa02ac0f4880d103e061c0e4822f03dd07f67058e630156207c0ea878903f90666095819907470fa43fa4199825603bc3058e0b1cc63d5c340809917d63d92095c19902560e8c74482311e490e8e1da812b0332221c38483fd0a3e395c1d18e06876b03bc7ad812b033203bc4438f1282570664095870907fa147c30581091cfe386c1d1c1d50745042634082df021215cc39c43a3815607a41cf881f025e23cc0e44109a2560b7c5c481088257066409543a183aa081a095c0ef1cc63d5c78985e514a204aa0ccc0ef03323d6c3fa851f0e120ff4744839b873e04bc48d41fd9cc60e6c7b38099048e3d946c68f68833307f40cc87090fea147c1fe83cf123604bc1cf8df903aa0e7c723846b048a0eca1cfc1e90da2062a1cece0b053636f20ccc0ef033107f600280ef03fa1c2406183fd1b9a39fc70d819500f607a48e08a3b00c107f67ab86811c16398c6de81d5013206547b28abf03f9030e28f912b05be030c084439b83ae382a0fed1e11ecd04ae7058e6302563daa0ccc60b00022af4264846b068e3b42077c44b0332018c07781f704d2207c3e181fc81df06641658063045a0e6c077823287373e24769846b0c1613c21cbc74d222907f62df8f9704b23e4a0ccc0631f06018c7c781fd072e0e6c1cb80631f1206643f58f928333018c7c88063000606621cdc0630c160e7a0ccc1991b810bb60f582ed01390e5e0318f8f00c60e5c3058f93082623dc7694199833208e212acb5304b107f60fe80630c963e220fec0631f1e0e74031860b1f223e0c7358681097a45b40f4839b11c6203440f8bf904ce09046d182bd05b6090c0fe81c91f2e07448cd8f9504aa19ac035439f97f63e221cec063063e3e0a1cdcf831cd63e4c340916d073317e41c143978d0209f204bcd3715ba025a1cac5b521c50e4e871907c870f09b405e4383901a207c1e8435d8c160fa41c3432f8d460b8c6d842f784860d72155c24303ad08e60fb880d18dd03560f4859f0c75023e23582a080c70aac031844b0c160d1c0478b5b07e22d2c285810f04720bdc06a80030246375a17bcffb065e415a11cc60b01ce1a046cc82f70246407411c8dd685ef415c11c8de6811f0d1c155808f00c60e0c1c98395032e0bdc12382cb08110bde17b8e1a872b38b43a18ff6872738c47fd905105961dac400908f0b0608ca1c1c8cf01420bde19b82f687030f3c8a742ab811e018c1558371858a0d1c0e79051026e3a6a155c8cf03ee203430583470c960aac091901b0ff23a22155c63b0ff23a6a095c1d5015607a40f7881f02560722047c169011d03560868001048e2af47f4408f811e0354031416f87d61e041e585b905560e12091c001157903563058c2508960c7c0918b5b07e216d4390810f0c6618ac0e8866701aa0dc41238b6102de09b44028abd20410dc600b8ff881ab41747fd8a7320ad023e0b483710c16309418f812301aa023c33384131501035618f860b184a018c06a8387079e0fa41c08e8920421f047f4438187020e0c23487e2870f199c2da84e523c90e0e82e87c11d350e0670d81d506ff160c0f7437d88d20d1c71842f785ee0df46bf800308260a6c6f2437d8406406a17bc2f7209e080e0ea820285ef182c20982f7068e1842077c24301de160a1b8c36900c50dbe0ca82b486db07dc158880d06cf090c0c2835d84ce368a11cc23902190cbe1658220858b3fdc09b8e7e84f3075410e424ba01a387404c8e828473090c16242158bf207ac1564137832e0ad206acff920b21f0474c408f9ff238bc82c905704da22da045c5190c161aaa031c01700c6022c823808f1d2a477c209860b0b6a16cc3938696811f023c46d88cf20961f047fa408f8b9221fa045c79b00c709e41b59047032e018c46d88cf20963fd41978efa80c7)))) (q (q (q (ReplayFast.packedGroup 6 0x4e20c9c053008a002479841678006373209cc08300a637b40ca836c81f71d84586846b201d020e3cd808281d70be480240cd9e76096479b40838106011402988c70183002406c8f308107033407580450106000c2dc800901f637347728f23032a043406085830d963ff207dc681121a2344121810d04fa3792066c0cd00a6231c81c40eb8162020c07d80eb032a0ac4121824f121a29d480740eb81d63ba207dc31f1ba1033605880cd07ba03ea09bc245021903ee02280531bb23bcc0ca80fb1fd61c3413580091e4d03ee0298dd901d6020a066c8c70162020c07380530e0203346ef8ef91ab6355c0ca846b026e1c12066c053063e373c7738195019903ce6379004819b180c2da8a7521c6401c0669008817b02ac55840838f36014c07b808320720c7c7fa82c104d202f2078c46701e103b600080fa81af1cc445c8736817b180c2da8a75072502ce1a880f30179020e1ee80d70b7202cc02980f701da30a412c8269010503b611680ed06d204e2076c67311aa17cc5f540d787ba014c80b805301ee02cc16585c901ae181c31c8667068e40fc23490bf09d620cc39d881b217618aa06bc221207902ce18f805301ee01140598ff309ee17fc0768c291dca035c7fd40ed800637340768ff881673fcc7f480b30c0e17fc27b8c11089611ac61287608167000c0598dcb01da3fba059c4f702ce3bac6e9846b032a0b8c67a865b03a202ca0b3c5ff09ee2e0c0768a751ba904ae004804481db065411c40bd8bfe2aac431886921861e741aa40b180060112030cde904b23792022c12b01da011402980b101de07a4055880d0b3e02f482980610b7e096482740b180a602c2077c2eb159102c60f482310156203440f8ac902ce17fc59b8ced016204340778f3b000a37a20b3c5b9021300bc82040ed80a603b40844137826e200a076c04500a6059c1d780ed0bfe0b9480d40ed80a601140b383af0bfe07a43cb821d101a20cc07681692041059e05e81670156203456486030b6a1e6c871906682cf02ac419881f101a200c0f488d51656061c0e28167045e072209bc81b11120dec1bc844f026e36820c0c12f102504de2a9852b098610b428140b182ce08bc0c0404583a6014c02280b11d0a065c29482e9029e05546fb881b218605b40b5824303a214b430186730e96291435a83f91cf902ce1e78a45202102c602281d3026e3fda022c1d30162014c02280f72256099c4868243152a07dc05985ff0d0223443b986271d1a058401188050f3a0d546fe40b380a6011407b890d2256099c121827b0166065c184816c816702cc75a40b183a6014c0588e81026e400a058c053008a03dc0f9912b04ce243412180b1152a3a8a058d12b04ce243412182df0d02180c54a90630162234408a878f204e11a40c9906f0ec613b423b4193a256099c4868243152a0bec0758192816302c4835421387a60a7a0e9c8c703a507f68d288b90e9107de022805301ee44ac133882883e7326c28e8335121a44ac16f86ef054e1d3c13241d380a60c7c7f940fb83de0ac442a80fa823f17cc8714045918e01140298e9280c706542cc4045823e018c022411f80a6074c05e404580a601140e981f30cfe02ac08f82c483e73fcc07a903a83a71e6c022406187fe018207dc19101f5064e6f680051e7d04e680281cf20e101160c9804500a63a842ff81d31d060b2c16081391d621b2c75941d3808a014c0c981d31d5a03d605580f483a73a8418f83471d060b04758419380a601140c981f303a617fc0f48297026e40320f9c053008a064c0e985ff0d021e5c1c140f5901a03d20e9c13720c5064e4638603063e309480081cf20c901164638053008a3a4a070c3471d35018e16585ff03d200ca022c05300c6011407040f5832e03d2070c37103ee203405e881f0d020b2205ec1372075020e0e79074808b16d40fb80bd07f2020c02286d6817b02f40c984f7000221a42ff81e91596189410e8297079e03848a04193817a3fcc0e780a4817b02f40008869078613dc34085ff1596067c1e781d1148a1ea41b1905708d2407208fc5ff070502f6340818d216607dc4068803202e07a4176903d01320e2c2d0819102da0bdc0c0409997020292031c0bd1d2a02f4031805301323fd40558833068e41243be83ef021a3ccc0028de0813340e471585bf023e0264822411f91a2411c1ff85f703e60ab41dc811f1bc102f602980bd03061e6471483471c622cd470140bd817a04ae0298109918e3a4a05ec06300a602f207ac18505ee0ac2077c6790c4d02f62df80ef0156020e419860321c641040418ff3099a0292041c68111a20e6481e406380c6014c30180f51c463a2c041903102123fb412382b1017a065c136902d072a40ca084c31f013240b2041d0250ee6020c81740f580c6014c0c18799202e0d1c5e1901e81df17fc13c40a5868e40fa031c053031a1f2c8598063014a03bc71590390c260d1c82440ef89d213dc2358e2906f61d7486683cf207e09148d286030b7a29143a58ff305aa124a052cef909ee3bea031c00110d2018c0528e93108237e2052c0ab103e07a404f8e2b112a40e2031cef91082380a029c36b00c6014c7c7406380c61fec031851f0e121fd41a980a5161203bc029891b028603d406c8e0881eb004c76483431e1503be052805300c6147c38487f506a6) (ReplayFast.packedGroup 6 0x7427e8b6a8097025c18b8d36808f012c7c1800d1e2e011c7cc8e6b038a3e4c1668183211e08cc0578f970c021644438404b8096011c071c1c91ffd012e023804b1d3e0b342fe826b1c8d00a6014804c8097011c025809f953a0052025c1d70096027c02380e31e0a18141f88b1716b616f4427890b09d2144454d815f083e10f40a989070c55038e0eb804b013e011c122860507e2213c4858a9b02be074a04fc04b03ae011c087809f1e0a18145ad85bd02523bec2748f030bfa052204fc24516b613a4183904d013e408a025c04703ae086c02580e30c0a0fc4485831881c7011c0eb810f043618140719049203e1844150404b808e075c10d887106c6012a10dd05f039e3db410d831d2099086e225810f2046181409141d78436075c12780e3038a00347188e2f1c0e16dc55180af1c65086e023821a83af011c00381d6843738d40098f0483af075c82a824f1c59075e0e48e3504ca37aa0d7ca790fa6209a092ca9b002901ae15e8124808f01ac0238f8280d7011c10d82c1008e06bc7f4821b04e6386c0038fe903ae3734114806b054a3fea114ce7f1fe63fe412b8f571ff208a40e587bd0f3a219c14f427383ae3fcc1ea82730fc5075e0eb82c18f363fd20ebcad103ae3fea152c00d1e460884772427388d20d4210dc047035e3fdc00382dc835f011c32580d5918e3fca023c04701aa09ca084c0172079011e1a3804680d7199c64081af06ca01aa023c04701aa231c2e4903f015600344198f310c722fa40844047918e011a0b7c02f0435011e06a903b005a011c15240e1958a17fc17c903881ab0354070860b06d63a5432581231d11035606a834702de0dac7c7416f9f2a05bc7c481d78c16048a0b7cf95015620cc1d18f4b03ea3b4a06ac34702de001c16081d706d641240e780d483af1e6c0eb42c186d61df46f082a52089075e3be81d71c5505be1a3816e851702d43a5834282df001c145860b06d205bc1ae800105820dc455e87fb1eb50dc6305837d203d0b0630580010582091c0eb8abd1c410b066f38f691c620b043fa435d8b920b2c05581cf10660dc464a800d1e7105be305816f06b90da6305864b01560004401836906fb1844264428b851600521b8d05d0c76236a145c5f905161fec1b88f66851717e482b828b1c5d0dc600b81cf20ad0b767f48dcd0a4e067416e818d22ea3b921b6c2571e6d0da66eb901b165a407a1b3c143020107362fc81cc86c7423c2fe815686c317e42fe907e820f143c16b810686ab030c7814351868e3fea1a2c5ff0bf240a21a1c0950cde1b8219cc34701e90cde00b8f92849f0b342fe824e866b415488b8dea865f17f419d424f83aa093a0e6c5fd202506060e685ea824b12840928181147109c61388b9884e7231c7c6422d80aa35fc139803700b2107a0fec6030cfe30ac23181fd04590c8657a911103750c7628d8b5a86131fd428f891a85ef18148f142f580f62e3c0cd4161922e0582059c345008101561f480b300a90bb600a8f8d1efa014c2fe8f98816f0fa42df80b5016e0e22175c67d0229015602a8d7e811316941c2403b87d600ec0448a7c85d31dfc1e442e59afe2b4c2d3852085c7030432542c98a362a3a162cf0f068e3c42160c3cf055b07540a542a784de2e62151ce4f068e394214fca5f07fe07c441d8a1e82930b340a4428b848e075a0a4c1570f320524698828a85272e4411942798bfa41da135c24503a509960ea80ab10062daa092c8fd0305041e092810684bb17f4590424f983e0582125c2471fbd08e61188014846f086419c8696846317fc2fe900a845f17fc2fe9078845b0edc3a680d6843b17fc10e422188e20a8a10ec5fd0bf241ca10dcc9b0a3a07f210ac2d1143d074e119908f02ad07363ad85e8839317f400a41c5859a00d20dbc2d10065064e406881f11b105960db8165046905b60bd8b2502f9059e1c38ca302cb090c537414f843a2f5c15a413f876204fa0a6c913029d04fe2fd8aa682730f3c1ea863103b6126a09ac833103e0b340e6823303a204fa095c7b1031903ee0bf874681a7171c06940b788f602da041c58b010503d61b980fa80af0fa402b403787d200da061c24f09e503062df8360817718145a2409587d20252036c43f00d902ce1f385e280d7180c03540b18a8a0972050cac114cd01ce03980c28037059400d40838a122bd42a4815080c70b4427d404581560a4a00dc08300a6018c463801b008a3c1c09c826b0e1a06540e4406380a6018c05088c702563b1a050c0a100c6064a050c01b032e1c1440285ff02c1018e06c801b80c6006c05d804500a63fcc0b38197015604d4152880d1ff2160c64f8c091ff9018e07a801b81063fdc05d80b1008a020c029903b00361a040bf827d031a430c00180a1077a3bf46f1806320a102860608ef50d42166431d401b8d0202cc13e818d01560284861880d00063bf40a6863b049e0e9400d8de2829b07141b3816c816302c404190448177074c0a680bb03ee011205dc0f50bfe19fc0418045000602ec6f1414d81623fd40e980b10106053482241f780123c8a0e9c05303a603d47f941d380a6020c81d40c191a240d2058c8c70162011402980c081330e440c690b3013107260018dec8163231c05880531fe502c607a88c7016107164688a6c814302840d38e3a8273002479f40b18162)) (q (ReplayFast.packedGroup 6 0x478479c8f251e6a09dc2388ec4808300fc0238017006a003434180411e4a011479885ff109e478479c8f3505ba0552022c00d1e761a0c01d8f3d0bfa0bc48f08f3502aa0dd41624041808e005c1958034807f011c00b8035007e01040228a2b050a08ec121813d057a009454e8232804b0a1409e823b0bba28ac341814905c20b9c35481fb15ce1b74012848e808b213c82e80071bd208847814041802e011c01a8045007e01042ff8050808b011c00b8035007e0112020c68300821c040438683029201d2022c683022a4082020c683008a08ec0204045a08200ec830403f918e011c00b8035007e01e40228a9d1925025e1548500808b1a0c0a482e1008a3db42fe87f123c23d940aa837505f501163048045031a1a0c12791e120aa030c7824079808e005c01a868300f205240434079808e005c01a803f0d0601e4043c115202d01e6341807580ea04547ad40758c121a0c020804585a2098427486aa80830454811403f83e61ae401d80f7007e0be42ff868301560cec0cf881f09360104133854d027a090c15e82b102a204ea020c1d1031634e400088690bfe04c4105811d092a07040dd805d09d201e414183bb02162aa201fc6b900760be43418115202e063431c884f207e030c77c403b85f2003428c8321163a1d940a04035806a0ec41144035808e005c01d803f008200d403a82ab01fe28ac142800705fa090c6dd86e50f4e0bdc79a4041807e00ec0238017008a01048208a2b0bba0a1400382fd0486377c37282b30f4e0c6c81d4041808a00fc00b804705922a6c341804100a328ac142824304e604f2020d05900823daa022c03f0076011c00b8051207a011482140518d7202a43418a9b00a2146c57a8b1d01e20f1a028c05120b63d9c05982d103aa1c2c130405183e201047b681ab065e0ff458b8e0a80830cec028403f808e00fc00b403b808200d401d800d1e4900ee00b80470076003479b83a11c0d01060238017007e04241648a9b00823d6c7b3803b03e20a1c70540418156207c04381d5040e010482d408780a2407401d8e2e80a302ac40f8209042a0ff458b8e34807f022c0844017802e00fc81c85ff060100fe01f805104d500fe028803f002e011c04b82c7054a021c05281251d820bcc07e8ebc824b011c01f801700a2025c16382a5010e02940ab8e9e814b0a9475488d301fa3a9a043c0511d3a00fc00b8051012e021c16383231d3d021e0438ea8812f014402380970476049474e409780a2005c023827b012e014474e801700a209ec01f84a10e02014416187910545021e09f82c31c910146023803f010e014405285ff054a0004445906109ea464c78140a580a2021c01f8017008e02940ce800d04762a341b680f6833b011c01f808700a20aac052c7010bfe000444588e3012e0d1c6b9818d20ba11a458187e3093e12641aa8212812f0a14593828b21d90146043803f002e011c02890410cfa2a7414f904080a300d4028823b2081014634080011116215447180a508d22e04581805106f6368424f8499085a14ac6ab8ac5108a0cec3c14087807e005c023819d062e0bbc54e80350436003479e84f5000e36ec07e8f390e0644e42f88289079e381c79a86010f52199c2da81e10c561d4c043854f012d086e00686b904350bbe2508a3905de11ac77c84f51e090c5e01f8017001a04941d78f30824b011c0ce803f0002222c09288d0860f12842f288bd0305067600b819d007d0c06649803e833b2b146494035801a3cc200bc017006a00fc023819d05d70724826419d91a2063443f80fd2092030c77d4017806a005c8234035833a00d401f82eb008d0bee0038dbc85e303f479c42eb86520baa14fc285053d0bae3048123049d067601a803f008e00340ce818d063e03f479a8f3905bb030c762419d91a2000444581250476063418f80fd20a60d5482e41258fe632b201ac03f008e049401a8e99050a19f412082bd164e090c2fc8232806b00d454d82a4806b0a1433e8241057a2c9c12180070c16236c01a8123056218ec0ce8de48557003479d41258556049203ac075001a3cda03ac1f1040e07540068f3d00ea381a155c03f0556003400b8f36858b001c6dd42ab85560b0600b905885570004445870105f632b400b846b05890a96142867d053f0bc4120828b848609ce15e823282e709ec00a403f808e00fc744827305d6011c1398e9500e23a7c0b98e931d3a055e2fe81570f320cb4135417380e23a7c2fe8e9d02ae1e6413584a102e6114a139c0171d3109ae0068e5684cb0bac023423380660ac40f28332807f00fc11982578392408a127c0fd20bd08ce325809e8437227c0e4906114723cf203ac301035500fe023821b007e01c44639016807f086c01f807484532b1400a403f807e011a10dc047043608ec006807100e63d6c80c8f252042128451c820b09d2099c5ad8da30556388210dc0150bf2192c80e41d7802a074e2ff85fd1f3502d62ff85f91c71015e05a8056827f04fc55385f51d4907162fe8eee815b07247f84075868a005202bc0570a422b4c1f48b0b0fb202b202bca1500aa148456983e906862c2c2a3875300ae0d6403a416f816a148456983e906860a2c1cb8b0a82a716f4427816e82a306442c441498e520b8200fc5bd0ce6147c38482e1005e007a057c5fd1be5025e2c58150803b) (ReplayFast.packedGroup 6 0x21a04bcf6b04b23d9a043c061010e02ac4068183211e083c06c801501760014066408780c203640e480051e79020e0d98a4b220e097c159811080c3020c6e685c1010e020c04b8dd7014e377c1d18dbd041e09a403040a782ca17fc0a780a71b75021e0418097010e05946f58dbb041a029e0048dac810f377416682251b7208340048daa8107170406a80cb010e020c50a809d8182029a041c083019602ac0c9809d118e03aa04ec083013a39fc0a785ff1fe5027604180cb1dca02ac0c98ff500f209c40fb40878106025c7f4408381aa032c04b8083010e027450a80a787d22b4c2908389091a037c2cb910d0e9a0eb454f80db0dc1027604b80d50196020c0438a150181021e043809701aa032c04180ab101a064c0b388c720820964752811f029d021e04b80d50196020c00480ab02ca20340c98167118e3d0412c8f4281070384074860b0106407c07f82491c8a03bc8718ef681070dac384851f203e0ff40418e0101f63912041c0ab101a092417f82bd014e3a2c041809d010d03a6778860b01d2407c12480ff85fe0e1c16590e31eb903a6584851f203e0924055823505fe0af452b81931e55038607080ab1066407c77881f51eb6180c80f824905fe0af405390190cfe32fc28e8c9b0e6e1d341db40a784920e1c0cd87b7031a1f2c055861b08da13a434580a70326042c082812f01d207a451482b481d33a4423b8e8e81c302ac41980d90326041c00480e901c203fa083c8c71de503a605588330002222c0048abb1e5a03fc7958f29089e0d2c5d640cb812e032c07480e3015903a611c80cb820e032c07480e3043903a60558165029e064c09a80e88197041c06a809f00b30fa456980250a420e241d680590195041e04b825681ff3cbc7968a1d1d8500ae6bd8ac700560442074cf4900123aea06ac34701fe0ef407f80d50156064c7fc860101d23ffc7fa8ee51ffa17f4138814f1e46002473f40ff868e035404b80ac81ab0d1c06a40e38c0a0fa414e40e1965e3caa06ac1c9002a02ac2ff880d106602ec54d90431546418204bc5c1012e373407180971b660354305836b1bc200542fc80611bca03bc5508dac81ab231c6ef409781c6025c06a860b015600040e58ff905f23fd419c84c8812f038c07080ff110e381c04b8e2f0bf207ac14b8e0b0e121fd41848439028e050c20f409781fe0dac04b8e2a81ff231c71440e181c6038407f8887012e041c46d82c0820f02ac419880d04d209b40778387194643240c3824303220af40f581771e6e3d9c74c81dd22cd025e0558833101a096404b801501763c0c4329052812f0964000888b0c1636343088da109d2477c55e809720b903fe055837301b2072c07f8f37208e43fc28c84b703f903fe05588ab04b220cc4068efb209609b44088bad05f241146c6904881c303844638ef881c303840c687cb00022154445870108d6464c22781590aa600542ff80d90ef20de46ad83d707b20e3c25582690a050386070801481c7038c04f40f18bfa25d2071c0f101c503ee0f482f481e303ec0cd80ab211620cc07880150bfa02ec83040fb85d6000407b846b002a17cc26440f783923c12078c0150be645fa061c2cf08e21e1205dc26d2192071c0c340b7882608da059c2cb05fd02a6304917e814b17f481140919cae083479e406981222c5c034914680fb01f47f440a18b421d6c088409781de3a6a048c0a1162e451c8a58b5a811719e4589408784b240ba041d03315923a2a03ece8920421f047ad40799ff209647fe40758b8e0fe40ef8081223a43a40ae81bc80631bd41fc803080e30d6c3914063829e39fa028c357020d011e00780fa808b141c21440418c0a02da01fc5ff04f100ee0488016806f002c00b4035918e005c17640338822199c2da860902221684270859b0efe150405d40258cce00da011c4dd158d005e00b8337004600941328044804b005c19b80470656008e00b8e6b002e00d4012802300a100960128017008e0cdc054803f1e96231c7c6860900763e642fe82d1006500fe341814903e6027a019c1b704c20794274803e804b005c735800d002e3c5c7c48017066e011c11d8023002e00cc7c780251f323d2c0318f8c8067011c142800d0cfa008c00b824105b23e3c04180251f1a08ec7cc85fd050a19f412082bd000e37043f7803303ca123c04b81a71812096c5a48753044e04e441b4023802e011c0118e6b066e00d47c4823b050a19f40038b2704821fbc6e082bd1f3213e42fe8f4b031a00cc16c87ab03ca123c0c882af04b6063c7c888151da5008e01180171cd5008e00b8f970896010400b81d7008201140118017008e01c4003800d00ea3c6478a8db70bfe23443a28773029a11a478e4075a256099c16f86070d020c1a038c041002e001c0068f1701ee12840384041802e01040238017001a2dfc0398f4b1e2e001c038cdc1057e3b4a022c04500a3005c7c74045802e3e5c0118017008e192c03881d3006a3e641918f8c808307247cc4035801a3c5a011c337002f005c01a804100fa3a2200bc075008e005c34182e1006a01040288e891d3e03f4011804480eb00d40288491002901461b580168083011c00b832b006a05cc0238041002d01161978df88083022c116403f83762c6c1904035808e005c3418035001a00fc0208a2b000e090c6dd884f022a))) (q (q (ReplayFast.packedGroup 6 0x66010825d000e02142e0817903620b5c0c8817d000617cc02b80ad069a1d3c186805106620d9c08080450402015409789110032034401c40ad8b82030403840518b8217cc028874f15e218cc33683fa815317fc53240858042097444d8911000e000c04285ff1f9a3ebc03c860e810b000c010825d0b82003c2f98627010a1a040b680e104be06f488340a78bfe40ea00cc003016a09ec03d80190f5a426a044c5ff1f49001e00381a5011217fc0108fbc8113022400387f5079e002415781bf034a17040108003223a074470a814b1ce902462fe8fba811f17f47ed4089800e069403bc02100db17f47e440538bf217f47f240078042020400380e3001a17e42fe8fc90006003c2f9836b0a3e1c243fa830923520ff41f6812f0286051c036828f01ba004473c805f1c310046001800f00660d1c1d483e115c6004451a8b76800f0084006825d00420204006829900a60024003812f00aa00e448880c51935015e2ff8eda8073000c2ff8d151a22385c76d807b0bf23f3c000819b031a017c42a87b70f620ff402e82190386079c0f68fcd029600e42128119022e212443a832507b501562ff8e76800f02040068009004217041ab85f300ee0af416f80550216458c096854f225a44a43158633068e32fc57c81d115c6015c15d86670006000400383af10aa044c7e64057800609ec05a807b00ad0156040835700ee040c39687f680a70d7c1a79122808317cc04740298042014a003c0a71f4100160ba8b948007001c010800500a6006c2ff80031b8500961888a428007006c0108002802717cc1b0811b039900162fe8005153a004c01280291bba01546fa40298bfa17cc0208823206d009600980050be600944118360804b001c0028a9d0186004c2fe85f3004a11e431d80ad01520b8414a8683202a3afc0779080804b030c5a5914f23be02241e7851b0bfa11e471e8f7503aa00a47864013953a0014003801301862a6c2fe80250b6a0b8434180ed048e3ffa044c5b50152477c28880b6804b17f423c80ac80271a1c54e80050bfa001c0108013015e37146ee8db5004a039418a40138bfa01048114005953a001c01080ff000a000e0018034800b17f40028003014a0fa4087873500263adc1018dfe802702ac40685fd03d2167c0564005800a17f400980fd209a17cc0008abd20bd004e2f98a5b011e2482002c013039a03640028a7e802700842fe80890026024406f824501d902462fe81c501b2001476640899f3a00d40748ed4802717f47ff80d90bfa02240098e3d05723812009c20300263c32044cb4b000a0242016c2450179001e0448037005a038c044800701f603fa083c5c1000e0b840d485a1022244f4270875b074e1b24206869681f7022400380fb1b9a02240168b3b0be6041c07b85c100d2001c47582f90e020ec46308c651bd236a46f38de11bae378c373846902120a3419f829322360f641eb8497093a0b2c2814109849236ca083c089000e17e46f240fb81f6022400380ff8bfa37aa057c5f9015d03ee2e088cf005b17fc01640f794b219e407b402d805a022207bca59035219cc088913d014102262ff80891f7901e6234807881eb3eb41d18f4c811303ac04485fd0be63f241a380f382463f12074c5f3154102267d680e90be616fc1f4914f011103ae2fe8fc906d63efa074c5f901d203ac0798fb481d717e407585ff1f9e17f47f283e90e6a05ba079c5f90bfa3f940758fd700ea17fc7e785f3054101d6234807481d717e42ff8fcf0bfa0dac7f240e98bf23722072c197032a37c206fc5fd1ffd030e01085ff0bfa3e340298f9881772a7400d8f8c815b00847c8801b20a9029e7db8fb91dae3ecc3738249052502367d18f4d1f5a3f047e38fc51db2385412481ae810f0f2c8a483c88107133c1e54079868e3f4203ac3471fc101967e283471f91018e20981f90cb101867138e010d1e3892024c10d068209d2010c02100d2012202bca370315008602488c700ea3fcc0df824300420d1c8218a9d02c1013e15a8e9e809301241a38020809300842e280ba806318443f140298256428a010c075004201a404380610b8200a47fc85f9014d00a603a802100d2021c03080290b8202ec31b8083006203d47fd8ff700f21b9c0018e7f00020ad4471819118ce1a4a018c07505c63fa2014c02100d201d40438ee5005200840348075010e170403a820f1ff100a603a85c1004201a403080870106015c014889b00ea17040108069010e3fec7ff85fd01860e04031402980ea226c056402181be231c014803103be01d40df8c9701020abc12f830d004201fa018c1bf00ea0204157825f061e0c0c1868191192e090c0ef817f011a01240278c5d079e019401840b381663d82032c0b300ca3d82018c5c100ea3b9c8038feb08e2030c1bd8a91109a18b4845866701e500a606f817f0102077c01883f903122a1c014402180420122070c35f192e05b206fc075118e021c7f940bb80ea02ea066c00110aa0ddc822407594ba01d2065c2530479027e16d827f21d901d607b81c9019a032c0e48075013e18240008b552045036e3028bb681ab464c3df901e819b02ac82d81930b5e09f202cc5c700b101d603a82ea8197038c04f40c1828a01da03ac68305a60052018c0e5006201d205dc061010e3ffc2fe80a7829e000c73f40878b82) (ReplayFast.packedGroup 6 0x3e9a022c013008e01147d14047800a004c78f40458bf2008c01c85c10026019422585f90046004c0228f511fc60a0402a8fb8808b004c05c8f4c80872c0464a40418596093201cc013000a3c7c7d18f7d0bf202ac7e18833006a3d3416581cf192a3f146048fc6806b004c2fe80451f9100b600985fd1ea5008e0098089000a004c790825d0006008c2e0802d1f962cec7e982a700ad00b600980a905f20972011c0130059006e0028f2720560a447f540138186006c0158013018500862ff82ec8027001400d8a970046006c0338021006a000c0678195003619442fe824f0025008601080358de2000a011c0230042000c0ca8048804704dc00140218036037a00ed03910ca40ea006c0bb15690016006801d0bfe00147de401d803a0014010801b0bfe3e3200ec0051539002601b825c800f17cc222843b23cd0016004804d00960f8c01187d9000e001432584b1003a362c02090b7009d0076003804d0046012c1f883e30fb212c40028003001e192c00e83a9169a010426f847d001a02440108047006a06e4039803915d1008e003804d0c96010400285f300861aac027401d80960fb4026801d000a001c2f9882300a20f3405184b108be02c40114051944e0142025c04d003a00142f983cb009616d43338823018d012e001800f000a0104003801d009a192c04d84b10be60f24037800d012200840dc83a9006a06541e58505081a012c0498073216e2ba423e803984ce061401c880721860754030407384c61b34518406f809a007404d80070c9601040028b150d0619ec027c00d00fa0242026c005000e17cc0378083067a1b5c026801700820014048804d006a0014027406f809a00d400b8041000a0fa40278090809b0104002802101c600340484041803a01348a7800500de00340208021009e00d2020c08f008217f4770406f801a0074026914f00de17cc1e58505079210340018007001e012a037c04d003a00148a7806f08960084075404d879e007400280070be60134033800102b61f8c42a838b08ce00a456385a11b160adc41186fb17e2163422f8a27046d01be01a8017000617f471a829b1f91019e2fe904c80a317cc2da8697042215a4292917f0edd01360028041005717f478240298006003c2fe8334803b2a6c002c00d000900662fc9046800b00a40028074802317cc2fc8018800b007401480070006003c2f9806700a21ea48a783c9079612ec03f80a30c4e16cc06d83a9006a06e403b80050056185c38f865700de0134008402b8052019c8a785f3079612ec00383c900fe028c001800f0f52189c1d480db006a00140dc8631035a0eac008c02b002100162f985b30c4e1ea41a380070006003c12a80730c6206b41d5849b03aa2b8c093800480e71c9411f824102e20202028c073000e0fa400e8067068e0142015c003001e00ac0148007068e02fc06e808b011901ce1f8801d00ce01dc10283470006003c2f98681013e0c7c4688255001201cc1d481b90c322d3403c83cd0cb203e428b81ff0e561dfc1af82410df2020605f80c909cd01e603388d10c32188c04f868107da00a42f983bf01461cdc39882d50ca608ac12d80dd002101ce2e088d100e501de03b8d7f00ee17cc1e4801d00ce0d1c03b88fb0a16122426d84dd158e13a42338029079e000c0078fad19ea033203bc01d00ce000c0148467000e003c2f980790b5e01fc040874d0146136c26e8ac705ca01dc1e540818be6025403b863280ff16bc2f98aeb14e101e600e8067068e189c1f04077879e1f8c7d640678be6146433f80671856118c1a98411081a10740b1863080eb17e47e140638bf23f5a02ac5bf0006003c614809c806717e47da401d86d600cc0ec821f042e088c0ed81d1003a094437087210c4d00762fc8037005217cc02a801d00323ed200ec35f006e00a42f980630dfa0d1c01a80a11f5a000c70a8fc1003a39d202ac03700523efa019c36b005200cc0348b5b021e00dc27483471f7e2b8c22840338066015400680738be623ac00380e300a1019612c8fc280ab1a0404f80cb06b501460148ae30e0217cc7d68051099220d47a68fa300ca07d476c40519e9e3e9c76e857d1fb100ce0f1830506260c2c1ab834d03a2000c0079083006e06d40288009006a145c01b81d1000617cc0f780ab100605ac5b5803300aa16d40b487e10e6619cc0c086210cda021a02ac003001e17e45594033806e00a40018033068e092c2bc40518be623ec8d280270e6e15cc3b8841306fe00d2019c5f30b6a199c2d085e90066138417440398332000a003c5ff0072001c028803700aa00b67bf802d00ad015600380730036015201cc0070006002401b803500e600a41d187f50ff60f3c1a380391ce60ab47094073800e002401a80370bfa3f24027c003032a17f4027405180a2001c0048017000600d403885fd1f920dbc74f4071805201cc01b8fa280a3001c0288055801200d2028c00700a22a7400d800700062d44340890d03e6090c48886270bfe3ebc03c8277063e3f32028c23100a2006c01b808880a317fc7c24007801a001c03b8021008b039c1a380f500730dac2f980f31f7d006603a82a0800f001c2e080210006003c12e80850032077c0df808103620b5c01c812100e2027c1a3825e80730d9c03f4019810a008412e8007003207640ee82d70159)) (q (ReplayFast.packedGroup 5 0x14009800300162854087838d0156200c01085f923820c7c2c9400b80260024005836b00c5002e009803300220022002c00d005617040048007119e001454b8a9b0be6001c00485c1002e2e8c0058003001e03f402c81070006060c3cc80d50032309c227846b0bfa40da00cc4a1089a40843079052802f002c22585c10012001c009800500a6060c01e8799006a2c1c07e802d184e45a47f3400b9536001c00485c105c21a0c0334009800e002c00480170052060c3cc821d0b8217cc51e80fd17461a0c01f822f18b6295200bc00b01e1002600580130011002e006803700150036003868105a5002e00685c1000e1a0400981a70151001e00c8a9d00323fcc00c80170166006401280230486002c5d48031000e18846408ac48017006401285c1003e008c01785f30032009407b80390b82000c0be80310ece32040fd86690c3e1a140058027057a006c00e8ef88017008c00c85670016106201ccb3b004900c62e0817b02fa07740d1402f958a006600b8023003200dc07185c1000a17e40178f13012e3d6c44d8347064e3d8a017c00b0bf2038c2e080050be600bc79b8f2505f200041a38f33157a3ce2017c069006239fc0178e1a806317e459d82cb00620a04021905900924082018cb3b0b8202ac4198c9520b20be48254019802e008c2fe8018805f066c3db8131000617cc03d805f00ba0ff40e181c70296294c1304019800a00dc03485c104c6000c2f9815f15362a5c71a8f6d001600ec74f819b00f604c43db8a2500be01740d08348802f005c0128019153900a60028918804b00dc01140198032005c01180030be6009456280f7202e40e404c80a6804b170400b801f85f22b1200cc01700460014001800f0be616fc00c8a9d0f3619fc64d82f9005e147465f81530a0e134c06b84bf006e1d3c2c785710dea04b41d68105026618a40694019802e2a7400b9039004616fc0178017006e00142f98347158a03dc7988ff3207e2adc053826f09420092003c023006e2a74562813315f2136c2df8003001e17cc08a80f7000e0eb200bc02300b6008c01c800500322a5c052800110aa45b44198a9b0016005c2e085f30bfa007c427812900ce4184137806b1929007e54d800b0bfa029400b85f3020e417c0148123079e242c033401986d600dc59d87f5079e007c0028003003240647929021054e3bc200cc0370006003c01880cd020e006201cc00501be0dac3fa801f00e20f3c59d8f231fea3fa47fd88ff1ff9008e0118035002617f47e485f9004600e42e08013000a01140238f1f0bf2004c7e185c1002609640558f4d00823f1a024ca1500a9011e0098fab05f2) (q (ReplayFast.packedGroup 1 0x4c34091e105da000c7e08fad1f8a0e4400180ab1006000446183df0c1d002e0028037002601b2004c0050026002401b80528013001401b80070012) (ReplayFast.packedGroup 0 0x150bfe001c005800911a216f42df8005006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31870 : (runProg 6 (evenMask 217) (s31870,get4 s31870 0) p31870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h57 h67 h74 h85 h99 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31870 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3493,Z7705,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R Z1196 u85 85),Z4651,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1997,Z5724,Z1997,Z1997⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6907 u74 74),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z366,Z3688,Z7852,Z366⟩,⟨Z1399,Z5007,Z1399,Z1399⟩,⟨Z2168,(R Z6036 u74 74),Z2168,Z2168⟩,⟨(R u113 Z2937 113),Z7120,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3868,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5203,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨Z3105,(R (R (R Z7262 u35 35) u74 74) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4211,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1759 u97 97),Z5400,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2462 48),Z6614,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7497,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3525,(R (R Z7739 u35 35) u99 99),(R u67 Z173 67)⟩,⟨(R u96 Z1241 96),Z4763,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2029 u99 99),Z5785,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u118 Z2776 118),(R (R Z6992 u35 35) u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3756,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5068,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,(R Z6102 u74 74),Z2205,Z2205⟩,⟨Z2985,Z7145,Z2985,Z2985⟩⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,⟨(R u32 Z1578 32),Z5240,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨Z3137,Z7324,Z3137,Z3137⟩⟩,⟨⟨Z1015,Z4303,Z1015,Z1015⟩,⟨Z1859,Z5524,Z1859,Z1859⟩,⟨(R u112 Z2483 112),Z6704,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3333,Z7578,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z287,Z3616,(R (R Z7774 u35 35) u99 99),Z287⟩,⟨(R (R Z1306 u73 73) u81 81),Z4820,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z5868,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2797,(R Z7040 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z548,Z3799,Z548,Z548⟩,⟨(R u21 Z1474 21),Z5120,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2242,(R Z6182 u74 74),Z2242,Z2242⟩,⟨Z3018,Z7172,Z3018,Z3018⟩⟩,⟨⟨Z749,Z4051,Z749,Z749⟩,⟨(R u32 Z1632 32),Z5265,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R (R Z6535 u35 35) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3179 u54 54),Z7373,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u21 Z1044 21),Z4435,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1905,Z5592,Z1905,Z1905⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6797 u35 35) u99 99),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3393,(R (R Z7599 u35 35) u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3660,(R (R Z7796 u35 35) u99 99),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1357 u74 74),Z4916,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z5993 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2864 u54 54),Z7067,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z614 u74 74),Z3848,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1513 u85 85),Z5158,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2285 112),Z6280,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3050 u115 115),(R Z7226 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4119,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5312,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R (R Z6574 u35 35) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3236,(R (R Z7453 u35 35) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R u118 Z1141 118),Z4531,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1950 u54 54),Z5649,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,(R (R Z6849 u35 35) u99 99),Z2672,Z2672⟩,⟨Z3434,Z7627,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3500,Z7710,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1209 32),Z4683,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2002 u35 35),Z5744,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2719 113),Z6925,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z378,Z3704,Z378,Z378⟩,⟨Z1404,Z5030,Z1404,Z1404⟩,⟨Z2183,Z6058,Z2183,Z2183⟩,⟨Z2958,(R (R Z7128 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3873,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5217,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2328,Z6396,Z2328,Z2328⟩,⟨Z3113,(R Z7271 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z967,Z4227,Z967,Z967⟩,⟨(R (R Z1763 u66 66) u97 97),Z5416,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),Z6638,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,(R (R Z7522 u35 35) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z186,Z3540,Z7744,Z186⟩,⟨(R u96 Z1247 96),Z4775,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2038 48),Z5813,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2780 118),(R (R Z7001 u35 35) u99 99),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,⟨(R u96 Z1444 96),Z5072,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,Z6130,Z2212,Z2212⟩,⟨Z2991,Z7150,Z2991,Z2991⟩⟩,⟨⟨(R Z720 u74 74),Z3987,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1582 32),Z5246,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z6496,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3146,Z7355,Z3146,Z3146⟩⟩,⟨⟨Z1019,Z4339,Z1019,Z1019⟩,⟨(R Z1867 u99 99),Z5543,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2500 49),(R (R Z6722 u35 35) u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3620,(R (R Z7779 u35 35) u99 99),(R (R Z294 u66 66) u69 69)⟩,⟨Z1317,Z4852,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z5879,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2813 u51 51),(R Z7045 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u67 Z558 67),Z3823,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1482,Z5133,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R Z6194 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3026,(R Z7181 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z771,Z4071,Z771,Z771⟩,⟨(R u32 Z1640 32),Z5272,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2387 112),Z6544,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3184 u54 54),Z7394,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4451,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5601,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2628,Z6814,Z2628,Z2628⟩,⟨Z3399,(R (R Z7604 u35 35) u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3670,Z7802,(R u67 Z333 67)⟩,⟨Z1373,Z4932,Z1373,Z1373⟩,⟨Z2144,Z6004,Z2144,Z2144⟩,⟨(R u118 Z2869 118),Z7076,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z621,Z3853,Z621,Z621⟩,⟨(R Z1517 u85 85),Z5173,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨Z3055,(R Z7241 u74 74),Z3055,Z3055⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4139,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5338,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R (R Z6580 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3254,(R (R Z7458 u35 35) u99 99),Z3254,Z3254⟩⟩,⟨⟨(R u21 Z1160 21),Z4559,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u118 Z1956 118),Z5671,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2676 u115 115),(R (R Z6854 u35 35) u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3445,(R (R Z7688 u35 35) u99 99),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3510,Z7727,Z158⟩,⟨(R u32 Z1218 32),Z4719,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2017,Z5748,Z2017,Z2017⟩,⟨(R u118 Z2768 118),Z6953,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z400,Z3715,Z400,Z400⟩,⟨Z1409,Z5059,Z1409,Z1409⟩,⟨(R Z2187 u74 74),(R (R Z6067 u35 35) u99 99),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7135,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z678,Z3877,Z678,Z678⟩,⟨(R u96 Z1559 96),Z5225,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z6417,Z2332,Z2332⟩,⟨Z3120,(R Z7289 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z989,Z4251,Z989,Z989⟩,⟨Z1834,Z5453,Z1834,Z1834⟩,⟨(R u112 Z2475 112),Z6660,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,(R (R Z7533 u35 35) u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z261,Z3559,Z7751,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4788,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5840,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2784 118),(R (R Z7006 u35 35) u99 99),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z531,Z3765,Z531,Z531⟩,⟨(R u96 Z1451 96),Z5091,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,Z6142,Z2219,Z2219⟩,⟨Z2995,Z7155,Z2995,Z2995⟩⟩,⟨⟨Z735,Z4007,Z735,Z735⟩,⟨(R u96 Z1602 96),Z5257,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),Z6512,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3152,(R (R Z7362 u35 35) u99 99),Z3152,Z3152⟩⟩,⟨⟨Z1028,Z4391,Z1028,Z1028⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R u113 Z2515 113),Z6741,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z7590,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3637,(R (R Z7784 u35 35) u99 99),(R Z299 u66 66)⟩,⟨Z1333,Z4863,Z1333,Z1333⟩,⟨(R (R Z2108 u9 9) u57 57),Z5954,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2827,(R Z7052 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z579,Z3828,Z579,Z579⟩,⟨(R u21 Z1486 21),Z5140,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2266,(R Z6210 u74 74),Z2266,Z2266⟩,⟨Z3032,(R Z7199 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z775,Z4087,Z775,Z775⟩,⟨(R u96 Z1645 96),Z5297,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,Z6560,Z2401,Z2401⟩,⟨(R u118 Z3202 118),Z7421,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z1095,Z4471,Z1095,Z1095⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨Z2648,Z6832,Z2648,Z2648⟩,⟨Z3418,Z7609,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3675,Z7812,(R u67 Z343 67)⟩,⟨Z1380,Z4979,Z1380,Z1380⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7092,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3858,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5183,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2310,Z6338,Z2310,Z2310⟩,⟨Z3078,(R (R (R Z7248 u35 35) u74 74) u99 99),Z3078,Z3078⟩⟩,⟨⟨Z920,Z4159,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5362,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2434 112),(R (R Z6592 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3261,Z7470,Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1164 21),Z4579,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u118 Z1960 118),Z5692,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2680,Z6873,Z2680,Z2680⟩,⟨Z3454,Z7696,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3519,(R (R Z7734 u35 35) u99 99),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z4745,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2025 u99 99),Z5760,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2772 118),Z6967,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z405,Z3724,Z405,Z405⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2193,Z6090,Z2193,Z2193⟩,⟨Z2978,(R (R Z7141 u35 35) u99 99),Z2978,Z2978⟩⟩,⟨⟨Z689,Z3881,Z689,Z689⟩,⟨(R u32 Z1573 32),Z5235,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z6424,Z2338,Z2338⟩,⟨(R Z3130 u57 57),Z7312,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z999,Z4279,Z999,Z999⟩,⟨Z1844,Z5487,Z1844,Z1844⟩,⟨(R u112 Z2479 112),Z6672,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3326,(R (R Z7538 u35 35) u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3572,(R (R Z7769 u35 35) u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨Z1284,Z4806,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z5852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2789,Z7012,Z2789,Z2789⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3773,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5104,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2236 u99 99),Z6166,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2999,Z7167,Z2999,Z2999⟩⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,⟨(R u96 Z1607 96),Z5261,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z6528,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3157,(R (R Z7367 u35 35) u99 99),Z3157,Z3157⟩⟩,⟨⟨Z1038,Z4411,Z1038,Z1038⟩,⟨(R Z1894 u5 5),Z5583,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u113 Z2551 113),Z6769,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3385,Z7595,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z310,Z3653,(R (R Z7792 u35 35) u99 99),Z310⟩,⟨Z1342,Z4903,Z1342,Z1342⟩,⟨Z2115,Z5978,Z2115,Z2115⟩,⟨(R Z2836 u115 115),Z7061,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z590,Z3832,Z590,Z590⟩,⟨Z1504,Z5145,Z1504,Z1504⟩,⟨(R u112 Z2275 112),(R Z6230 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3044,(R (R (R Z7218 u35 35) u74 74) u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4103,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5305,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R (R Z6570 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3225,Z7437,Z3225,Z3225⟩⟩,⟨⟨(R u118 Z1134 118),Z4511,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1942,Z5626,Z1942,Z1942⟩,⟨(R (R Z2652 u50 50) u51 51),Z6840,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z353,Z3682,Z7817,Z353⟩,⟨Z1389,Z4985,Z1389,Z1389⟩,⟨Z2162,Z6026,Z2162,Z2162⟩,⟨(R u113 Z2930 113),Z7103,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z647,Z3862,Z647,Z647⟩,⟨(R u32 Z1531 32),Z5189,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z6348,Z2314,Z2314⟩,⟨Z3100,(R (R (R Z7257 u35 35) u74 74) u99 99),Z3100,Z3100⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4179,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5377,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2456 48),(R (R Z6598 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7490,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1184,Z4627,Z1184,Z1184⟩,⟨(R u118 Z1969 118),Z5706,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z6892 u35 35) u99 99),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3465,(R (R Z7701 u35 35) u99 99),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3495,Z7706,(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1198 u85 85),Z4659,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1998 u35 35),Z5727,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z6908 u35 35) u74 74) u99 99),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z372,Z3697,Z372,Z372⟩,⟨Z1400,Z5014,Z1400,Z1400⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨(R u113 Z2939 113),Z7121,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3869,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5207,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,Z6388,Z2319,Z2319⟩,⟨Z3107,(R (R (R Z7263 u35 35) u74 74) u99 99),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4215,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5401,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2465 48),Z6616,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7513 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3528,(R (R Z7740 u35 35) u99 99),(R u67 Z174 67)⟩,⟨(R u96 Z1242 96),Z4769,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,Z5795,Z2030,Z2030⟩,⟨(R u118 Z2777 118),Z6994,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3758,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5069,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,(R Z6104 u74 74),Z2208,Z2208⟩,⟨Z2987,Z7146,Z2987,Z2987⟩⟩,⟨⟨Z706,Z3975,Z706,Z706⟩,⟨(R u32 Z1579 32),Z5241,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,Z6440,Z2343,Z2343⟩,⟨Z3139,(R (R Z7344 u35 35) u99 99),Z3139,Z3139⟩⟩,⟨⟨Z1016,Z4315,Z1016,Z1016⟩,⟨Z1860,Z5529,Z1860,Z1860⟩,⟨(R u112 Z2484 112),Z6708,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3335,(R (R Z7579 u35 35) u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z288,Z3617,(R (R Z7775 u35 35) u99 99),Z288⟩,⟨Z1307,Z4837,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5870,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2807,(R Z7042 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R u67 Z555 67),Z3800,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1476,Z5121,Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R Z6184 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7178 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z761,Z4055,Z761,Z761⟩,⟨(R u32 Z1633 32),Z5266,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R (R Z6536 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3180 u54 54),Z7375,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u21 Z1046 21),Z4439,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1911,Z5597,Z1911,Z1911⟩,⟨(R u113 Z2556 113),Z6798,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3394,(R (R Z7601 u35 35) u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3661,Z7797,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1358 u74 74),Z4924,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z5994 u35 35) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2865,(R (R Z7073 u35 35) u99 99),Z2865,Z2865⟩⟩,⟨⟨Z616,Z3849,Z616,Z616⟩,⟨(R Z1514 u85 85),Z5160,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2286 112),Z6290,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3051 u115 115),(R Z7238 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4123,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5330,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R (R Z6575 u35 35) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3248,(R (R Z7454 u35 35) u99 99),Z3248,Z3248⟩⟩,⟨⟨(R Z1142 u85 85),Z4535,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1953 118),Z5651,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2673,(R (R Z6850 u35 35) u99 99),Z2673,Z2673⟩,⟨Z3436,Z7628,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3503,Z7711,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1210 32),Z4691,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2003 u35 35),Z5745,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u113 Z2724 113),(R (R Z6937 u35 35) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z379,Z3706,Z379,Z379⟩,⟨Z1406,Z5053,Z1406,Z1406⟩,⟨(R Z2184 u74 74),Z6062,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2959,Z7130,Z2959,Z2959⟩⟩,⟨⟨Z671,Z3874,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5221,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3114,(R Z7274 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u67 Z968 67),Z4231,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z6640,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3319,Z7525,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3553,Z7746,Z187⟩,⟨Z1250,Z4779,Z1250,Z1250⟩,⟨(R u48 Z2039 48),Z5815,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2781 118),(R (R Z7002 u35 35) u99 99),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z518,Z3762,Z518,Z518⟩,⟨(R u96 Z1445 96),Z5077,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u35 35),(R (R Z6134 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2992,Z7151,Z2992,Z2992⟩⟩,⟨⟨Z721,Z3991,Z721,Z721⟩,⟨(R u96 Z1599 96),Z5247,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R (R Z6498 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3147,Z7358,Z3147,Z3147⟩⟩,⟨⟨Z1022,Z4379,Z1022,Z1022⟩,⟨(R Z1868 u99 99),Z5547,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6738,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3351,Z7584,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3632,(R (R Z7780 u35 35) u99 99),(R (R Z295 u66 66) u69 69)⟩,⟨Z1322,Z4854,Z1322,Z1322⟩,⟨Z2083,Z5930,Z2083,Z2083⟩,⟨Z2821,(R Z7046 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R Z561 u73 73),Z3825,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u21 Z1483 21),Z5137,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2259 48),(R (R (R Z6198 u35 35) u74 74) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3028,(R Z7185 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z772,Z4075,Z772,Z772⟩,⟨(R u32 Z1642 32),Z5280,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z6546,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u118 Z3189 118),(R (R Z7402 u35 35) u99 99),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4455,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5602,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2645,Z6829,Z2645,Z2645⟩,⟨Z3412,Z7605,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z334,Z3671,Z7804,Z334⟩,⟨Z1374,Z4939,Z1374,Z1374⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u118 Z2870 118),(R (R Z7086 u35 35) u99 99),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,⟨(R Z1518 u85 85),Z5178,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2302,(R (R Z6314 u35 35) u99 99),Z2302,Z2302⟩,⟨Z3066,(R Z7244 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4147,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5339,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R (R Z6586 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3255,(R (R Z7459 u35 35) u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1161 21),Z4563,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨(R Z2677 u115 115),(R (R Z6855 u35 35) u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3446,Z7689,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3514,Z7729,Z159⟩,⟨(R u32 Z1219 32),Z4727,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,Z5749,Z2019,Z2019⟩,⟨(R u118 Z2769 118),Z6961,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z401,Z3716,Z401,Z401⟩,⟨Z1410,Z5060,Z1410,Z1410⟩,⟨(R Z2188 u74 74),(R (R Z6068 u35 35) u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7137 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z3878,Z679,Z679⟩,⟨(R u96 Z1560 96),Z5227,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z6418,Z2333,Z2333⟩,⟨Z3121,(R (R Z7298 u35 35) u99 99),Z3121,Z3121⟩⟩,⟨⟨Z991,Z4263,Z991,Z991⟩,⟨(R Z1839 u35 35),Z5459,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2476 112),Z6662,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3323,(R (R Z7535 u35 35) u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z262,Z3560,Z7752,Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4789,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z5847,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2785 118),(R (R Z7007 u35 35) u99 99),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3767,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5095,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,Z6148,Z2227,Z2227⟩,⟨Z2996,Z7156,Z2996,Z2996⟩⟩,⟨⟨Z736,Z4011,Z736,Z736⟩,⟨(R u96 Z1604 96),Z5258,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),Z6520,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3153,(R (R Z7363 u35 35) u99 99),Z3153,Z3153⟩⟩,⟨⟨Z1031,Z4399,Z1031,Z1031⟩,⟨Z1873,Z5569,Z1873,Z1873⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R Z6755 u35 35) u74 74) u99 99),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3375,Z7591,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z300,Z3639,(R (R Z7785 u35 35) u99 99),Z300⟩,⟨Z1335,Z4875,Z1335,Z1335⟩,⟨(R (R Z2109 u9 9) u57 57),Z5956,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2833,Z7053,Z2833,Z2833⟩⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,⟨Z1498,Z5141,Z1498,Z1498⟩,⟨(R u112 Z2269 112),(R Z6222 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3035,(R (R (R Z7206 u35 35) u74 74) u99 99),Z3035,Z3035⟩⟩,⟨⟨Z777,Z4091,Z777,Z777⟩,⟨(R u96 Z1646 96),Z5298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6564,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3207,Z7422,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1100 21),Z4487,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1929,Z5611,Z1929,Z1929⟩,⟨(R (R Z2649 u50 50) u51 51),Z6835,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3420,Z7610,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3677,Z7814,(R u67 Z344 67)⟩,⟨Z1381,Z4980,Z1381,Z1381⟩,⟨Z2157,Z6020,Z2157,Z2157⟩,⟨(R u113 Z2924 113),Z7097,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3859,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5184,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2311,Z6340,Z2311,Z2311⟩,⟨Z3080,(R Z7249 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z922,Z4167,Z922,Z922⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R (R Z6593 u35 35) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3262,Z7476,Z3262,Z3262⟩⟩,⟨⟨Z1167,Z4587,Z1167,Z1167⟩,⟨(R u118 Z1962 118),Z5701,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2681,Z6880,Z2681,Z2681⟩,⟨Z3455,(R (R Z7697 u35 35) u99 99),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3521,(R (R Z7735 u35 35) u99 99),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z4751,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u99 99),Z5764,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u118 Z2773 118),(R (R Z6983 u35 35) u99 99),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z471,Z3726,Z471,Z471⟩,⟨(R u32 Z1419 32),Z5065,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2199,Z6092,Z2199,Z2199⟩,⟨Z2979,(R (R Z7142 u35 35) u99 99),Z2979,Z2979⟩⟩,⟨⟨Z694,Z3883,Z694,Z694⟩,⟨(R u32 Z1575 32),Z5236,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,Z6426,Z2339,Z2339⟩,⟨(R Z3131 u57 57),Z7314,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1001,Z4283,Z1001,Z1001⟩,⟨Z1856,Z5505,Z1856,Z1856⟩,⟨(R u112 Z2480 112),Z6692,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3327,Z7545,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3613,(R (R Z7770 u35 35) u99 99),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1302 u81 81),Z4812,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2061 112),Z5859,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2791,Z7023,Z2791,Z2791⟩⟩,⟨⟨(R u67 Z543 67),Z3774,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1463,Z5107,Z1463,Z1463⟩,⟨(R Z2237 u99 99),(R Z6172 u74 74),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3005,Z7169,Z3005,Z3005⟩⟩,⟨⟨Z740,Z4031,Z740,Z740⟩,⟨(R u96 Z1608 96),Z5262,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z6530,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3158,(R (R Z7368 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z1039,Z4423,Z1039,Z1039⟩,⟨(R Z1896 u5 5),Z5585,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨(R u113 Z2552 113),(R (R Z6770 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3388,Z7596,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z320,Z3654,(R (R Z7793 u35 35) u99 99),Z320⟩,⟨(R Z1354 u74 74),Z4904,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨(R Z2838 u115 115),Z7062,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z591,Z3842,Z591,Z591⟩,⟨Z1505,Z5146,Z1505,Z1505⟩,⟨(R u112 Z2279 112),Z6244,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3046 u115 115),(R Z7219 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4107,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5306,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),(R (R Z6571 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3228,(R (R Z7444 u35 35) u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u118 Z1137 118),Z4515,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1945 u54 54),Z5632,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2669,Z6842,Z2669,Z2669⟩,⟨Z3430,Z7617,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z354,Z3683,Z7829,Z354⟩,⟨Z1390,Z4988,Z1390,Z1390⟩,⟨Z2164,Z6030,Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z7104,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z648,Z3863,Z648,Z648⟩,⟨(R u32 Z1532 32),Z5195,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z6350,Z2315,Z2315⟩,⟨Z3101,(R (R (R Z7258 u35 35) u74 74) u99 99),Z3101,Z3101⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4187,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5378,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z6600 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7491,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1192,Z4635,Z1192,Z1192⟩,⟨Z1972,Z5707,Z1972,Z1972⟩,⟨(R u49 Z2698 49),Z6894,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3488,(R (R Z7702 u35 35) u99 99),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3496,Z7708,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1199,Z4663,Z1199,Z1199⟩,⟨(R Z1999 u35 35),Z5733,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6916 u74 74),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z374,Z3699,Z374,Z374⟩,⟨Z1401,Z5022,Z1401,Z1401⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨Z2942,Z7122,Z2942,Z2942⟩⟩,⟨⟨(R Z668 u69 69),Z3870,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z5211,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,Z6390,Z2326,Z2326⟩,⟨Z3108,(R (R (R Z7264 u35 35) u74 74) u99 99),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4219,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5412,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2466 48),Z6626,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7514,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3531,Z7741,(R u67 Z177 67)⟩,⟨(R u96 Z1244 96),Z4773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z5801,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2778 118),Z6995,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3759,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5070,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2210 u35 35),Z6110,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2988,Z7148,Z2988,Z2988⟩⟩,⟨⟨Z707,Z3979,Z707,Z707⟩,⟨(R u32 Z1580 32),Z5242,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,Z6446,Z2344,Z2344⟩,⟨Z3141,(R (R Z7353 u35 35) u99 99),Z3141,Z3141⟩⟩,⟨⟨Z1017,Z4331,Z1017,Z1017⟩,⟨(R Z1865 u99 99),Z5531,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2485 112),Z6710,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3337,Z7580,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z289,Z3618,(R (R Z7776 u35 35) u99 99),Z289⟩,⟨Z1315,Z4839,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z5871,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2808 u51 51),(R Z7043 u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u67 Z556 67),Z3820,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u21 Z1477 21),Z5122,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2249 48),(R Z6190 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7179 u35 35) u74 74) u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z762,Z4059,Z762,Z762⟩,⟨(R u32 Z1636 32),Z5267,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),Z6540,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3181,Z7376,Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1051 21),Z4443,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1918 u97 97),Z5599,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2557 113),Z6805,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,(R (R Z7602 u35 35) u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3665,Z7800,(R u67 Z331 67)⟩,⟨(R Z1359 u74 74),Z4926,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z5995 u35 35) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2866 u54 54),Z7074,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z617 u74 74),Z3850,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1515,Z5164,Z1515,Z1515⟩,⟨(R u112 Z2287 112),Z6298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3052,(R (R (R Z7239 u35 35) u74 74) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5336,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R (R Z6576 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3251,(R (R Z7455 u35 35) u99 99),Z3251,Z3251⟩⟩,⟨⟨Z1148,Z4543,Z1148,Z1148⟩,⟨Z1954,Z5658,Z1954,Z1954⟩,⟨Z2674,(R (R Z6852 u35 35) u99 99),Z2674,Z2674⟩,⟨Z3437,Z7629,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3505,Z7712,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1215 32),Z4699,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,Z5746,Z2006,Z2006⟩,⟨(R u118 Z2763 118),Z6939,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z380,Z3708,Z380,Z380⟩,⟨Z1407,Z5057,Z1407,Z1407⟩,⟨(R Z2185 u74 74),(R (R Z6065 u35 35) u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2962,Z7131,Z2962,Z2962⟩⟩,⟨⟨Z676,Z3875,Z676,Z676⟩,⟨(R u96 Z1557 96),Z5223,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2330,(R (R Z6414 u35 35) u99 99),Z2330,Z2330⟩,⟨Z3115,(R Z7282 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u67 Z979 67),Z4239,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1830,Z5427,Z1830,Z1830⟩,⟨(R u112 Z2473 112),Z6644,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,(R (R Z7531 u35 35) u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3555,Z7748,(R Z193 u66 66)⟩,⟨Z1254,Z4783,Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z5816,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2782 118),(R (R Z7003 u35 35) u99 99),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,⟨(R u96 Z1446 96),Z5078,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2215 u35 35),(R (R Z6136 u35 35) u99 99),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2993,Z7152,Z2993,Z2993⟩⟩,⟨⟨(R Z723 u74 74),Z3995,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1600 96),Z5248,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R Z6500 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3150,Z7359,Z3150,Z3150⟩⟩,⟨⟨Z1023,Z4383,Z1023,Z1023⟩,⟨(R Z1869 u99 99),Z5548,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2507 113),(R (R Z6739 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R (R Z7588 u35 35) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3633,(R (R Z7781 u35 35) u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨Z1324,Z4860,Z1324,Z1324⟩,⟨Z2084,Z5943,Z2084,Z2084⟩,⟨Z2822,(R Z7049 u74 74),Z2822,Z2822⟩⟩,⟨⟨Z565,Z3826,Z565,Z565⟩,⟨(R u21 Z1484 21),Z5138,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2260 48),(R Z6202 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3029,(R Z7187 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z773,Z4079,Z773,Z773⟩,⟨(R u96 Z1643 96),Z5287,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z6556,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u118 Z3192 118),(R (R Z7414 u35 35) u99 99),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4459,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5603,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2646,(R (R Z6830 u35 35) u99 99),Z2646,Z2646⟩,⟨Z3413,Z7606,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z335,Z3672,Z7805,Z335⟩,⟨Z1375,Z4941,Z1375,Z1375⟩,⟨Z2146,Z6014,Z2146,Z2146⟩,⟨(R u118 Z2878 118),Z7088,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z628,Z3856,Z628,Z628⟩,⟨Z1519,Z5181,Z1519,Z1519⟩,⟨Z2304,(R (R Z6316 u35 35) u99 99),Z2304,Z2304⟩,⟨Z3075,(R Z7245 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4151,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5346,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2432 112),(R (R Z6588 u35 35) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3258,(R (R Z7460 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1162 21),Z4567,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u118 Z1958 118),Z5686,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2678 u115 115),Z6857,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3447,Z7690,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3515,Z7731,Z160⟩,⟨(R u32 Z1221 32),Z4737,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z5751,Z2023,Z2023⟩,⟨(R u118 Z2770 118),(R (R Z6962 u35 35) u99 99),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z403,Z3719,Z403,Z403⟩,⟨Z1411,Z5062,Z1411,Z1411⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7138 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z3879,Z680,Z680⟩,⟨(R u96 Z1561 96),Z5230,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z6419,Z2334,Z2334⟩,⟨Z3125,Z7310,Z3125,Z3125⟩⟩,⟨⟨Z992,Z4271,Z992,Z992⟩,⟨(R Z1840 u35 35),Z5474,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2477 112),Z6664,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3324,(R (R Z7536 u35 35) u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z263,Z3561,Z7755,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4792,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z5849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2786 118),(R (R Z7008 u35 35) u99 99),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3769,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5097,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,Z6154,Z2228,Z2228⟩,⟨Z2997,Z7159,Z2997,Z2997⟩⟩,⟨⟨Z737,Z4015,Z737,Z737⟩,⟨(R u96 Z1605 96),Z5259,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z6522,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3155,(R (R Z7364 u35 35) u99 99),Z3155,Z3155⟩⟩,⟨⟨Z1036,Z4403,Z1036,Z1036⟩,⟨Z1874,Z5571,Z1874,Z1874⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6763 u74 74),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3378,Z7593,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z308,Z3641,(R (R Z7786 u35 35) u99 99),Z308⟩,⟨Z1337,Z4900,Z1337,Z1337⟩,⟨Z2110,(R Z5964 u74 74),Z2110,Z2110⟩,⟨(R Z2834 u115 115),Z7057,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z586,Z3830,Z586,Z586⟩,⟨Z1499,Z5143,Z1499,Z1499⟩,⟨(R u112 Z2273 112),(R Z6224 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3037,(R Z7214 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4095,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5303,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6566,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩,⟨⟨(R u21 Z1101 21),Z4503,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1931,Z5618,Z1931,Z1931⟩,⟨(R (R Z2650 u50 50) u51 51),Z6836,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3422,Z7611,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3679,Z7815,(R u67 Z345 67)⟩,⟨Z1385,Z4981,Z1385,Z1385⟩,⟨Z2158,Z6022,Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R (R Z7098 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3860,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5185,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,Z6344,Z2312,Z2312⟩,⟨Z3093,(R Z7251 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z927,Z4171,Z927,Z927⟩,⟨Z1723,Z5368,Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z6594 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3264,Z7478,Z3264,Z3264⟩⟩,⟨⟨Z1173,Z4611,Z1173,Z1173⟩,⟨Z1963,Z5704,Z1963,Z1963⟩,⟨(R u49 Z2692 49),Z6882,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3456,(R (R Z7698 u35 35) u99 99),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3522,(R (R Z7737 u35 35) u99 99),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z4754,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z5767,Z2027,Z2027⟩,⟨(R u118 Z2774 118),Z6985,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,⟨(R u32 Z1425 32),Z5066,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2201,Z6098,Z2201,Z2201⟩,⟨Z2982,(R (R Z7143 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨Z695,Z3884,Z695,Z695⟩,⟨(R u32 Z1576 32),Z5237,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,Z6428,Z2340,Z2340⟩,⟨Z3132,Z7317,Z3132,Z3132⟩⟩,⟨⟨Z1005,Z4291,Z1005,Z1005⟩,⟨Z1857,Z5520,Z1857,Z1857⟩,⟨(R u112 Z2481 112),Z6696,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3328,Z7551,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3614,(R (R Z7772 u35 35) u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4814,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5861,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2795,Z7026,Z2795,Z2795⟩⟩,⟨⟨Z545,Z3793,Z545,Z545⟩,⟨Z1466,Z5110,Z1466,Z1466⟩,⟨Z2238,(R Z6174 u74 74),Z2238,Z2238⟩,⟨Z3006,Z7170,Z3006,Z3006⟩⟩,⟨⟨Z741,Z4035,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5263,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),(R (R Z6533 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3165,(R (R Z7369 u35 35) u99 99),Z3165,Z3165⟩⟩,⟨⟨Z1040,Z4427,Z1040,Z1040⟩,⟨(R Z1897 u5 5),Z5586,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6784 u35 35) u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3390,(R (R Z7597 u35 35) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3656,(R (R Z7794 u35 35) u99 99),(R (R Z321 u3 3) u5 5)⟩,⟨Z1355,Z4908,Z1355,Z1355⟩,⟨(R Z2130 u97 97),Z5988,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2839 u115 115),Z7065,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z601,Z3843,Z601,Z601⟩,⟨Z1508,Z5147,Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R (R Z6258 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3047 u115 115),(R Z7220 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4111,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),(R (R Z6572 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3234,Z7451,Z3234,Z3234⟩⟩,⟨⟨(R u118 Z1139 118),Z4519,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1946,Z5635,Z1946,Z1946⟩,⟨Z2670,Z6847,Z2670,Z2670⟩,⟨Z3432,Z7619,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z359,Z3684,Z7830,Z359⟩,⟨Z1395,Z4992,Z1395,Z1395⟩,⟨Z2165,Z6032,Z2165,Z2165⟩,⟨(R u113 Z2934 113),Z7118,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z654,Z3864,Z654,Z654⟩,⟨(R u32 Z1533 32),Z5197,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2316,(R (R Z6366 u35 35) u99 99),Z2316,Z2316⟩,⟨Z3103,(R (R (R Z7259 u35 35) u74 74) u99 99),Z3103,Z3103⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4199,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1749,Z5381,Z1749,Z1749⟩,⟨(R u48 Z2458 48),Z6602,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7492 u35 35) u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1193,Z4639,Z1193,Z1193⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6895,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3489,(R (R Z7703 u35 35) u99 99),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3498,Z7709,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1203 32),Z4671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2000 u35 35),Z5743,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u113 Z2718 113),(R (R Z6923 u35 35) u99 99),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z377,Z3703,Z377,Z377⟩,⟨Z1402,Z5028,Z1402,Z1402⟩,⟨Z2179,Z6052,Z2179,Z2179⟩,⟨Z2946,Z7125,Z2946,Z2946⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3872,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5213,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6392,Z2327,Z2327⟩,⟨Z3109,(R Z7266 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4223,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5414,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2468 48),Z6632,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z185,Z3533,Z7742,Z185⟩,⟨(R u96 Z1245 96),Z4774,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2035 48),Z5810,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2779 118),Z6998,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3760,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5071,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2211 u35 35),Z6118,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2989,Z7149,Z2989,Z2989⟩⟩,⟨⟨(R Z719 u74 74),Z3983,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1581 32),Z5244,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,Z6494,Z2345,Z2345⟩,⟨Z3143,Z7354,Z3143,Z3143⟩⟩,⟨⟨Z1018,Z4335,Z1018,Z1018⟩,⟨(R Z1866 u99 99),Z5537,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2487 112),Z6720,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,Z7581,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z293,Z3619,(R (R Z7778 u35 35) u99 99),Z293⟩,⟨Z1316,Z4848,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z5875,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2810 u51 51),(R (R (R Z7044 u35 35) u74 74) u99 99),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z557,Z3821,Z557,Z557⟩,⟨(R u21 Z1480 21),Z5127,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2254 48),(R Z6192 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7180 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z763,Z4067,Z763,Z763⟩,⟨(R u32 Z1638 32),Z5269,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),Z6542,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3182 u54 54),Z7380,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u21 Z1057 21),Z4447,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5600,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2558 113),Z6808,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3397,(R (R Z7603 u35 35) u99 99),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3668,Z7801,(R u67 Z332 67)⟩,⟨Z1360,Z4931,Z1360,Z1360⟩,⟨Z2136,(R (R Z5996 u35 35) u99 99),Z2136,Z2136⟩,⟨(R u118 Z2867 118),Z7075,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z618,Z3852,Z618,Z618⟩,⟨(R Z1516 u85 85),Z5167,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2292,Z6306,Z2292,Z2292⟩,⟨Z3054,(R Z7240 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,⟨(R u96 Z1656 96),Z5337,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R (R Z6578 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3252,(R (R Z7457 u35 35) u99 99),Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1151 21),Z4551,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1955,Z5662,Z1955,Z1955⟩,⟨(R Z2675 u115 115),(R (R Z6853 u35 35) u99 99),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3439,Z7631,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3506,Z7715,Z141⟩,⟨(R u32 Z1216 32),Z4711,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,Z5747,Z2007,Z2007⟩,⟨(R u118 Z2764 118),(R (R Z6950 u35 35) u99 99),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z391,Z3710,Z391,Z391⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨(R Z2186 u74 74),(R (R Z6066 u35 35) u99 99),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2965,Z7133,Z2965,Z2965⟩⟩,⟨⟨Z677,Z3876,Z677,Z677⟩,⟨(R u96 Z1558 96),Z5224,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2331,(R (R Z6416 u35 35) u99 99),Z2331,Z2331⟩,⟨Z3119,(R Z7287 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4243,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1833,Z5430,Z1833,Z1833⟩,⟨(R u112 Z2474 112),Z6650,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3321,(R (R Z7532 u35 35) u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z247,Z3557,Z7750,Z247⟩,⟨Z1255,Z4785,Z1255,Z1255⟩,⟨(R u48 Z2044 48),Z5834,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2783 118),(R (R Z7005 u35 35) u99 99),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z522,Z3764,Z522,Z522⟩,⟨(R u96 Z1450 96),Z5083,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z6138,Z2218,Z2218⟩,⟨Z2994,Z7154,Z2994,Z2994⟩⟩,⟨⟨Z724,Z4003,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5253,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),Z6508,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3151,Z7360,Z3151,Z3151⟩⟩,⟨⟨Z1024,Z4387,Z1024,Z1024⟩,⟨Z1870,Z5550,Z1870,Z1870⟩,⟨(R u113 Z2508 113),Z6740,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z7589,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3635,(R (R Z7783 u35 35) u99 99),(R (R Z298 u66 66) u69 69)⟩,⟨Z1327,Z4861,Z1327,Z1327⟩,⟨(R (R Z2107 u9 9) u57 57),Z5951,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2823,(R Z7050 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z567,Z3827,Z567,Z567⟩,⟨Z1485,Z5139,Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R Z6206 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3031,(R (R (R Z7193 u35 35) u74 74) u99 99),Z3031,Z3031⟩⟩,⟨⟨Z774,Z4083,Z774,Z774⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z6558,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u118 Z3193 118),Z7416,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4467,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1924,Z5605,Z1924,Z1924⟩,⟨Z2647,Z6831,Z2647,Z2647⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z336,Z3674,Z7806,Z336⟩,⟨Z1376,Z4945,Z1376,Z1376⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨Z2891,Z7091,Z2891,Z2891⟩⟩,⟨⟨Z634,Z3857,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5182,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z6334,Z2305,Z2305⟩,⟨Z3077,(R Z7247 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4155,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5353,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2433 112),(R (R Z6590 u35 35) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3260,Z7468,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1163 21),Z4575,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1959,Z5690,Z1959,Z1959⟩,⟨(R Z2679 u115 115),Z6870,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3452,Z7693,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3517,(R (R Z7733 u35 35) u99 99),Z161⟩,⟨(R u96 Z1229 96),Z4744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u99 99),Z5752,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2771 118),Z6963,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z404,Z3721,Z404,Z404⟩,⟨Z1412,Z5063,Z1412,Z1412⟩,⟨Z2192,Z6076,Z2192,Z2192⟩,⟨Z2976,(R (R Z7139 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨Z688,Z3880,Z688,Z688⟩,⟨Z1570,Z5234,Z1570,Z1570⟩,⟨Z2335,Z6422,Z2335,Z2335⟩,⟨(R Z3126 u57 57),(R (R Z7311 u35 35) u99 99),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z993,Z4275,Z993,Z993⟩,⟨(R Z1843 u35 35),Z5484,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2478 112),Z6668,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3325,(R (R Z7537 u35 35) u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z267,Z3564,Z7767,Z267⟩,⟨Z1281,Z4798,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z5851,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2787,Z7010,Z2787,Z2787⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3771,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5100,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,Z6160,Z2231,Z2231⟩,⟨Z2998,Z7162,Z2998,Z2998⟩⟩,⟨⟨Z738,Z4019,Z738,Z738⟩,⟨(R u96 Z1606 96),Z5260,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),Z6524,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3156,(R (R Z7366 u35 35) u99 99),Z3156,Z3156⟩⟩,⟨⟨Z1037,Z4407,Z1037,Z1037⟩,⟨Z1879,Z5581,Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6765,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3384,Z7594,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z309,Z3652,(R (R Z7791 u35 35) u99 99),Z309⟩,⟨Z1340,Z4902,Z1340,Z1340⟩,⟨Z2112,Z5970,Z2112,Z2112⟩,⟨(R Z2835 u115 115),(R (R Z7059 u35 35) u99 99),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z588,Z3831,Z588,Z588⟩,⟨Z1502,Z5144,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z6228 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3041,(R Z7217 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4099,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5304,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),(R (R Z6569 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3222,(R (R Z7435 u35 35) u99 99),Z3222,Z3222⟩⟩,⟨⟨(R Z1121 u54 54),Z4507,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1937,Z5624,Z1937,Z1937⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6839 u35 35) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3424,Z7614,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3680,Z7816,(R Z350 u69 69)⟩,⟨Z1388,Z4983,Z1388,Z1388⟩,⟨Z2159,Z6024,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z7099,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3861,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5186,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2313,Z6346,Z2313,Z2313⟩,⟨Z3099,(R Z7255 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R Z931 u81 81),Z4175,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5375,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z6596 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7486,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1181,Z4619,Z1181,Z1181⟩,⟨(R u118 Z1967 118),Z5705,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2693 49),Z6890,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3460,(R (R Z7699 u35 35) u99 99),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3524,(R (R Z7738 u35 35) u99 99),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z4757,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u99 99),Z5771,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 Z2775 118),Z6986,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z475,Z3735,Z475,Z475⟩,⟨(R u32 Z1426 32),Z5067,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2202,Z6100,Z2202,Z2202⟩,⟨Z2984,(R (R Z7144 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨Z697,Z3885,Z697,Z697⟩,⟨(R u32 Z1577 32),Z5239,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,Z6434,Z2341,Z2341⟩,⟨Z3134,(R (R Z7323 u35 35) u99 99),Z3134,Z3134⟩⟩,⟨⟨Z1014,Z4299,Z1014,Z1014⟩,⟨Z1858,Z5522,Z1858,Z1858⟩,⟨(R u112 Z2482 112),Z6698,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3331,Z7554,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3615,(R (R Z7773 u35 35) u99 99),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4816,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z5865,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2796,(R Z7039 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u67 Z546 67),Z3794,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1472,Z5116,Z1472,Z1472⟩,⟨(R Z2240 u99 99),(R Z6176 u74 74),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3009,Z7171,Z3009,Z3009⟩⟩,⟨⟨Z748,Z4039,Z748,Z748⟩,⟨(R u32 Z1629 32),Z5264,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R (R Z6534 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3177,Z7371,Z3177,Z3177⟩⟩,⟨⟨Z1041,Z4431,Z1041,Z1041⟩,⟨Z1899,Z5590,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6796,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3392,(R (R Z7598 u35 35) u99 99),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3658,(R (R Z7795 u35 35) u99 99),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1356 u74 74),Z4910,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5990,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2840,Z7066,Z2840,Z2840⟩⟩,⟨⟨(R Z613 u74 74),Z3847,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1511,Z5152,Z1511,Z1511⟩,⟨(R u112 Z2281 112),Z6272,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3049 u115 115),(R Z7224 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4115,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5311,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R (R Z6573 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3235,Z7452,Z3235,Z3235⟩⟩,⟨⟨(R u118 Z1140 118),Z4523,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1948 u54 54),Z5640,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2671,(R (R Z6848 u35 35) u99 99),Z2671,Z2671⟩,⟨Z3433,Z7620,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z365,Z3686,Z7850,Z365⟩,⟨Z1398,Z5001,Z1398,Z1398⟩,⟨Z2167,(R Z6034 u74 74),Z2167,Z2167⟩,⟨(R u113 Z2936 113),(R (R Z7119 u35 35) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z660,Z3866,Z660,Z660⟩,⟨(R u32 Z1534 32),Z5198,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2317,(R (R Z6368 u35 35) u99 99),Z2317,Z2317⟩,⟨Z3104,(R (R (R Z7261 u35 35) u74 74) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z936,Z4203,Z936,Z936⟩,⟨Z1752,Z5389,Z1752,Z1752⟩,⟨(R u48 Z2461 48),Z6608,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7493,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1195 u85 85),Z4647,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨(R u49 (R u21 Z2700 21) 49),Z6900,(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,⟨Z3491,(R (R Z7704 u35 35) u99 99),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31870 ok31870)
