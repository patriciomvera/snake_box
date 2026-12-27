import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22095 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 76973061996556) (lf 2113540) (lf 2113540)) (node (lf 135252682408119) (lf 4563714084) (lf 135252682408119) (lf 135252682408119)) (lf 16644964520) (lf 3383707)) (node (node (lf 82209907356971112272592904) (lf 1107963581577904142) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228309039) (lf 4563746854) (lf 4228309039) (lf 4228309039)) (lf 1144050661371822294) (lf 981877088682983464)) (node (node (lf 15944730714125) (lf 134148203626516) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336231399437) (lf 137447141638186) (lf 42336231399437) (lf 42336231399437)) (lf 3547567) (lf 981896879892283468)) (node (node (lf 90673421238059478307651596) (lf 9002902903167637831702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973401625) (lf 9224471024023693590598) (lf 5973401625) (lf 5973401625)) (lf 3162439) (lf 693629111956094984))) (node (node (node (lf 4630814725) (lf 891789696731480076) (lf 4630814725) (lf 4630814725)) (node (lf 12416622745) (lf 134148203560996) (lf 12416622745) (lf 12416622745)) (lf 1957999) (lf 878294296514854936)) (node (node (lf 46732801155093) (lf 1107963581578444814) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 135247849619494) (lf 1564861) (lf 1564861)) (lf 69827243499579) (lf 981891932693938220)) (node (node (lf 105014032031895) (lf 1107996566926999572) (lf 105014032031895) (lf 105014032031895)) (node (lf 113813011087502) (lf 1071967769371164722) (lf 113813011087502) (lf 113813011087502)) (lf 3326231) (lf 1080981571400237142)) (node (node (lf 131404458745999) (lf 909811792090529818) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846119123) (lf 1126035154961088620) (lf 16846119123) (lf 16846119123)) (lf 3195219) (lf 74774038757384))) (node (node (node (lf 900812294115631236) (lf 78068681179150) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 67623924949019) (lf 130849266237476) (lf 67623924949019) (lf 67623924949019)) (lf 1974385) (lf 783715955829489692)) (node (node (lf 118208171532435) (lf 1125984577425457172) (lf 118208171532435) (lf 118208171532435)) (node (lf 5167947781) (lf 130849266565158) (lf 5167947781) (lf 5167947781)) (lf 16980549821) (lf 819754099167117364)) (node (node (lf 3557105701) (lf 82467935780886) (lf 3557105701) (lf 3557105701)) (node (lf 8043744303020015894674) (lf 1107994367903711300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227943) (lf 8043708253324154880046)) (node (node (lf 11879686313) (lf 84669643440154) (lf 11879686313) (lf 11879686313)) (lf 1745053) (lf 3539297) (lf 1107960283043233800))) (node (node (node (lf 43433863667727) (lf 891790796242845710) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107757) (lf 1126010965704917028) (lf 8389107757) (lf 8389107757)) (lf 8389566517) (lf 878300893987373086)) (node (node (lf 32437673631771) (lf 115454224154644) (lf 32437673631771) (lf 32437673631771)) (node (lf 12101460473106039078920) (lf 130849266237482) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1056895) (lf 918834390481076278)) (node (node (lf 31338833174537) (lf 82467935830038) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834326425623) (lf 137447141638212) (lf 47834326425623) (lf 47834326425623)) (lf 3227955) (lf 137447141048353)) (node (node (lf 12617973941) (lf 1125984577425801242) (lf 12617973941) (lf 12617973941)) (lf 1925315) (lf 3449251) (lf 675616917167456268)))) (node (node (node (node (lf 1597587) (lf 76970377658380) (lf 1597587) (lf 1597587)) (node (lf 3825655849) (lf 7248068644) (lf 3825655849) (lf 3825655849)) (lf 16040943819) (lf 734172510832263184)) (node (node (lf 97316511015053) (lf 1098956382189010958) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341855) (lf 135247849406502) (lf 8523341855) (lf 8523341855)) (lf 1144050111280234678) (lf 783720904101576748)) (node (node (lf 10478020867438799962124) (lf 115454224400404) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1695823) (lf 111055641018418) (lf 1695823) (lf 1695823)) (lf 3211535) (lf 1144026466477916236)) (node (node (lf 11812577420) (lf 9002956946363166375958) (lf 11812577420) (lf 11812577420)) (node (lf 8120901705) (lf 9003083075740035301450) (lf 8120901705) (lf 8120901705)) (lf 3293511) (lf 74770146426888))) (node (node (node (lf 22541129293829) (lf 1071933684510654476) (lf 22541129293829) (lf 22541129293829)) (node (lf 16711622809) (lf 108856349179940) (lf 16711622809) (lf 16711622809)) (lf 1648386740299874350) (lf 819744752580083736)) (node (node (lf 10182981059645284720644) (lf 82466727706644) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548465) (lf 1098987168514752550) (lf 1548465) (lf 1548465)) (lf 140204713140459) (lf 810743601377476654)) (node (node (lf 87421510402190) (lf 1108000964973576212) (lf 87421510402190) (lf 87421510402190)) (node (lf 5436465229) (lf 1071972167417741362) (lf 5436465229) (lf 5436465229)) (lf 3490073) (lf 1135026963804553306)) (node (node (lf 130854635823246) (lf 1098962979258662938) (lf 130854635823246) (lf 130854635823246)) (lf 16846119067) (lf 3342675) (lf 1125974681820905480))) (node (node (node (lf 42333143965709) (lf 675618011847245838) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610971) (lf 909835981346619428) (lf 138001528610971) (lf 138001528610971)) (lf 13577380161132323012656) (lf 837759151358033948)) (node (node (lf 963870386017198226) (lf 4563697684) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 47834058006599) (lf 1099009158747635750) (lf 47834058006599) (lf 47834058006599)) (lf 69827243728991) (lf 927840490224205876)) (node (node (lf 3020201989) (lf 82470620135446) (lf 3020201989) (lf 3020201989)) (node (lf 1744981) (lf 1071967769371164740) (lf 1744981) (lf 1744981)) (lf 3375401) (lf 8657600532)) (node (node (lf 16174686353) (lf 909811792090644506) (lf 16174686353) (lf 16174686353)) (lf 1135026967093543068) (lf 3309935) (lf 639588115719241740))) (node (node (node (lf 113810124972175) (lf 1071934784022020110) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107357) (lf 1108000964973576228) (lf 12685107357) (lf 12685107357)) (lf 136905641074869) (lf 918823944785068062)) (node (node (lf 1270046982769180699) (lf 137447141064724) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 50033081294923) (lf 945864778902454314) (lf 50033081294923) (lf 50033081294923)) (lf 3162371) (lf 981891933365026870)) (node (node (lf 101166882300040) (lf 82467935895574) (lf 101166882300040) (lf 101166882300040)) (node (lf 103366625961301253300994070) (lf 1108019656671526980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3359031) (lf 137447141163041)) (node (node (lf 31339772796967) (lf 909811794372542490) (lf 31339772796967) (lf 31339772796967)) (lf 133056612024482) (lf 3244411) (lf 693631312992616460)))) (node (node (node (node (lf 1409359877) (lf 909804095509184524) (lf 1409359877) (lf 1409359877)) (node (lf 3825639449) (lf 137447141064740) (lf 3825639449) (lf 3825639449)) (lf 7584194605) (lf 810737552788455440)) (node (node (lf 10403111059) (lf 909805195021025294) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 111055640870950) (lf 17114325179) (lf 17114325179)) (lf 13872528070710125068344) (lf 837764099630121004)) (node (node (lf 12684861595) (lf 135247849619476) (lf 12684861595) (lf 12684861595)) (node (lf 61028197556239) (lf 134148203774002) (lf 61028197556239) (lf 61028197556239)) (lf 3457297) (lf 963886881576763476)) (node (node (lf 34637770743847) (lf 9224443976037650251798) (lf 34637770743847) (lf 34637770743847)) (node (lf 67626341195859) (lf 1098993765584830546) (lf 67626341195859) (lf 67626341195859)) (lf 3457353) (lf 945830694041714696))) (node (node (node (lf 40134926016521) (lf 909804097791148044) (lf 40134926016521) (lf 40134926016521)) (node (lf 33539064487963) (lf 130849266090020) (lf 33539064487963) (lf 33539064487963)) (lf 140203907735727) (lf 954852741401444376)) (node (node (lf 47832447049751) (lf 1098960780235292692) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 1071967769371164710) (lf 1663171) (lf 1663171)) (lf 9298289549712696230074) (lf 918829992434565166)) (node (node (lf 270367) (lf 693636808403271702) (lf 270367) (lf 270367)) (node (lf 7583965261) (lf 134148204101682) (lf 7583965261) (lf 7583965261)) (lf 3375389) (lf 1135043456478969976)) (node (node (lf 3288703017) (lf 909811792090546202) (lf 3288703017) (lf 3288703017)) (lf 138003407790235) (lf 3359067) (lf 74771354501128))) (node (node (node (lf 95118293082253) (lf 693632412504244238) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705688218) (lf 1098987168514752548) (lf 137451705688218) (lf 137451705688218)) (lf 16577896691) (lf 954870333855924252)) (node (node (lf 84628054252200188107210772) (lf 7248052244) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 1126034055449444390) (lf 118211393167559) (lf 118211393167559)) (lf 140204578889967) (lf 963877534721294388)) (node (node (lf 161631296618535) (lf 1125982378402283542) (lf 161631296618535) (lf 161631296618535)) (node (lf 64327135043605) (lf 115455969345604) (lf 64327135043605) (lf 64327135043605)) (lf 3260715) (lf 3355738145)) (node (node (lf 168229171789875) (lf 1125984577425653786) (lf 168229171789875) (lf 168229171789875)) (lf 6376087583) (lf 3482023) (lf 9076437672385918910476))) (node (node (node (lf 113260302041231) (lf 78069889286158) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091061) (lf 135247849947172) (lf 16980091061) (lf 16980091061)) (lf 1135041812513849524) (lf 1134996726899245086)) (node (node (lf 87421711769747) (lf 7248101396) (lf 87421711769747) (lf 87421711769747)) (node (lf 120410416455883) (lf 111057922768938) (lf 120410416455883) (lf 120410416455883)) (lf 3260675) (lf 963872585778118714)) (node (node (lf 163831125229611) (lf 909809593067536406) (lf 163831125229611) (lf 163831125229611)) (node (lf 135804116164759) (lf 9076707920249398837318) (lf 135804116164759) (lf 135804116164759)) (lf 3408193) (lf 74769206771720)) (node (node (lf 65424633258023) (lf 1125984577426128922) (lf 65424633258023) (lf 65424633258023)) (lf 958533) (lf 3375485) (lf 9224065668171392303116)))) (node (node (node (node (lf 2483134469) (lf 909804095509250060) (lf 2483134469) (lf 2483134469)) (node (lf 12416639145) (lf 111055640805412) (lf 12416639145) (lf 12416639145)) (lf 8389501005) (lf 954870333050617872)) (node (node (lf 29139004497941) (lf 1107963581578117134) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 115454224400422) (lf 12819226783) (lf 12819226783)) (lf 2056315) (lf 954857689941966892)) (node (node (lf 86441664369572614550798358) (lf 108858899480596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113813078204559) (lf 1098987168514752562) (lf 113813078204559) (lf 113813078204559)) (lf 3326229) (lf 1135023665269669972)) (node (node (lf 61027123585063) (lf 84665214205978) (lf 61027123585063) (lf 61027123585063)) (node (lf 67626072629275) (lf 9076897078030818508882) (lf 67626072629275) (lf 67626072629275)) (lf 3293515) (lf 1125974681820889096))) (node (node (node (lf 92919001391241) (lf 1107962482066817036) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638576050203) (lf 108856349327396) (lf 34638576050203) (lf 34638576050203)) (lf 1144046262788374734) (lf 1134996726496591896)) (node (node (lf 87421443301523) (lf 84665750994964) (lf 87421443301523) (lf 87421443301523)) (node (lf 5704851525) (lf 115455969345574) (lf 5704851525) (lf 5704851525)) (lf 14020102025499227553852) (lf 981891932828155950)) (node (node (lf 29140078370853) (lf 9224065673668950442006) (lf 29140078370853) (lf 29140078370853)) (node (lf 185823237144659) (lf 909835981346619460) (lf 185823237144659) (lf 185823237144659)) (lf 3359007) (lf 7527109346167288709164)) (node (node (lf 11879702701) (lf 1098962979258679322) (lf 11879702701) (lf 11879702701)) (lf 2072795) (lf 3375457) (lf 909801896486141960))) (node (node (node (lf 918828891648401540) (lf 78067876003854) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094124061) (lf 111057922768932) (lf 4094124061) (lf 4094124061)) (lf 16577880275) (lf 1134996726765027356)) (node (node (lf 10268885128) (lf 137447141048340) (lf 10268885128) (lf 10268885128)) (node (lf 1646665) (lf 108856349327402) (lf 1646665) (lf 1646665)) (lf 140204511772910) (lf 1135006073083625524)) (node (node (lf 26940786663461) (lf 945838390623125526) (lf 26940786663461) (lf 26940786663461)) (node (lf 16376307922) (lf 1126015363751493700) (lf 16376307922) (lf 16376307922)) (lf 3457325) (lf 111055640756257)) (node (node (lf 29140480991253) (lf 84669643653146) (lf 29140480991253) (lf 29140480991253)) (lf 8523604047) (lf 3277175) (lf 909804095509004300))) (node (node (node (lf 9346855575561) (lf 1107963581577871374) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 1126030756914511908) (lf 4228341815) (lf 4228341815)) (lf 1684415537855774774) (lf 837761900606865448)) (node (node (lf 981871590655615122) (lf 4563812372) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1053962173263995074) (lf 115455969345578) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3350935) (lf 1080966176089964602)) (node (node (lf 59926403964965) (lf 1098960780235669526) (lf 59926403964965) (lf 59926403964965)) (node (lf 135254360342678) (lf 1071965570348187718) (lf 135254360342678) (lf 135254360342678)) (lf 3522881) (lf 74774038609928)) (node (node (lf 93696104730989123407757334) (lf 9224470999834437779482) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16712081577) (lf 3473789) (lf 76970377641996))))) (node (node (node (node (node (lf 1204357) (lf 1098955282677268492) (lf 1204357) (lf 1204357)) (node (lf 135252279746710) (lf 108856349081636) (lf 135252279746710) (lf 135252279746710)) (lf 16107765928) (lf 3506559)) (node (node (lf 82209907429036952849072140) (lf 78069889384462) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341879) (lf 111055640805414) (lf 8523341879) (lf 8523341879)) (lf 1144050661371822262) (lf 981891932425502760)) (node (node (lf 33537051025429) (lf 135247849472020) (lf 33537051025429) (lf 33537051025429)) (node (lf 59928551710733) (lf 1108019656671526954) (lf 59928551710733) (lf 59928551710733)) (lf 3178761) (lf 1080976071694614604)) (node (node (lf 90673421238059478307602444) (lf 909809595349286934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973385289) (lf 9224480031222948347974) (lf 5973385289) (lf 5973385289)) (lf 3211591) (lf 693629113969360904))) (node (node (node (lf 9463472261) (lf 909804095509397516) (lf 9463472261) (lf 9463472261)) (node (lf 16711622837) (lf 135247849406500) (lf 16711622837) (lf 16711622837)) (lf 69826438094895) (lf 774708756306296856)) (node (node (lf 46731190509573) (lf 9076870019049658892302) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564857) (lf 137447141310502) (lf 1564857) (lf 1564857)) (lf 13946306041455445753914) (lf 1080958479508570156)) (node (node (lf 105014032031887) (lf 115455969345556) (lf 105014032031887) (lf 105014032031887)) (node (lf 130855776895118) (lf 1098989367538040882) (lf 130855776895118) (lf 130855776895118)) (lf 3375385) (lf 1135024764781297750)) (node (node (lf 104465417232526) (lf 945840589646364698) (lf 104465417232526) (lf 104465417232526)) (node (lf 14698569883) (lf 9224471046013926146158) (lf 14698569883) (lf 14698569883)) (lf 3227987) (lf 1071931485487153160))) (node (node (node (lf 900812294652502148) (lf 78069889138702) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 67623924883483) (lf 134148203773988) (lf 67623924883483) (lf 67623924883483)) (lf 13577380161132323242064) (lf 878297595318222876)) (node (node (lf 118209782210711) (lf 2550431764) (lf 118209782210711) (lf 118209782210711)) (node (lf 5704818693) (lf 134148204101670) (lf 5704818693) (lf 5704818693)) (lf 139105000128700) (lf 837768497676632116)) (node (node (lf 2751766533) (lf 891795194289356822) (lf 2751766533) (lf 2751766533)) (node (lf 8929188018558074372242) (lf 1126008766681628740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3260711) (lf 9371783759039157452854)) (node (node (lf 11879686289) (lf 1098962979258712090) (lf 11879686289) (lf 11879686289)) (lf 2072781) (lf 3211631) (lf 1125974681821151240))) (node (node (node (lf 1216014783430656015) (lf 909805195020763150) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8389107741) (lf 115455969345572) (lf 8389107741) (lf 8389107741)) (lf 68727329169461) (lf 819744752982736926)) (node (node (lf 50029859676187) (lf 7248068628) (lf 50029859676187) (lf 50029859676187)) (node (lf 13490512009) (lf 134148203773994) (lf 13490512009) (lf 13490512009)) (lf 1056893) (lf 954870335600754742)) (node (node (lf 10920724719606218129416) (lf 909809593067323414) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 65426781003799) (lf 1099009158747635780) (lf 65426781003799) (lf 65426781003799)) (lf 3277107) (lf 4563746849)) (node (node (lf 16376070325) (lf 7453376403172240179226) (lf 16376070325) (lf 16376070325)) (lf 1925283) (lf 3506553) (lf 693631310845132812)))) (node (node (node (node (lf 106663500726404) (lf 76973062012940) (lf 106663500726404) (lf 106663500726404)) (node (lf 3825655833) (lf 130849265991716) (lf 3825655833) (lf 3825655833)) (lf 16846250187) (lf 756694357259911184)) (node (node (lf 97316510998665) (lf 1107963581577969678) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325111) (lf 137447141097510) (lf 12819325111) (lf 12819325111)) (lf 2039929) (lf 878297596391964716)) (node (node (lf 10478020867438799912972) (lf 7248314388) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 44535523139655) (lf 115454224400434) (lf 44535523139655) (lf 44535523139655)) (lf 3244303) (lf 954876383787122766)) (node (node (lf 12617883788) (lf 1071939182069121046) (lf 12617883788) (lf 12617883788)) (node (lf 8120901657) (lf 9076897073632771997770) (lf 8120901657) (lf 8120901657)) (lf 3342663) (lf 74771354386440))) (node (node (node (lf 40133315338245) (lf 1098955282677530636) (lf 40133315338245) (lf 40133315338245)) (node (lf 9150418326558640242840) (lf 111055640870948) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 140203907735787) (lf 837759151089598488)) (node (node (lf 10182981059645553156100) (lf 82467935666196) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515697) (lf 1107994367903711270) (lf 1515697) (lf 1515697)) (lf 140204713140411) (lf 819750800632234030)) (node (node (lf 104464276209814) (lf 130849266565140) (lf 104464276209814) (lf 104464276209814)) (node (lf 5436465225) (lf 1098993765584617522) (lf 5436465225) (lf 5436465225)) (lf 3244315) (lf 1144034163059310682)) (node (node (lf 3288719405) (lf 1125984577425539098) (lf 3288719405) (lf 3288719405)) (lf 138003407855819) (lf 3391829) (lf 74771354435592))) (node (node (node (lf 42334217805837) (lf 675618011981463566) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222637210) (lf 945864778902454308) (lf 104466222637210) (lf 104466222637210)) (lf 13577380161132188794928) (lf 900809546141335580)) (node (node (lf 963870386419851410) (lf 108856349065236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 179225630408775) (lf 1108016358136594470) (lf 179225630408775) (lf 179225630408775)) (lf 115457138711704186634616894) (lf 954862087988478004)) (node (node (lf 3557072901) (lf 1071939182068531222) (lf 3557072901) (lf 3557072901)) (node (lf 64327135158341) (lf 1098989367538040900) (lf 64327135158341) (lf 64327135158341)) (lf 3424553) (lf 84671052791834)) (node (node (lf 32439284441139) (lf 945840589646479386) (lf 32439284441139) (lf 32439284441139)) (lf 6376087639) (lf 3342703) (lf 639588116256112652))) (node (node (node (lf 113811198713999) (lf 1098956382188896270) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091067) (lf 1126015363751493668) (lf 16980091067) (lf 16980091067)) (lf 1135043461982863572) (lf 963877533244899358)) (node (node (lf 1270064574955225115) (lf 3355787284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 181424653697099) (lf 108858899480618) (lf 181424653697099) (lf 181424653697099)) (lf 3195139) (lf 918836589504331834)) (node (node (lf 32438747504683) (lf 909809593067388950) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038939215151126) (lf 1126034055449444420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359035) (lf 5682227753418909384712)) (node (node (lf 34638307680295) (lf 9224317877447106904090) (lf 34638307680295) (lf 34638307680295)) (lf 958573) (lf 3277179) (lf 7453178237092054122508)))) (node (node (node (node (lf 2483101701) (lf 76973062045708) (lf 2483101701) (lf 2483101701)) (node (lf 8120639541) (lf 3355787300) (lf 8120639541) (lf 8120639541)) (lf 68727060930637) (lf 837759150552727568)) (node (node (lf 14161207443) (lf 78072573886478) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 7248166950) (lf 12819292335) (lf 12819292335)) (lf 16712130805) (lf 900814494413422636)) (node (node (lf 12684861581) (lf 137447141310484) (lf 12684861581) (lf 12684861581)) (node (lf 61028197523471) (lf 135247849619506) (lf 61028197523471) (lf 61028197523471)) (lf 3490065) (lf 981901277938794580)) (node (node (lf 25841409253391) (lf 9224470997635414523926) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626072694859) (lf 1108000964973789266) (lf 67626072694859) (lf 67626072694859)) (lf 3195211) (lf 74774038741000))) (node (node (node (lf 40134926082057) (lf 945832894810177548) (lf 40134926082057) (lf 40134926082057)) (node (lf 33539064422427) (lf 134148203626532) (lf 33539064422427) (lf 33539064422427)) (lf 132507191861423) (lf 954870333587488792)) (node (node (lf 1252030385236410391) (lf 1107967979624251412) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1728707) (lf 1098989367538040870) (lf 1728707) (lf 1728707)) (lf 9372076526007534436538) (lf 927848737299611694)) (node (node (lf 270365) (lf 693636810550755350) (lf 270365) (lf 270365)) (node (lf 7583965201) (lf 135247849947186) (lf 7583965201) (lf 7583965201)) (lf 3391773) (lf 1144052854756982908)) (node (node (lf 7583703085) (lf 945840589646381082) (lf 7583703085) (lf 7583703085)) (lf 1126020317460381850) (lf 3490139) (lf 74774038855688))) (node (node (node (lf 112710479093893) (lf 693632415188598798) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548349) (lf 1107994367903711268) (lf 1548349) (lf 1548349)) (lf 16846332147) (lf 981874339434151964)) (node (node (lf 84628054252200188107210760) (lf 130849265975316) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113263121064130) (lf 1126035154961088550) (lf 113263121064130) (lf 113263121064130)) (lf 140204578889919) (lf 981883685752750132)) (node (node (lf 161631833489447) (lf 82467935797270) (lf 161631833489447) (lf 161631833489447)) (node (lf 12544308436063486623812) (lf 1071972167417741380) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3309867) (lf 8657453092)) (node (node (lf 168229171806259) (lf 891797393312874522) (lf 168229171806259) (lf 168229171806259)) (lf 6376054863) (lf 3506545) (lf 693631310173995020))) (node (node (node (lf 113261375783055) (lf 909805195020779534) (lf 113261375783055) (lf 113261375783055)) (node (lf 12684992669) (lf 137447141638180) (lf 12684992669) (lf 12684992669)) (lf 2023543) (lf 774711505823563816)) (node (node (lf 102815008792731) (lf 134148203560980) (lf 102815008792731) (lf 102815008792731)) (node (lf 129207314800843) (lf 1098989367538040874) (lf 129207314800843) (lf 129207314800843)) (lf 3293443) (lf 963877535123947578)) (node (node (lf 1417261) (lf 945838390623371286) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 9224281872839343685702) (lf 135804116066455) (lf 135804116066455)) (lf 3440961) (lf 74769609424904)) (node (node (lf 65424633258007) (lf 9003083049351756234778) (lf 65424633258007) (lf 65424633258007)) (lf 958501) (lf 3391869) (lf 76968364376076)))) (node (node (node (node (lf 4630618117) (lf 945832893065084940) (lf 4630618117) (lf 4630618117)) (node (lf 12416639129) (lf 115454224187428) (lf 12416639129) (lf 12416639129)) (lf 8389500973) (lf 963877532305375248)) (node (node (lf 46731190542357) (lf 1125977980356034574) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 7248314406) (lf 17114325167) (lf 17114325167)) (lf 69827377979483) (lf 954870334929666092)) (node (node (lf 86441664369572614550798350) (lf 1098987168514752532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 131405532717199) (lf 1107994367903711282) (lf 131405532717199) (lf 131405532717199)) (lf 3211543) (lf 1144030866671910996)) (node (node (lf 61026049777679) (lf 84665751076890) (lf 61026049777679) (lf 61026049777679)) (node (lf 12765696389844703002698) (lf 1099009158747635820) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3342667) (lf 74769609572360))) (node (node (node (lf 110512261177481) (lf 1125976880844734476) (lf 110512261177481) (lf 110512261177481)) (node (lf 67624193450027) (lf 111055641018404) (lf 67624193450027) (lf 67624193450027)) (lf 1144046262788374702) (lf 734173611149213724)) (node (node (lf 100615985504407) (lf 84666958954516) (lf 100615985504407) (lf 100615985504407)) (node (lf 46734143692805) (lf 1098993765584617510) (lf 46734143692805) (lf 46734143692805)) (lf 14020102025498824900668) (lf 1080971124630487086)) (node (node (lf 24741763391493) (lf 82465922514966) (lf 24741763391493) (lf 24741763391493)) (node (lf 185823505580115) (lf 945864778902454340) (lf 185823505580115) (lf 185823505580115)) (lf 3522847) (lf 7822230230848925761582)) (node (node (lf 11879702697) (lf 1125984577425555482) (lf 11879702697) (lf 11879702697)) (lf 1794205) (lf 3408225) (lf 945830694041976840))) (node (node (node (lf 918828892453707908) (lf 78068144439310) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094074909) (lf 1071967769371164708) (lf 4094074909) (lf 4094074909)) (lf 16846315731) (lf 1144003926019784732)) (node (node (lf 12349284502) (lf 3355754516) (lf 12349284502) (lf 12349284502)) (node (lf 44535120453701) (lf 111055641018410) (lf 44535120453701) (lf 44535120453701)) (lf 140204511772862) (lf 1144013272338382900)) (node (node (lf 31338833174565) (lf 82470620151830) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761367) (lf 130849266565188) (lf 1761367) (lf 1761367)) (lf 3359023) (lf 111059332055076)) (node (node (lf 64324987412517) (lf 1071941381092048922) (lf 64324987412517) (lf 64324987412517)) (lf 8523603999) (lf 3309943) (lf 76973061865484))) (node (node (node (lf 26939175854089) (lf 78068681359374) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341807) (lf 1108019656671526948) (lf 4228341807) (lf 4228341807)) (lf 140204444672215) (lf 954855490918711336)) (node (node (lf 981886983818403986) (lf 108856349179924) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1053962173398212802) (lf 1126015363751493674) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3449251) (lf 1135009371618508858)) (node (node (lf 59926403964941) (lf 1107967979624628246) (lf 59926403964941) (lf 59926403964941)) (node (lf 135254360244374) (lf 1107994367904022598) (lf 135254360244374) (lf 135254360244374)) (lf 3547567) (lf 675614713312362504)) (node (node (lf 135802102669463) (lf 9224480007033692536858) (lf 135802102669463) (lf 135802102669463)) (lf 16174882985) (lf 3506557) (lf 891789696731217932))))) (node (node (node (node (node (lf 1335429) (lf 1107962482066227212) (lf 1335429) (lf 1335429)) (node (lf 135252682399894) (lf 111055640772644) (lf 135252682399894) (lf 135252682399894)) (lf 16644636840) (lf 3539327)) (node (node (lf 82209907429036952849072136) (lf 78072573739022) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228243487) (lf 7248101414) (lf 4228243487) (lf 4228243487)) (lf 1117028513516011702) (lf 1116999921246863400)) (node (node (lf 85835946946058649289785356) (lf 108856349327380) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 59928551661581) (lf 1126035154961088554) (lf 59928551661581) (lf 59928551661581)) (lf 3211529) (lf 1117004868713644108)) (node (node (lf 103365905588364) (lf 8781559988681230073878) (lf 103365905588364) (lf 103365905588364)) (node (lf 8120901717) (lf 1071967769371443274) (lf 8120901717) (lf 8120901717)) (lf 3227975) (lf 74769341120520))) (node (node (node (lf 9396355205) (lf 945832893065232396) (lf 9396355205) (lf 9396355205)) (node (lf 12416524441) (lf 137447141097508) (lf 12416524441) (lf 12416524441)) (lf 1648386740367253550) (lf 810737553325326360)) (node (node (lf 46732801187861) (lf 9076897040647423164430) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564849) (lf 945864778902454310) (lf 1564849) (lf 1564849)) (lf 1702428837122097210) (lf 1135001675037114412)) (node (node (lf 105014031999119) (lf 1071972167417741332) (lf 105014031999119) (lf 105014031999119)) (node (lf 130855776862350) (lf 1126010965704917042) (lf 130855776862350) (lf 130855776862350)) (lf 3408153) (lf 1144031966183538774)) (node (node (lf 130854635831471) (lf 84669643391002) (lf 130854635831471) (lf 130854635831471)) (lf 16846119115) (lf 3277139) (lf 1098953083654029320))) (node (node (node (lf 1155085) (lf 78072573493262) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 135247849619492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13577380161132323242032) (lf 810737553593761820)) (node (node (lf 819742003801809042) (lf 2818867220) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11953868503918762827780) (lf 135247849947174) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 2089087) (lf 900818892459933748)) (node (node (lf 29140078338053) (lf 909809593067274262) (lf 29140078338053) (lf 29140078338053)) (node (lf 8929206032956583854226) (lf 945866977925742660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3309863) (lf 8043735281518988918842)) (node (node (lf 16174686381) (lf 1125984577425588250) (lf 16174686381) (lf 16174686381)) (lf 1679517) (lf 3244399) (lf 1125974681821478920))) (node (node (node (lf 1216014783430770703) (lf 945833992576598030) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107381) (lf 1071972167417741348) (lf 12685107381) (lf 12685107381)) (lf 7852433461) (lf 837759151492251678)) (node (node (lf 50031738724379) (lf 134148203528212) (lf 50031738724379) (lf 50031738724379)) (node (lf 13490503816) (lf 135247849619498) (lf 13490503816) (lf 13490503816)) (lf 1056889) (lf 963877534855512118)) (node (node (lf 11879653513) (lf 82470620184598) (lf 11879653513) (lf 11879653513)) (node (lf 52232641372183) (lf 1108016358136594500) (lf 52232641372183) (lf 52232641372183)) (lf 3309875) (lf 8657600554)) (node (node (lf 16376103093) (lf 7748524308352129875994) (lf 16376103093) (lf 16376103093)) (lf 1990851) (lf 3187075) (lf 693631311247785996)))) (node (node (node (node (lf 1089541) (lf 76969169731596) (lf 1089541) (lf 1089541)) (node (lf 8120639543) (lf 134148203528228) (lf 8120639543) (lf 8120639543)) (lf 137454927306954) (lf 774708755769425936)) (node (node (lf 96766755192972) (lf 1125977980355887118) (lf 96766755192972) (lf 96766755192972)) (node (lf 12819325103) (lf 4563812390) (lf 12819325103) (lf 12819325103)) (lf 113643749955258445950812216) (lf 810742501865848876)) (node (node (lf 103914386186381) (lf 130849266237460) (lf 103914386186381) (lf 103914386186381)) (node (lf 61028197556295) (lf 7248314418) (lf 61028197556295) (lf 61028197556295)) (lf 3293455) (lf 963883583041880142)) (node (node (lf 1433647) (lf 1125982378402873366) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 9224480033421971603530) (lf 1794139) (lf 1794139)) (lf 3375433) (lf 891787497707962376))) (node (node (node (lf 40134925950981) (lf 1107962482066489356) (lf 40134925950981) (lf 40134925950981)) (node (lf 1531963) (lf 115454224252964) (lf 1531963) (lf 1531963)) (lf 132507192090831) (lf 878304192119652376)) (node (node (lf 1237015) (lf 945838390622994452) (lf 1237015) (lf 1237015)) (node (lf 104466222612656) (lf 945866977925742630) (lf 104466222612656) (lf 104466222612656)) (lf 9372081034555501134042) (lf 837765199141748782)) (node (node (lf 104464276209806) (lf 134148204101652) (lf 104464276209806) (lf 104464276209806)) (node (lf 5436465169) (lf 1126015363751493682) (lf 5436465169) (lf 5436465169)) (lf 3277083) (lf 1144034165206794330)) (node (node (lf 3288719377) (lf 84665214222362) (lf 3288719377) (lf 3288719377)) (lf 120410684874907) (lf 3424597) (lf 74774038790152))) (node (node (node (lf 9887797121270329483268) (lf 675618013994729486) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 137451705696443) (lf 108858899480612) (lf 137451705696443) (lf 137451705696443)) (lf 16175194289) (lf 918823944650850332)) (node (node (lf 1253401) (lf 111055640756244) (lf 1253401) (lf 1253401)) (node (lf 179226167279687) (lf 1126030756914511910) (lf 179226167279687) (lf 179226167279687)) (lf 115457138711704186097745982) (lf 954870335466537012)) (node (node (lf 10773132750418941878276) (lf 1098960780235407382) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 46734814781461) (lf 1107996566926999620) (lf 46734814781461) (lf 46734814781461)) (lf 3195179) (lf 1125984577425514522)) (node (node (lf 1378133375436881971) (lf 84669643505690) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6376087631) (lf 3408241) (lf 639588117464072204))) (node (node (node (lf 113811198828687) (lf 1107963581577854990) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058221) (lf 130849266565156) (lf 12685058221) (lf 12685058221)) (lf 1135043461982863540) (lf 981874339568369694)) (node (node (lf 1270064576834273307) (lf 4563746836) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 181425459003467) (lf 1098987168514752554) (lf 181425459003467) (lf 181425459003467)) (lf 3219847) (lf 927843788759089210)) (node (node (lf 163830319906859) (lf 82470620250134) (lf 163830319906859) (lf 163830319906859)) (node (lf 135804116164807) (lf 1126035154961088580) (lf 135804116164807) (lf 135804116164807)) (lf 3350935) (lf 7748263089678137262088)) (node (node (lf 65425170161715) (lf 1071941381092376602) (lf 65425170161715) (lf 65425170161715)) (lf 892997) (lf 3309947) (lf 7748326142271943819276)))) (node (node (node (node (lf 4630585349) (lf 1125976880844193804) (lf 4630585349) (lf 4630585349)) (node (lf 8120639513) (lf 4563746852) (lf 8120639513) (lf 8120639513)) (lf 68727060930605) (lf 918823943845543952)) (node (node (lf 14161240211) (lf 1071934784022282254) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 134148203626534) (lf 12819292319) (lf 12819292319)) (lf 16712130745) (lf 918828892922937388)) (node (node (lf 1302559) (lf 909835981346619412) (lf 1302559) (lf 1302559)) (node (lf 100949364644900102929465358) (lf 137447141310514) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3178773) (lf 981901280086278228)) (node (node (lf 61026049810471) (lf 9224480004834669281302) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033349713947) (lf 1126015363751706706) (lf 50033349713947) (lf 50033349713947)) (lf 3244363) (lf 1098953083654012936))) (node (node (node (lf 9740205143287027277828) (lf 9076743917160580661260) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 34638576115755) (lf 135247849472036) (lf 34638576115755) (lf 34638576115755)) (lf 140203773485263) (lf 981874339165716504)) (node (node (lf 1252047979033067543) (lf 84664811470868) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 46734412161093) (lf 1107996566926999590) (lf 46734412161093) (lf 46734412161093)) (lf 2072701) (lf 954870335063883822)) (node (node (lf 270361) (lf 693636813235109910) (lf 270361) (lf 270361)) (node (lf 1728595) (lf 137447141638194) (lf 1728595) (lf 1728595)) (lf 3473693) (lf 7822230218754297856024)) (node (node (lf 3288670225) (lf 84669643407386) (lf 3288670225) (lf 3288670225)) (lf 1794261) (lf 3539291) (lf 1125974681821003784))) (node (node (node (lf 774704907479523460) (lf 8781343811501069385742) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094124085) (lf 1126008766681628708) (lf 4094124085) (lf 4094124085)) (lf 16443662547) (lf 1080953531236483100)) (node (node (lf 84628054252200188107194376) (lf 134148203511828) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117661167575234) (lf 4563812394) (lf 117661167575234) (lf 117661167575234)) (lf 140204578824383) (lf 981891933230809140)) (node (node (lf 161631833538599) (lf 891795194289373206) (lf 161631833538599) (lf 161631833538599)) (node (lf 12544308436063486509076) (lf 1098993765584617540) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3326251) (lf 4563697697)) (node (node (lf 1482805) (lf 909811792090791962) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3211639) (lf 76968230027276))) (node (node (node (lf 113261375897743) (lf 78072573640718) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091053) (lf 1099009158747635748) (lf 16980091053) (lf 16980091053)) (lf 69826975031351) (lf 810740302842593320)) (node (node (lf 120409073901723) (lf 135247849406484) (lf 120409073901723) (lf 120409073901723)) (node (lf 981897982156300482) (lf 1107996566926999594) (lf 981897982156300482) (lf 981897982156300482)) (lf 3318163) (lf 981886984287633466)) (node (node (lf 26941055131661) (lf 82470620397590) (lf 26941055131661) (lf 26941055131661)) (node (lf 135254360342726) (lf 9002956972751445442630) (lf 135254360342726) (lf 135254360342726)) (lf 3473729) (lf 74771354255368)) (node (node (lf 65425170161703) (lf 9076870025646728658970) (lf 65425170161703) (lf 65425170161703)) (lf 565285) (lf 3416479) (lf 76968632811532)))) (node (node (node (node (lf 2483200005) (lf 76973062111244) (lf 2483200005) (lf 2483200005)) (node (lf 16711622839) (lf 7248101412) (lf 16711622839) (lf 16711622839)) (lf 7315497005) (lf 734172511369134104)) (node (node (lf 29138736029701) (lf 909805197302775822) (lf 29138736029701) (lf 29138736029701)) (node (lf 17114325151) (lf 130849266237478) (lf 17114325151) (lf 17114325151)) (lf 69827377979451) (lf 963864889196724268)) (node (node (lf 86441664369572614550765582) (lf 945866977925742612) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 131405532684431) (lf 945866977925742642) (lf 131405532684431) (lf 131405532684431)) (lf 3277079) (lf 981902377450422358)) (node (node (lf 91277957943850287122137102) (lf 84666959036442) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12765696389844703002650) (lf 1108016358136594540) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359055) (lf 74771354402824))) (node (node (node (lf 756688309946753156) (lf 78067741655054) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 32439015923739) (lf 115454224400420) (lf 32439015923739) (lf 32439015923739)) (lf 1080995317913600174) (lf 756694358065217564)) (node (node (lf 118208171548823) (lf 891797393312530452) (lf 118208171548823) (lf 118208171548823)) (node (lf 4899512325) (lf 1108000964973576230) (lf 4899512325) (lf 4899512325)) (lf 16980599029) (lf 1135002774548742190)) (node (node (lf 3020234789) (lf 82466190950422) (lf 3020234789) (lf 3020234789)) (node (lf 185823505596499) (lf 108858899480644) (lf 185823505596499) (lf 185823505596499)) (lf 3309861) (lf 7600878309163263246382)) (node (node (lf 11879702673) (lf 84666959085594) (lf 11879702673) (lf 11879702673)) (lf 1745101) (lf 3473761) (lf 74774039003144))) (node (node (node (lf 1171471) (lf 78068681310222) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 1098989367538040868) (lf 8389107765) (lf 8389107765)) (lf 2007157) (lf 774708756708950046)) (node (node (lf 12349284488) (lf 4563714068) (lf 12349284488) (lf 12349284488)) (node (lf 40136939708425) (lf 115454224400426) (lf 40136939708425) (lf 40136939708425)) (lf 140204511707326) (lf 837769597188259894)) (node (node (lf 22542605918217) (lf 1107967979624382486) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106488855) (lf 134148204101700) (lf 48934106488855) (lf 48934106488855)) (lf 3522863) (lf 134148203511841)) (node (node (lf 64324987412501) (lf 1098962979258925082) (lf 64324987412501) (lf 64324987412501)) (lf 12987084340326780502048) (lf 3408249) (lf 1125976880844013580))) (node (node (node (lf 44531361898505) (lf 78069889318926) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 1126034055449444388) (lf 4228341791) (lf 4228341791)) (lf 140204444672183) (lf 954870334661230632)) (node (node (lf 981886983952621714) (lf 115454224252948) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1679437) (lf 134148204101674) (lf 1679437) (lf 1679437)) (lf 3482023) (lf 1144016570873266234)) (node (node (lf 59926672416805) (lf 1125982378402545686) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108003719927611542) (lf 1126008766681940038) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293509) (lf 675614715459846152)) (node (node (lf 135802505322647) (lf 2818883620) (lf 135802505322647) (lf 135802505322647)) (lf 16711753897) (lf 3539325) (lf 909804095509135372))))) (node (node (node (node (node (lf 1335443) (lf 1125976880844144652) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 115454224154660) (lf 1515577) (lf 1515577)) (lf 16846282987) (lf 734170311808974864)) (node (node (lf 79724190736521) (lf 1071934784022134798) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341871) (lf 134148203560998) (lf 8523341871) (lf 8523341871)) (lf 1144050661371592886) (lf 1134999476013858856)) (node (node (lf 10478020867438799962132) (lf 111055641018388) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758980237) (lf 108856349327410) (lf 13758980237) (lf 13758980237)) (lf 3244301) (lf 1135019267223158860)) (node (node (lf 12617908397) (lf 9076707893861119770646) (lf 12617908397) (lf 12617908397)) (node (lf 5973385241) (lf 1126010965705195594) (lf 5973385241) (lf 5973385241)) (lf 3260743) (lf 74769609555976))) (node (node (node (lf 1122313) (lf 76973062258700) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 4563812388) (lf 16711622825) (lf 16711622825)) (lf 1648379043718479918) (lf 878300893584719896)) (node (node (lf 46732801122309) (lf 82465788182548) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548473) (lf 108858899480614) (lf 1548473) (lf 1548473)) (lf 1702429936633724986) (lf 1144008874291871788)) (node (node (lf 855771350710796430) (lf 1098993765584617492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1071970524325265550) (lf 115455969345586) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3424537) (lf 1117012567442522202)) (node (node (lf 130853696299150) (lf 1071941381091786778) (lf 130853696299150) (lf 130853696299150)) (lf 14698504347) (lf 3293523) (lf 1107960283042988040))) (node (node (node (lf 24740957921293) (lf 1098956382188765198) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393243) (lf 137447141310500) (lf 138001394393243) (lf 138001394393243)) (lf 111225898279995991998988336) (lf 819744752848519196)) (node (node (lf 963857191877664914) (lf 3355738132) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1630279) (lf 137447141638182) (lf 1630279) (lf 1630279)) (lf 69827243729007) (lf 918833290969448500)) (node (node (lf 3557138469) (lf 945838390623109142) (lf 3557138469) (lf 3557138469)) (node (lf 8929206034056095482002) (lf 111057922768964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3326247) (lf 9371873843126332932172)) (node (node (lf 16174686377) (lf 84666959151130) (lf 16174686377) (lf 16174686377)) (lf 2072733) (lf 3285391) (lf 639588115316588556))) (node (node (node (lf 96217938927759) (lf 78072573624334) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107373) (lf 1098993765584617508) (lf 12685107373) (lf 12685107373)) (lf 139104933028021) (lf 878304192522305566)) (node (node (lf 50031738740763) (lf 135247849373716) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663051) (lf 137447141310506) (lf 1663051) (lf 1663051)) (lf 1056881) (lf 981884785264377910)) (node (node (lf 12416524425) (lf 1107967979624415254) (lf 12416524425) (lf 12416524425)) (node (lf 65426780905495) (lf 1126030756914511940) (lf 65426780905495) (lf 65426780905495)) (lf 3326259) (lf 7248101409)) (node (node (lf 1499191) (lf 9224263834251578359834) (lf 1499191) (lf 1499191)) (lf 1990819) (lf 3219847) (lf 693631311784656908)))) (node (node (node (node (lf 872488965) (lf 76970377691148) (lf 872488965) (lf 872488965)) (node (lf 3825639465) (lf 135247849373732) (lf 3825639465) (lf 3825639465)) (lf 7584194637) (lf 878297594512916496)) (node (node (lf 96766755176584) (lf 891790796243107854) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325087) (lf 108856349179942) (lf 12819325087) (lf 12819325087)) (lf 13872528070710259286072) (lf 878301994438541356)) (node (node (lf 10537361549) (lf 134148203773972) (lf 10537361549) (lf 10537361549)) (node (lf 43435743043599) (lf 130849266237490) (lf 43435743043599) (lf 43435743043599)) (lf 3375377) (lf 981897981551394894)) (node (node (lf 26941189349415) (lf 9003083047152732979222) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232909905995) (lf 1071972167417954386) (lf 52232909905995) (lf 52232909905995)) (lf 3424585) (lf 909801896485879816))) (node (node (node (lf 22541666230281) (lf 1125976880844406796) (lf 22541666230281) (lf 22541666230281)) (node (lf 33539064487979) (lf 7248166948) (lf 33539064487979) (lf 33539064487979)) (lf 140203907735759) (lf 918823944382414872)) (node (node (lf 47830836387863) (lf 82470620020756) (lf 47830836387863) (lf 47830836387863)) (node (lf 1630403) (lf 111057922768934) (lf 1630403) (lf 1630403)) (lf 9372081034555501134010) (lf 900815593925050414)) (node (node (lf 104464276177038) (lf 137447141638164) (lf 104464276177038) (lf 104464276177038)) (node (lf 5436448841) (lf 130849266565170) (lf 5436448841) (lf 5436448841)) (lf 3293467) (lf 1135039058432458864)) (node (node (lf 7583703087) (lf 84666959052826) (lf 7583703087) (lf 7583703087)) (lf 138003407855771) (lf 3359063) (lf 1098953083654062088))) (node (node (node (lf 86321394720901) (lf 693632410356760590) (lf 86321394720901) (lf 86321394720901)) (node (lf 137451571470490) (lf 1071965570347876388) (lf 137451571470490) (lf 137451571470490)) (lf 16175186096) (lf 954852741669879836)) (node (node (lf 13745439023113) (lf 115454224138260) (lf 13745439023113) (lf 13745439023113)) (node (lf 179226167328839) (lf 1108019656671526950) (lf 179226167328839) (lf 179226167328839)) (lf 115457138711701987074490430) (lf 963869287243235380)) (node (node (lf 30239724216359) (lf 1107967979624366102) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158293) (lf 1126010965704917060) (lf 64327135158293) (lf 64327135158293)) (lf 3244331) (lf 1125984577896005658)) (node (node (lf 168228903354419) (lf 1098962979258777626) (lf 168228903354419) (lf 168228903354419)) (lf 8523604059) (lf 3457393) (lf 639588120148426764))) (node (node (node (lf 95668115996815) (lf 1125977980355772430) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685058205) (lf 134148204101668) (lf 12685058205) (lf 12685058205)) (lf 1117027414004367540) (lf 981891931754414110)) (node (node (lf 1270064576834289691) (lf 115454224187412) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 181425459019851) (lf 1107994367903711274) (lf 181425459019851) (lf 181425459019851)) (lf 3227907) (lf 954865386523361338)) (node (node (lf 163831125213227) (lf 891795194289618966) (lf 163831125213227) (lf 163831125213227)) (node (lf 118211661586583) (lf 7748542346939895201862) (lf 118211661586583) (lf 118211661586583)) (lf 3375425) (lf 639585918440816648)) (node (node (lf 30239992635415) (lf 1098962979259252762) (lf 30239992635415) (lf 30239992635415)) (lf 892965) (lf 3342715) (lf 693631315676971020)))) (node (node (node (node (lf 1409392645) (lf 76970377756684) (lf 1409392645) (lf 1409392645)) (node (lf 12416639157) (lf 108856349114404) (lf 12416639157) (lf 12416639157)) (lf 62129722466349) (lf 954852740864573456)) (node (node (lf 115459056910483) (lf 1098956382189158414) (lf 115459056910483) (lf 115459056910483)) (node (lf 17114325175) (lf 111055641018406) (lf 17114325175) (lf 17114325175)) (lf 136905708437688) (lf 927836092177694764)) (node (node (lf 17044242358287) (lf 945864778902454292) (lf 17044242358287) (lf 17044242358287)) (node (lf 131405532717255) (lf 108858899480626) (lf 131405532717255) (lf 131405532717255)) (lf 3277077) (lf 1117009268907638868)) (node (node (lf 61026049810447) (lf 84664945770522) (lf 61026049810447) (lf 61026049810447)) (node (lf 67626072694811) (lf 9003083080138081812562) (lf 67626072694811) (lf 67626072694811)) (lf 3260747) (lf 1107960283042971656))) (node (node (node (lf 84122371432581) (lf 1098955282677858316) (lf 84122371432581) (lf 84122371432581)) (node (lf 67624193450035) (lf 137447141163044) (lf 67624193450035) (lf 67624193450035)) (lf 140203773255855) (lf 981891931351760920)) (node (node (lf 1252047979033116695) (lf 84665214124052) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 5167980613) (lf 1126010965704917030) (lf 5167980613) (lf 5167980613)) (lf 14020102025499227619388) (lf 963877534318641198)) (node (node (lf 270353) (lf 8781343815899115896854) (lf 270353) (lf 270353)) (node (lf 50033618231379) (lf 1126034055449444402) (lf 50033618231379) (lf 50033618231379)) (lf 3490077) (lf 7896026204447548293148)) (node (node (lf 7583703057) (lf 1071941381091803162) (lf 7583703057) (lf 7583703057)) (lf 1794253) (lf 3318163) (lf 891787497708224520))) (node (node (node (lf 918820095555379332) (lf 9002704740385986658318) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094124077) (lf 945866977925742628) (lf 4094124077) (lf 4094124077)) (lf 16846348531) (lf 1116982328255512604)) (node (node (lf 101715094462601) (lf 135247849357332) (lf 101715094462601) (lf 101715094462601)) (node (lf 117661570228418) (lf 7248166954) (lf 117661570228418) (lf 117661570228418)) (lf 140204310388927) (lf 1080962877555081268)) (node (node (lf 1384489) (lf 909809593067290646) (lf 1384489) (lf 1384489)) (node (lf 16443416787) (lf 1108000964973576260) (lf 16443416787) (lf 16443416787)) (lf 3391789) (lf 8657600548)) (node (node (lf 31339638579221) (lf 945840589646626842) (lf 31339638579221) (lf 31339638579221)) (lf 6376054815) (lf 3252619) (lf 76970377510924))) (node (node (node (lf 1187857) (lf 1098956382188912654) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1108016358136594468) (lf 1564735) (lf 1564735)) (lf 1684412239320891446) (lf 878301994170105896)) (node (node (lf 837756402579759250) (lf 137447141097492) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1053955576194228418) (lf 1126010965704917034) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3326211) (lf 981891933633462330)) (node (node (lf 24741897609229) (lf 1071939182068793366) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211594469526) (lf 9224317901636362715206) (lf 118211594469526) (lf 118211594469526)) (lf 3506497) (lf 891787497707831304)) (node (node (lf 65424633159703) (lf 9076897047244492931098) (lf 65424633159703) (lf 65424633159703)) (lf 16712081609) (lf 3441021) (lf 76969169682444)))) (node (node (node (node (lf 4630683653) (lf 1125976880844259340) (lf 4630683653) (lf 4630683653)) (node (lf 12416622761) (lf 130849266024484) (lf 12416622761) (lf 12416622761)) (lf 68726792233005) (lf 756694357796782104)) (node (node (lf 46730922074117) (lf 9002956941965119864846) (lf 46730922074117) (lf 46730922074117)) (node (lf 96718788214909369626001440) (lf 134148203773990) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727731871803) (lf 981879287706239020)) (node (node (lf 87421577519247) (lf 111057922768916) (lf 87421577519247) (lf 87421577519247)) (node (lf 130855776895174) (lf 111057922768946) (lf 130855776895174) (lf 130855776895174)) (lf 3293463) (lf 981902379597906006)) (node (node (lf 131403519221903) (lf 891797393312612378) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569931) (lf 1126034055449444460) (lf 14698569931) (lf 14698569931)) (lf 3539279) (lf 909801896485896200))) (node (node (node (lf 900803498022609028) (lf 78068144308238) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 67623924949035) (lf 7248314404) (lf 67623924949035) (lf 67623924949035)) (lf 1144045712696787118) (lf 774708756574732316)) (node (node (lf 100615985488019) (lf 84669643309076) (lf 100615985488019) (lf 100615985488019)) (node (lf 5704884293) (lf 1126015363751493670) (lf 5704884293) (lf 5704884293)) (lf 16980598973) (lf 1135014320159031342)) (node (node (lf 29139809902597) (lf 82466727821334) (lf 29139809902597) (lf 29139809902597)) (node (lf 8929206034056162730178) (lf 1071965570347876420) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3211559) (lf 8043618181331607306286)) (node (node (lf 16174686383) (lf 945840589646413850) (lf 16174686383) (lf 16174686383)) (lf 2072789) (lf 3514795) (lf 1071931485487398920))) (node (node (node (lf 43432789811215) (lf 78069889269774) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094009373) (lf 1107996566926999588) (lf 4094009373) (lf 4094009373)) (lf 68727597867061) (lf 783715955963707422)) (node (node (lf 1269787) (lf 111055640772628) (lf 1269787) (lf 1269787)) (node (lf 99135164195684672269221896) (lf 7248314410) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140204243271870) (lf 900819991971561526)) (node (node (lf 26940786663433) (lf 1125982378402299926) (lf 26940786663433) (lf 26940786663433)) (node (lf 65426781003847) (lf 135247849947204) (lf 65426781003847) (lf 65426781003847)) (lf 3195187) (lf 134149076582436)) (node (node (lf 64324987297813) (lf 1107970178647883802) (lf 64324987297813) (lf 64324987297813)) (lf 1990891) (lf 3424633) (lf 675616914483101708))) (node (node (node (lf 82208726765350394861289480) (lf 78072573673486) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8523341883) (lf 1126035154961088548) (lf 8523341883) (lf 8523341883)) (lf 140204310192311) (lf 963877533915988008)) (node (node (lf 1286173) (lf 7248166932) (lf 1286173) (lf 1286173)) (node (lf 59928551710789) (lf 135247849947178) (lf 59928551710789) (lf 59928551710789)) (lf 3514795) (lf 954875282128011340)) (node (node (lf 59926403915789) (lf 7453376400973216923670) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973401685) (lf 9224444002425929318470) (lf 5973401685) (lf 5973401685)) (lf 3342661) (lf 693629111821877256)) (node (node (lf 104465954168982) (lf 3355754532) (lf 104465954168982) (lf 104465954168982)) (lf 16644964552) (lf 3359103) (lf 945832893064970252))))))
set_option maxRecDepth 524288 in
private def p22095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3c16745b788f20cf4262838d096514060988500820b04cc08245b5826616e21c3c3870ba516c60998c5a8b5b04cc60a41af89ce06ba16fc32f05bd169e2718c608af713942da456d89ce313a248c4e50921123e272848e821304cc08441078266041a085c1330215132e27084ca899b1384266407f826e01fa040c13701011236272848c888b139c222444389ce110a225c4e70895034609a80d081a704d406944b789c612da25dc4e3097512e627184b88abb15ec2ae44f78ada13da2b3c56d0acd14862b685208a3315b428c452f8b6e14ba28fc5b70a3d15662e885588b1f17842d645798bc2163a2bbc6010b6114b62e3852c8a2f171c28b45078bae141a282c5e70a090f762de83dc89d316ec1ee429f8aee0a7a000c4e9000113de27b800089d713ac00041198262046208dc1310235021609b8084823b04c408e4083826e020a2b9c4e718a10bde15882f686870acc1a1434185660d0219fc2b3067d0b5615782d485a70abc169434585660d121a3c2b3068d0bee15882fa85eb0ac417a42f985620be22a5c29f0ae617842a5456f83a6158c0b7456b853e0f742e08578848b0a7c122856b0add16962b7829e87b30cf42d085a50b4e179c2e385b70baa165c2b2847908ee0bbc0e783d9099a084c61b4c9b853e15ec2bc4c2583a605c42b1cc250ac5326608f8070992f0c7416b4c95810e0162637c09118dd324e18e8c6899230bbc5facc21067906a61af839317e9069e0d382a50351323e22a83e88ab718042ad45ed88b60fa22ccc4a70bda1662278c4f10001323603c80629917008c2f14c89872e0cea643c1e706b62ffa286c5b70a1932161b382ce8c070e5c19e44ef89de00022ecc5c70bb117ae2e385ea8b7f0b3c5da854c8b6716cc2df860297f72fec0aa4c7b98f60b3a63ccc790b0917162eb85c499070e4c640cbcb05dd31fe1cc82ee98fb09046234c7b8b0a131c63cc5d70b8a10a263bc15518eb13cc2a24c73800205c42a784ee98e3024408f80ca98df047c07e4c6d859e160e00085830bce13aa5fec5e717f931ae263842898d3047c03a45c38bce170a633c30905dd2ffe5ff815498cb0d6c1674bc7978e05ba5e4c1170a1701940008bc90a15318e0e1808c8893109c1758bc50b91111e2738448835f06bc2234c6184c612e262fc5390be131761fb83f9008114461ee851102390b7e1c182b505bd14ee099825901ca041a280c119073a140429d4c0583b6077c47d40e9800230140744c53832230422e9c09b18a5144e2e985bf0a25020e0db8333010516e62dc8c590975316e13184bb020e31662fd85378b7e14da62bc45107d1315615783e897670abc0498455176515d62ba844a870b090c0b740d5870a04cc10a809b01aa14940834c53826a314a2f1c0910015149e14f80d30ae6178429345698c0215a2294c5e30b7e14a2627c1af089516e6131810a8b6b117c62745118a7216e227ec4fd0a21140628085b48a73180429c4c5381aa14940854c0f8bce17522fac33917be073a2abc543179e073a299cc0f0aad149629985f50a49173e27e85ce8b2317442c84c51836e0ccc2254c4f84ba12ea2f9c5f50be515f62db857c989b304c2ee4c4b867a312600085a50b8e13c22f2c11f01f1140e2f28502988f07bc2764c4586de0b5a621c095001516ae1c9833a86ab0f742d5835498830acc1bb45df853e177c2b94c3f85160ab261ec45307d12ff62c182cc85e30bc419045718ae20a7a2aac55517fa0b2a61bcc37053d30ee22b848097b708fc0e945c18a02170228dcbdb0a35177e24784fb89f6177a082c4ff020916ae2dd85f50b5530e62ac85d10bf130de2b785ff8c0217fa61ac5e70a3530ce535839514c130c62d1852b8bae14aa617c241101930b61208ad49857115c1f444ff8a6e0a7c27f85769853004400a88dc97e32fc428d4c278a5a30962e3855098470bb4610c5950b4517b62db85ec982b098c60a4c1f80ca150460ec5d70a1515ae300856a9837101c1f44c1989a2122216bc2af05ad133e27083d9099d305e27084ce982b138c14f810b0ae2304e2fa85329823139c2248575853e173c2e88574981f17d42e64c0d8b4617a62eb85e88b5f18042d7459d8c0216725e3cbc705d92ee60c98bb902d9302e2a1851d8b8e14725fdcbfb059516262db85889813064c0b84c07802e2fb40008c05979214aa27cc4f90aa913d62a984f3800213d42794c0385de30065e381708a8f13e42a34bff8a8e0b3c5fec4f90b1514262f3850889db13b40aa4bd583e22f545f74bfb8b1216dc2a24bf98b260bba5fbcbf3059d2fd6167833d17e7160c5f8c5e70b4116562eb859497df07c40e945158bca14525f6c10101d92fae0f8835f17c12fa60e88bdf06752f9e2db85a697cb171c2d24be3832a05b25f0c33d03a62f7e2d385b70ac92f760cd815497b7179c2af4bd98202005c055453f82a613b629f84ed0abe074a5ebc1cd17ab05545d5855e97a7073c2af84ed0a7e054a5e8c1db03a12f3e2e38562979b0bb45e5c0010b2a2f262eb84ee978f154c5e2c5b70b312f0e17f82ec97830c341778bbf859e2ed42c94bbd847a074a5ddc08700e52ee62a684ed0a7e05425dbc55302e12ed62f385828a9f175c2a74bb386de0d1a5d8c195174e2ebe0aa8bad8a9a2eae2f3853e97530c341674ba7832a05c25d2c19502a9) (ReplayFast.packedGroup 6 0x2dc16785210b15352e26884809a930eac17c4d4785fe0baa6a2c1ef1a35350e2038c3c870302641c080d09a83012c20f810918b212e269fc0bb01b511fe14b847f09b522e61b982d684a30edc1de8344849f08fc12188b883cb093c150825083c7079415381e29a7b0e3418482fa9a7732cc0e94d39855e002a69bc17b02d9133614484cc9a6b335428e80b29a6702541d780f89a63021c01f40838212020c27e85349a5f17a42a7816f083e1292696c24302e134ae0f781ce9a5308fc6124d278732090c6014c9580463252692c3950675348e1d682f88a1b14340324c6183e22ffa600cc0105d52ede6308bb69a43159c5e84cc5998a0baa68fc19b02a115ce2b985130105347607b804f00dd1af61c986bc9a3731d40a94d19853204b268bc45b075e02541a245838b060b2a201c2d9080534560de808e9a27122c23b4d11861a0baa687c1951a153436186840e9a1708f43974d098622065c2074d078be615c22cac16b03a1105e2e285950a9e0c440cb841702d9341627a816e9a070d6c680c3af012a335a67fc1f303a5310e1598c4299fb04ac03a4cfb83e2073a67cc4f502d933de18182ff102d33d60ee8ca299e70d2c4724cf18bb2150a677c4fb092133b608a80b699d70d7c1664ce987da2a72102c1f7194d01360bd804c80530fbc102802907da28e4186840f032a2802673cbcb0b06339a662ccc50b35105e1758417084d33361ad8ca6805300a41f7820507da28040ca840f0612311416982d712820b8c1ad81f7199a1e2a20ec23d1849104600a8784881f1044207841d084e05b427c85ca99cf0c345d4859105dd33761b78cdc99c300542774cdd8742335a659cbcf09e1313e627801500222322627c78b003e1dc2314c45b07420d122b1c05919c2015a1ecc16f06f7158c0e8420587de337465983ed005229041f684071472116c15983e9040a289c0f8837b071a0ebc176899d083a174a1bdca2703e2001c203847319ae0d6c4648c4f0abe2fbc0e784eb19ca08b404e899d01fa0dec06180bd0c51081622d82b3080e0fa42c98597179e08141ad83d9189d08160038cd7075e289c672899c80530fb41f7802884070814151820299cb08f45f74ce3803e231a627cbab189e0552670c273030d313e0c68c4e99bb0fb41f7802907d6290422d82af080e0fa40038cdd1485337e22d8cdd87420d5c1a2450187a21402014c029147916461c6835b19ad0f76170859107b9336e00383e899b3007446e4cd788b60d1a282c0cf09d6141401a4cd5802213c2669c30d05d6164c668cbb51751333e1778cc198420cea65cc3eb10d5321664282ea975f043c07c450d8a1a154a2f3cc49067100a60148cb307de331c0ca8cb919820fb420883090622217c1ec830d14720b4c171878b175e05c411685e7128207dc666cca7119133060ca835b06be0fb451c82d70612104265cccb300520fbc663819519821074207816d0a9a154c2e18be71972109a660c195083a103c0b68cc10a99331e1f68a40889306f40d2441185d611242cd8411198b13e40b64cc19756170c0aa8475084932166428596997f065c0b64c8597ca0ce25fac01309e516de0fb8154831f30d405b40299966063c1f7840700520fb41f58a4308a616da397c1f11849179e2f3899d18de0e3435ecbf505d916de51381f1198100a60c7802907de101c1ad835f07da0fac208841b1472290c15782d708a60fa425e872f08661af20c7c02907de101c19a8473031a064c0b585b7190a02b41f6818f147232fc5134c85880e0fbc01485b702d606346428cbf19270fb45134c8587de00a42db8193031a0fb420e894110be28e42f38c928b6f064c1ad835f198a331a014c3ef005207dc65d81f706c602b4203833508e606340c983ed07d6217c5218453031e28e4627854d0b4205bc11685b70bb6162428f8c85016e332e1848cc9822a01d20c7c379198900a61f78029031e05b42a68bab02aa0fb41ecc1f1144d063e1af84210932064c0c8818f07da250442f83d9144d146e1c682ee87b31d543ab81f10ade08bc116823d07b226741c68c6e80530fbc2038029199205b42a68553181e2f9c1f683eb1486114c51381f10a3615ba664ccc7032606341f6894110be0c74634899d144e07c42e94c9399262672014c35b198e0b5416b8cc505c60c240c983ed02da1e2c2a685530a122eac0318151005213ca663c3ed1471331616b831d19870fb442f4cc182aa30942a28543045a2f9c2ec85b6997f07c40e9855f189f2ed46078c4f059d32f60c9815499772ebc0b64cb985d20cf265bc40307fe089c24b4cb587de280a659c3ef19630fb45004caf8042004c3ce4cad832605b25dfc30f177e0baa655c2cd19532fcc19c4ca7819e0044652c0b50a3a13c2651c4f30aca073a650c4f70b360baa64fc01109ed092608f806e848f091c1244c9d839e028419c424984920ab22eec5dd0be612da630c01109e5316e1a481d508dd31463bd80151281313e1848479098a10fa611c2ef182b0d6c5fec30905ad18061ca82d305aa0c241ad82ef184216ea2f3c395184616ea2f0c34f03ba17d22ebc18d02d9175622984bd0961174e11e856e8a3708b42db40a797fa13aa04fc0a7013e073c28d80b48ba30abc2f145c786060baa2e0c395047a0bbc0e985670b3516f621f838d18cd16ee1ca833c8b73)) (q (ReplayFast.packedGroup 6 0x256e1f6895a9a4b0e5455b48e991d20d3472b8ab7156630860ee8db291d323a446f88e5072e0bbc6108d249a9b0fb400480071d1226d455c8aaf11c6256c6a68e56936b0fb44ad809113693a6e0e18dca9d33002400382d103153a5e1218c0899f7159c67d4e95892639f474342d185a2315a749c1171d233a4427845d382f2174a726c1171c9a13c2168c3df07fe124c1688e3e87ff124c1ff8405038e113a748c51d016d3a3e0cb8c729cd30dcc7344e8d86c62f7c67f4e8b88a23a1a744c40b18553a1e249846e9a9b0c2445c442d8012001c62b842d086a11441ff84931a993a1624984809d07064c6944e8187320bb273fc1f11b3139f61df846c9cf712f42364e79863a062a73bc23f137539d618c818a9ce707dc0a94e3f890a38fc24044df8522137a723c40b1c8d370e2048dc29cdf12d47374e71847a090451245ed881617b2737c1d508e12ec611e81ef176139b625a846c974f07bc63b44f589ea2e9a735c1dd14a139a66b084889ccf13d46044e6583de328a731c19b00c91ffe00d87fe9cc307740e74e5f822e08f4286416d82f205b2477c35111dd2f260cb8bc8867f0e841ab833e9cbb0db416b4e5b9c0a074a2ebc1730bad39661ca85a90b36308c2dd4e57872a0bbc6108d829cab0ec417c4cad89e632b2728c1791ca1394e04380569c8f0e947234e51832e33e2727c0ef0162074a726c52d01dd392e17186008bb72f9c2ed4e49847a2e9a723c30705f139160f78bdc9c8706542764e4182f237b271fc29709b936c60f98d989acf359c18c8db097870e545e14e3d851e04aa71dc0191c7300743eb4e379c6e025404989309c6f268c04889469c6b28f404989409c670bf464a4e31928202444ce4e2f812a02444b94e2d9156024c4844e2b92c2024c56e4e2993ae024c4994ccb831a332a2adc55b0339389e11f817081a7123c29480d29c4b229c04988ce9c47248c04988ae9c4302544674e1f95f202544e04e1d94c6024c4a44e1b94c602544d24d258696349270cc59b1a21385e010801b0ff9385670887f89c1b006c7064c6586123192709c4d10965384600c80171191383e0ef8b309be337c42444e0d803e1f525ecc1df17b12fce6e88bf31ac537de279823d1bed382e3fa801b142923ce1a688f29c130d341a5892c91e70d2c4794e07933a007445d4e0581de14bc2b24e03944e007447c4e01921e00745214ce38042338a6ffc021003e230a6fec021003e23526fdc3b105f537e60ec88f09bef154c0b74cad8aa632b26facc1d00c937ce57389e1047a2c526f8c4c50851063e0c7855e9bdf021c02a4ded847a05ba69ecc6d1a7a312a6dec58b0b5236f26f5c8bf012222ba6f4cbb519d5379e16e82ca8bdf159c2f74d8989ee36242d4833a9bcb0d840534041810e000c0204de386a22e422bac3950ae9378615082a51b4b061c02c40419a6236940204ddf81b600f26eec013003a1dd26edc361059d37660ca8cf897ef0d845fb8d629baf021c6eacbbb00e2374e14c812a9ba30d841664dcf86be0b3a02cc055078a01626e6c35b1b75372e136818697bf2f7c19c488985ba0b32423c4d109591cd61a183b5068d036606c87349083210442381d91111372626284829083076c0ef884097d30e5411e8be89b8f13442414dc5872a0bb25f8cbf10169370e18b82fb05ef0edc17b4dc184862e9a6dfc3b5077a0be2695c1db1a5536f61678d3d06793616184818a9a9336146a44dbb85c60b525e6c395179936e61b982d497a308f46598bd09b6f074c25381e7098a12226dac241072e2f826d9c241072e2fa26d8c3b705f536be18b818a9b5b0d842f3457598920cea293c1350a4d04de09b85748bbf04d42ef45b584c616d21c0c4071855084610883809a8309846a04d31804634c22d8c4e30b61123e1c5848e9afb101c6be448d8716123269fc21b1a7d35262058d489833115c60c4d4b88ae352a061c295018536ae14e84da825f0a740974da98452036a6d3c38d06b60d1a6d2c22501b5368e189819b17fd36861b382cc9b3f06e40d145698526068a291c2ab055207820fcc0d303f215a4291448f842a123a293c38b042a149a2bac1b7066615d26cec39518952f665ec85150001366e22c836d068d360618d8d809b33131c23c43ff89260ffa200c493080132a665482ce9b2f0d7c6304d95831a01ba2efc2150716177a266c3db099917762ee84909b2709041cc8c7f098e16626c8c3b70ba9363e6c788d5069a290a6c7c34b069e23226c6c197084d030e061812a9b1709b40f0450d8a1a05c26c4c4f10a2e2f3c05580e503a1361e0c486948bcb000c2f24d8588b609426c1c34d0675360620482fa9aff008c0054c0d867630342524d7d89a210e26bdc36103de17826bcc36103de2f826bbc2d902ae10126bac49308d935ce13184b685a7124c202418b85c60b4a0c4c1890552062a6b8c30f18d935be0dd81bf0801111e0db8333088d35b615782b1085e0c7a33bc217043e19da6b5c2b3055e0dd26b4c2af05620c82246c2150919359e18c82f69acb102418d82f69ac70d8419c4d61853a04b2035c1bd00d60232667c393199d206667b88189abf09bc02d4d5d84d201526adc393192135661d58cd69aaf0c441774d55869a231a6a9c295018604ba6a8c30900ee01ca6a7c1c104ce0ab26a6c2d10901146628c85a88a43) (q (ReplayFast.packedGroup 6 0x102c1fa8009000e0aec5bd4c0d87da3ac25efc3f51da2280c1fa8ed1142e040c2058009000e0fc45288d431856293c6878a5296f730ac53842bb86be2f7c6728d3d057637a42af42c5976a2eac16582c502a12de61af8d3c83573bbc0d548e388163952457c40b1bf506ae1688ed11cde0fb447181ab069a3b4445748e382063b44004800707020fb45758b791d562a9a457ceb516f50b4661c8361181a179a115c1670455040e08188e305a20fb474c42d185a222bc00f834d1b5922be47188ae9dab11dc16c848b08090b4616888e39daa007c4714eef803e3b441f682c3057a2fcc48c4ed59daa040c75c4ed591c60d346d683f51da237ae1f68a4c816704c409a80b291c7040c1f68deb07da23fc0d58ed50aca0fb477a823f03a607bc4714ed58b122f9c6e882b91ac506ae76881aa8207040c1fa8ec697bf0d7c5ef8ce498730b0c15e8bf296fb0fb456342d19da20fb45be410385a230e41f688ff07e20fb41fa834d02053ab62048c5698733b54168cc391d5a0b4261ccc391de20e5c1fa8eef072e09045f5845d11ae0fb42288ef306760d241618de59bca13c26bac4511ae93bd61f688f09de709042d185a90a5617a477684a509c616d40764ef187e20e5c1fa88d51ddf007c7524eed803613da775c3f107da2bf2543c3f1150d2bb61f68ac295531144249846a93032bb44c08ecd155139be1f68b169bcb2f3c2f58de503a130e67688c390355379673784a498730d3476883f507da0fc40818aea981b0ae46f241ab87da2462081c3971912090c2d18c0d0a56153c5f680ed1a5a05bc08181ab097630e40c14ee9872a2bda5b9c39716e53b4619a8ed09dcf151468f45db86c6176a772c34d0ae93b8e2ba8b1e9dc30fc45194edf87e20fd45194edd872a0bba76dc4f514093b6627b8e589daf11442498e3e8bb707dc2ed4ed587da2b5a769c3931b053b4606c83f51d830fb451744a78bde129a5fecbfd18d503661fa80d8880732cc67240d981b20bca162c157080503665cf834d003e3abc06c82c51d823ad61b185e6858b0fd475f8eb507da3b44162856519ca2872162c3ed058a2962768c34d003e15d2767c2411a753b3611e8d3a9d970fc45064ec987da219a073c36303e613c4625851d179e02dc0738cfe9d5b0d347568c889d8f0fb45394ec587ea0fb41f88a6e9d8700240038d429d830fd475fc3ed14e115f61f88a7a8883065c69642d58882109a162c34d003e0fb42be8be71b06322419c838d06b60b5416c82c505fa0be42058a729d7b0fb45044eb587da3ad275dc5a91b053ae61f68eb787ea3ad64a4809113492f7663a8bdc986330c45f64eb383e22f72756c5a9003e13da74cc9f1012226322bfc5a90afe360c19c838d06b60be416a82fd05b20b122edc3931b32176c19e4e95819e02d24c1c3ed13052f861f68aae95730e5411e85c1182a2f82168c3ed11c50366168800700122ae474483ed1b8603641fa83f10f263a645374e1f94e635345364b9588a23a52531c3ed14c52ae675682d187da0b445cf801f015a025c06f8eb3172a2ae470f823f1a753ace004800707022e3c70f8eab15713ab675683f50a330fb452c40d9973e0d3416883ed019e14641ac81e301b207640ee8a6e9d5b3ab47598b9e81b302b401380cf01b13ace00f83ed07ea390c5394519973e0d3400f845109263a5471f81d506b602a428c83389d5b2e7c1688009000e0e0400f83ed1d5a3abc7558eb187ea2872757c3ed07ea2822756c3ed07ea29b2755c1ef032a31da754c01509e53a9e08b80ee9b8b0fd452b4a6387ea298a660c3951982371269dc1ef1a75393e1208b0099c333842788c4b0a562f3c7274ea1832e05c2721c3931c4713dc625859b18452e7e1fa8b9e9a9b07bc44e4b9f87da2342495c23f1a75108e21184a6913b08fc72142d187da0b4400f889d1c4522be1f6892e913b0b4400f889d115e007c010801b07da0b0c1f888d904820e5c6448c0d0b46138c2da852b01d922be168801f113a0fb400480071d120e046a688af117223c4184823d125522be1f688ae913b0fb46f54853872608fc60142d187ea0b42422c1d9069a36ca39fc1951a4d0b4616882f387da298a168cd8907da002400382d107d2115c228873f1c120bcc3a2cc4919111cfe04883ed1d4d0bce1f88b9e85a3362445c80910e7e0fb400480071d422274204831905e607944298845069a29cc12083970e8a0b441ac4845925e23c4733884490a727c44e08e6710a5227639f8d891d4222e41b98091113a3aa272bc395190122761f683df0612103421a831d0912079c7558e57170e2bc4733889c9d57247c2e088f09d530fb44f88deb13d20e4c752cc491b053a8645c83090012001c74483811d4a3a82753c3f113dd3a961f68ea515e2395c4784ea587da08f44958e5714b124ae48f892b072a3a8e0ca8c029d43024474fc3ed1349399e11f8e6693270fc44c94e9d832a39b611f8c729b130fb44a449b5869a0e4c19d8c9f0b5123a627c8e588e7f0fb46a6895b136a2ae445c809107da002400388e90e7e0fa42288e6d069a36246d981dd1585362656881dd1b1139b61f888e48e7f0c5c18c82f3150a2b1c560887503ca069c11e8197072e1cfa474c3090012001c73683e908a223a2736c30907be23a4471834d1cae2adc12083971b66124c60681d51cd9) (ReplayFast.packedGroup 6 0x1c2ea80fb0df6275c07282ff0fd539161de83bf078238a412f835708d211741f1800500b60ed46df8007083e1c0438285dd04ca175407d86eb1576127c072817f0fe117760f082a3040e0884317838b0bba126424f824d0dd538a632c841f0c9906de4188833103a204c5f48108810b06dc0424c1f8b6e045c60f4e1f823e031a709c0f904d20932708c36f0e6938060aa8c0b016d32762af85a1193937f622b84071c2537ee1fa83ef13b137a61f7899c9bab0fd456e4dc993d608fc4e5450d832614326dac3f5137936ce2058d6697e70b745f94dad861e356a692c30f0b052efe1af8bbe9a3b047c63880c704360372679c5671b7933be1b68d00988f13dc2cd8c4705dd33861c98c4a991b0c3463f4c63845a31ca62dc3991c99311e0308c7289cf139c2774c3f869a179a61dcc7502a130e600c81771a09308e0c98d0a978f004c6594bc382ba05425bbccb303a12dce1b6873496df0bf45e3484788ae211a4f3cbe7178a308c19e44c389860ee40d749e5848608fc4cd49e3880e113a3b3c2a30e730a840f0425984be096439c462d8c5a278c5b98b6e8c5b18b45bb839913c918b61ca839313cd18ae315862d0015199e3328667001501460288c628ec733bc2fb40eb872a03aa2acc26f03c106ce3b383ed0ec506be1ab8bc2830306cc2ac85cf030206540d74285850a046a619c01709d5308610b8c3e86f708f41bd8dec981b06540a84acd847a154c2b28ded028f051c0e84abf869e30824ebc9d713c327841ca8397169d27865ac83991689275e4f089d70726275255dc9b71356268c1c989a0936f30cc1cc839714ad26ce56689b707322ac24d8c9b1157e26cc1cc8aac93632aec1cb839313612aee69289ba9533170c63548e191c22a6454f834f11b9238655d8cf311c12aee1a8834d15751816095806e8b4b095410785a48abb15743024bdf839202325e1c455068902a606780110151211e2038846977b085c10e846c950b2a141f789fc96070794126828f01f1245613281e091df0fd454047c584822a2a3bccae103362a02357c34b11dd139e60e8c8c8947040c25184e707c600345bd46ab87da1f122bfc3ed0ef1139e2518c390946007c01084e71b86232a273c4a3004237ac08184a3001a359c0738021002a0af41f68c4f034e0ac400586ab14da065417186ae89470b441fa84a30816102427083ed1c3d128e1fa84a31bd6359c6e1891489470fd42518dc31bd5128e1fa8deb118a0d346b3857f0a8e128a19fc45b067d04de273813695a7000c68e45ed856217b255ccdfd1c012a267178e288b6b138c2da49818036384248aceab174e064c43444e187da2872212c4e709c21092473c19b174d1ebe032838d0f4f08b408a80fc8d5707bc4cc878710b636ec6e1835b034e128c50f854503362f9c27686ab067a08b46a9838d01f91e960c98ba68f27021c18e8dd48dbf0fb43c9466385623a2232fc193188d17be133824a8947216c7228a1e81cf0b441fa83ed01ce128c00a82c30582330400f8915140a36b457844a38bde128c33142bf8aea0afc5e644a38bde039c1f684a3155e3b3457844a3894602b43d744a389460fd45088ecd144917be07383f107ea17bc3d28a5c8bdf0fc42f744b586b62a22073c2d1096a0fb41fa86df0cbe0fc433180e68cbf12d41f683f50cbe1b7e00a87928cbf0fb41fa865e89470e5c251465f8dbe1e9c06f80ad07c6359c0948bdf1d9a21646e18117034e197c50547a785623a247388d3b14111b7e50b8ecd1405039e0738b02896b2604056820302060fd425a800d05860af447382e30f4e07cc36f8d3891cf239c52944b587ea0fc401384b51302198e55c80e70cc52ae60738c3a93030fd41f683f113020b0c5698ab906712b4e2d4856715a52bd611e8c0895a7282450e81ef177912d60568c0d096926064c08ab986b636ec5264981804e260422884931412399462d85e6930302b4606898095130e5c62548e79d1a08f450b47a7803e239c01081ef157200846d94663815a080c3318a89047a2b4c55a839519c2392c3d34ad3847a2bd41c6839715a6102c6b382fb1b8621e41848bc915952bd67268ce110f239d43d346639d9a198c57a84f70b362f0c57f46639d9a07bc15780df015a36d4582840b187a359c0948881022e198a6dacecd03de0e5c1208db51c9a0d6c16a88809573297c55c8a229b67288c5d88daf9b8629da61dcaab1d9a2bba606c7951b5e3032581cacf1d9a2c0a3d7c49308ae36742ba835b069230ec2428e8709a6085c0ff47a5872a367427b835b0b3636ec5e187a519c208f457e47a58f4a3b343d745ef815a2602251c4a3069209042f74dad847a07bc0e9856517ce0ce41ad8dbb0f1d34f617183fe997b124c6a54bdf9b86069c50f89fd17be216a606ca21141a2ec453a465f832e197a5efc1170336197a25aca5100422602251c49308a209041cb8c891b66168c2d481d50bd2159c6ba81d3096a079c6e484a2973f045c33745ef88a23a1c55481d5096a07442f784a496f70ac400542d586320b5a0d5c2d50589040e08181ab1d712c5e0f88cbc82070fb408142bb85860af465541038576040c47f801f069a3b8a081c2bb11fe3b4458b801f0206102c00480071a7a0d7c6158b3285772e7c1a683f505760fb400f857514b10aee1fa83ed141230341f68bdf0206)))) (q (q (ReplayFast.packedGroup 6 0x11ac11183e302d724546c8408d83aa001c046869102430994581408d8d3e18fc003822d01ca127c07d8d7313a226ec4f589c5135617c42fd8235066e006429c85370d3a399429d89390136188c05e865d07a20462033c559005e106403580050792016c09080670d2a1a9431f869102d60124306829f08261a8c0e4808d089d0a7e14f84e506020b7c56b8b0115e209041d389c085bf0b7c59a8b1f04860e9c4e642df847e08f44f883a7170d0a7e1d283a9053e0b24246823d13b20c044f442c9961a0c0458f429f860a0c0c56d8b09047a27520b5c419005e019c35285590c7e098c090869100d61a6434a83e3000a016c1e483e703c611ac111845d02d612642578d730bee17ec2bc85370212042c07084910136197420985230c461a8c2278da901ba02f41fb842f004e1a74349869705920b7a0b5c26308ce05ac14480df074e042429b85fb096e08fc40c428982fa207c11e87f082fb090c11f87e682d7177440a40678242106401780050ab2016c03583c900ce196438386fb009605ac12983a7074a05f429382430bb9094e11b8179101e0bfc40842378ff20bfc3fe417d81aa1f8a0b5c46709220ea4219406782421064002855900b60f6c375806702d6119c0fa8253047e05dc517416b80ce04841ed86eb0ab219340ea806b005e078c22e80050832016c1e4838d0512098427183e708d6001c20a870302d61f4c0bf817b0c2a284c5128bdf0482266424980f70246136a0b5c6eb0a4e177c3758527046e19340998007150a1fd4406817d0482035408480f70a6e36ac14f847d03d21b82033c12107b61bac2ac864d03aa01ac01781e308ba001420c805b07920e3414483a9083610cc07086691ac212443e9861500ce1ac40b5825384a62872248c81d047a204a1edc419005e00142ac805b00d60f2420f83db074a124431c43db83c6117420f81d500d600bc2ac80050832016c1e4838d02420a2426284cd07b61924025881d094e07421edc46709220e9c219824104862b5a144c26107ce0f8c2578289022a0f6c20f84bb0bf614dc266860b0cb61bf402584668c17107c130849d0c92012c084881d1c0a0742266c1f51076012c32443db8dd61c2424e81f50a4e05fc0bd8a2483eb119c0fa8a728513001c07b82890c9a1bac3848669093a038412c4289800e03dc130841f086612ec2f885fb0bfe14e429b82890cb618ec32483db04fe127426684cb158e2cd46878b008513012c233810b103a204c405883b0dde1bf433280a31d9a0f6c1448e6702390486132802f00d60f9c09081e28c0f0fb450a455987ce00bc03581e308d6088c2ac45df82f208fc3fb45dd901e203417f824110220e9c3f24237847608dc4064527900e05e440a408d8d2a012418283030c1a02346b285dc89cb2d8456f823f1619119e41d881d047e204a219c0d513490e1e6e489be84b327c44d581791389081e07289f9138608fc4e7402f83c60ee41e1806b078e09c420c8467097a00bc0f040d581aa05fc0bb89c081ab1fbc0bc87e4805f001402d83e305f20f9c003834505460aac103821f0442085c12680fb005e1a7c31a87130e02194c04d804b0fb21f6c17f87d6805f001402d8abb136200bc31f86570c7a1874323864909ca06c40ae827904ae177c0fb8526805f275c017808f004e0e1c21986070e0a18bc12c86eb01ca0352303c04b06020c14311809b123d10ce34c804b0dfd0e1e21983870dde03941f687ee870f001c002809b069a18ac07287ec805f26c455d8005007a00bc30686150c2e181c305825f009605741c3402f93ae26c455d87d30866187c37786310cf60394017876a8c3f026c1a6861f02ba1db23e9c04700921a52219c7d90fba0e643e9441983c610641e183c708651066136806b07ce0486235822303c101ae0908045031201aa090c41902411f861fa89e088330f041de841908671f840c4413588660692090c3c1077a1f840c48121026a18fa3f0c00500ae3a6c02d4121876a1f841e083bf07c636fc1a48189026a1a9413181208fc3001c0d781e280d704d41e0863f077a1a54024860d08320ed434f800500b6001c3f0830105d22a6c56f869700d61a240c9889300d2197407c80e313b11f861f18dbf077a106409a869508d21cc61fa8b46883304d41df83bd0d2a106435245dd87de28ea09ac13503c513ee1f687f8892311a40bb848d95e20c0456f4469947e0c0452c425387ea2b7a090c1d5000e20c440588271066200440e8813036e2fa40108e650a6e1fbc3f085fb01f2048407d85a704ca126412641ed87e620da09ac3e3077e0ef400283c100b60ed46df834903aa001c22e8357092204d412982650baa03ec0f684690e0e1ca437d804b01ca1fba234c4bb0bf614dc0db804b0e021bac55d849f03eb05dc58041ed800e03ec3298abb07ea275a09ac49108d211741df83c103c2081c10f8221042e177432c86570c7a187432384e304c212ec0d881350bee17f464d84fb091a07d40f68a928bbb12441ab846908ba0f8c1df83bd000a0f0402d83b51b7e0d240ea825f0e6212ec2fd8537036e012c38085dd0e091cc6383804b0c73209c1fa8800892311a422e83bf077a00141e0805b1c52097c72287070e62012c3f5826503c20a8c1038221049618e406f838b0212313424847eb876a0efc39483bd0e0e0d5c1e083e31b7e) (q (ReplayFast.packedGroup 6 0x138c12e813303920a440e182a902fa092c24c80df097217ec2fe8537193604240c880490d1206f430641c98d3e1a941f383e30d4e12b424d81e5166a037c0ec81db0b61070e12e84e30522070c21081c90d4610c421786890d2e064c0c883cd06520ba464d859f06290726210825d0662111460885cd032217cc34484bb086e076c34b82e9163d070e22781a50d461a24198819518a5061600282670312015c090c1c3030d03561f383e30d0e18f412e80d5024204d4133817d093212b425c82910bf6092c29b80df021105f60038b02826b001402d881c824301140bb81890ce5041608583b500ce00bc1f3800707c612c407d81050cea1a1c31e86790d02039424f89d101ab07640ed80d4820b001c1da80fb07c60f9c25883bd005e00140ac815b020a016c09081390d4a18fc348869f02fa039424f81d913a10486361868d02ee119a082c15b02b20ed4017810502821b6432286c304c604d411a812082fb001c1da80fb07c60f9c2588255024208f411f88c08243001c07d83e307ce12c40b5812109c604d4329849f09721da4683413589c604cc2b885f31826169c121810682431964394813301ca14ec3a584fe820b0ed40ac815b020a001c07d83e307ce12c46df802f02421b6432c86fb0e5207640ef80e513922744103839306ae272a090c15b02b2001c1da80fb077a00bc27181190266098c09086c30da6039424f85a713a217f411a8c9a8243138c0ad815903b2077c25d85f10bf217f42ce85cf193606440b586f50dd61ab40908d9f0372108402e84450df204d437683cd06520ba418a416b847208ec4e84119800e0ed407d83e31b7e00bc32286490ca607640ef849f164a274459b839506ae2cb2082c3e307ce12c4017827703120114082811909c605ac32286490ca609740ec81df093e1da468384ba82d7138c017813304c615c42f98c130976169c08481df04861b0a08cc00701f600bc36c86590df61ca412d81d9026603943a584ff0211041600380fb07c60f9c258802f02321b6432c86fb0e52096c07281050e9e08fc3a54119800e03ec01784e30b5a1914324865304ba127c25c85fd19361da411e874c82170fcc033802f0216046433a863d014a19ea08cc02f02b2056c08c816b0db2029438c416b826600bc2718263097617f464d819102d607640f5823517ad05ae1f38471166104860dc81a4823300bc1f384710c8a0764598410b805e0f9c238892c81c70b8c6dc40d58d0e18f406a85b501be08f402281770cf219cc133824b054a0612070c26701f5019e1f9806680d700bc36386d904c612646a085a70d1a17ec0c48537008a0422033c04700ce01ac0ec83f5151901ae01786d90c8a098c25d85fb0a6e0424022817703121a32033c047005e0f9c06f8a9303b208f432286c30202019c2388ac280cf07941f3800507c60ef41da84ad0522092c133805b1015011e1fa88dc805f0f9c1f1806b005e078c235822300ce05ac02340d58d0e16c431e40b18c0e2872046ccb11411011e03383b70ab202c40708119008e127c329808d0482090c08088ea811b019c1db85590162001c09080fb011a011406a40478232156403383b7011a048405880e102fa042c022800701f60f9c1288649008e184c07180d5886603540bd899881c71bd4003800507c60e641cb810101c6199c6b0806905f62472085c00701f6196c39586fd01ca127c085417d81c2156403383b70242046424e849b0de9046604680b1000e156403383b7024203ec08581190c92040447b817b02ee29ca08cc045023228940bf81f4823305dc11e8a3681c302c4003855900ce0edc09080fb011a00bc32c86fb0e52039407087330942042e4e2817713550386017806b0e32019c1db8729000e156409080fb07ce094437d865901ca0e1c19b872303c611ac111847b0e72136a058c0070ab2019c1db812101f602341f38251005e01ac0f1846b0162196438c86fb0e52097c0728109070e03842988391066e128429c87230e6611ec1bc84db1b5602b413b81190ce102c62ac8067076e0484035810b01621bbc38980e5093e0382085c0070ab2019c1db812101f602341f382510c92194c24f80e105120c1c55d810b1dd22bea085c23d02f22cd2070c0070ab2019c1db812101f6096404640b1811a098403383b707ce00bc03581e308d6088c085817d03c20a840e4849f093a19b4395827d01c2136c084847b08fa14c438e86e70a720f5c058811883930f9c017806b03c611ac111810b02fa0784150808d04c2156403383b702421bd4332849b07a2038c37e810909b614c4239847b08fa16bc37886dd066e02c41bf836a82fb042c03383b7005e01ac0f181c9093e12740be872a8393156403383b7024200bc03581e30dea126c37e817d955236aa096c17d185d042e046826109c6001c2ac8067076e048407d83e7005e01ac0f1846b0446117420c8d730be217dc2fd85f30b5e15dc2c785370212042c051809b03c20a840e486f50c6a038406e866d025a0a7c144c28910290a7e0028dee839304cc003800501ca038c31586671b5202f405686f107960cdc1bf84e906d20e6c1a9830b05b6160a046c067076e0f9c00382510ab2078c22e802f083201ac352863f0d3e1a6413181c9011a048434880e5093e042462c8d728243001c09041c9805e019c1f3806b03c6) (ReplayFast.packedGroup 6 0x2662017c03907ce001c01783c307720d14033813502321a640828188823300bc1e18039000a001c1e383e707720d1403381350dfe193c0b9804b00b60462033c3e7000e00bc1dc834507c60f0c17c83c7007212f4260810502fa062407d8abb0ca61c0434f86f50096094c219812d099900be01783e708e200e40338a6f005e0f9c238803900ce0fb4521416987e2289a033c0490072019c01783e708e204d40b4406780ce012401c83e7000e0d141d183a103ca04dc37d84630ddd05a623087188233200c02480390faa07743fb4109809200e4072ca2b14ba0774466406787ce00bc23880490072284c51081dd1189012601c802f07c60424072806700920f141dd86c705f2285417f8a1880930424072802f0072012436588c502d22852024c10901ca00bc1da8119009105a608480e5007200bc1f3834906a211c45104109807200bc1f3800707c60f0c1dc83bf078e0be436983450d9604d425e84c1157605f407d40e5807200bc1f38007021211c436580e5077605aa072c02f02121b2c1f38471007203940b48181074204d20c0c109005e001c36583e708e200e40b54169805e001c36583e708e200e40f2816902d70d1409a416980720e8c09a40e5805e042436583e708e200e436180e5026a0e841d1813793ca048209acd8f147a299c1a888ce824328dc73889aa81cb00bc36186450db200e41f3800707c61b4c07d84b101ca127c4d54109807200bc1f3800707c60ed41e081190d86042407d84b1047a08fc4d54119805e1b6401783c10c8a0ef43638039000a0614346805b083e012c400410b87ce001c1f180fb09622aea084c6c30c8a1b641f3800707c61b4c07d84b101ca127c4e840db8732036a082c005078e016c02b82750241036e12186f480730fbc01c40d587ea2b5201cc03900ce37e456b4067805e019c36583e7000e035457e8471097a130447884c315f20d3456f40d5805e019c36583e7000e03541a283a10746079436180db06a222dc47b824111d5036e56a8ae7048226f206ac02f00ce1b2c57c834f11e101ae3578add069e23b2033c02f000a0ef41df83c1076a1b1c322804900d61a3402d804b1025012636986450db20f9c00383e30d8612c407d80e5093e271201dc5530a5e03b201cc03907ce0f0401783c708e2070c01c83bb07ce0f040038345005e0f1c23886cb007607d47048de280772d445ae834f121500e601780050092035403380db02121b2c08581c10312061c153826702d204141db86c700ae00e401d86250d8a026c15a890a821700bc06d81090d96001c1f380d500ce11c434681770216094408c8b91125a0d345ae41198d9607d41a8834f16a1042e002805b104e20dc1a887da82130354033802f01b61b6400283bd076a0414035868d00b605dc0f683e31b7e0d24131845d06ae12ec2fd8537036d041636986d907ce001c1f186c3096203ec072849f13e101ae1f383e304ce05f4256829100d5036e0028007005e0354033804907ce0f8c08281c31b7e0ef41da846d044e036c02d805702e607040c3816904ce021c2ea80fb021200740ec8a93195a221206dc0db03b2242c48f87db02ee0c046c34039844a001402d8057038200e40b440db903a05dc1648d8681ab0124017864501b6035432c83f907f6195c3258389042615ec22f876281b700bc32280d50cb2097432a83e3020a36fc1de83b50c9a036c329833105420aa408585cd0be612e425d849f03b6192416482670269042e221856d08420694320410587ce11c40e140db8caa1934198802f0c8a035432c825d00920f9c00283e303861174238846d09760ed411385f901b612c425682911a9e0ab402d863f037605dc32081811015036e1da83e31b7e001c0be80fb0232042206ac02f0c8a0f9c00383e307720efc1e1834505f2194c32781c9038613040be80fb13ae04240ec834d164d0126017800700920ee403386450c7a072409c820f0c7e09d40be80fb0c92095406a80db0caa04dc090860881b709d40e2818681ab08d40b54067877e00bc00383e707720d1408586cb0da6019c15282a90556041425e80d5049612ac07c86db03ea026c31280db1a7e02f436086cf091211d419b8b9283eb242c704892281ab0ee401786d3077e1b2c00380fb0d86039406a4105877200bc36983bf0d960f0c00383e305f20f9c1a2817d01f61b0c4eb80e50209042e1dc81c9021609ac0be410b800e07241dc80fb0215072625e81c38386076470741c391fe076c496410b877e0f0c1f183b905f204240ec80a5166a273412186ee821322fc48f892f0732093c37a4067877e0f0c017800707c60ee417c83e7068a1b2c369806701f61b0c07280d513ae04166e4834d117d035625e89ef13b20d4445f4067805e0efc3658005000e0f9c1dc8345078609ac0be84bd030e016c34681770fb620dc1a78832809300bc003800507c6019c0858dbf077a0ed4082822d00921b6432286750d8e1b4c131813302b2056c0ae80d5038607940be80df01f2099c08a805b0d1a05dc418810905d214d428686c909fa01fc3e780690c21070e01786d909c60f9c1f18499095a12e414885f90bfa173c64d81910d5206942108431088a1b5a06ac02f0c8a0a94154817d00d7092c06f806a8093041408583b5077a0f8c6df806701aa05640ad8139030a1a9431f86950d3e))) (q (ReplayFast.packedGroup 6 0x8de002823685eb131c199425187be0d12039c39f05ea0c1c128809500e516fe54b8d0f15b501ce039808f1a2a0a9467e457183ee15c22dac005187916c61218d2d184e3a9a2d7cb15098e2c3a2d6c57b15b5169e09784448b47168c4ba45a59bd227622d1c3ef1281167e42180110edd16761f68ba08b1f00843ff457f9be615fc121823f138d15fe61689bc8af708fc32f447983ee16dc67884788af30fb41f583ef148505fe56a888303262a320bdc17b0f9205fc42d416b810e05aa2bbcd65076e36022b8c117032638022b6ca2b1342295c07389448abb02ec037455582aa0c242aa455986b635622aac18d18d114ee22c87348a6f0d6c6384535862616fc75041a9861e06a2298c1f11d05093e08b824e8a530334062452786be36f2292c3af1b35148e1b080b6870300141c04517871a301a289c02316f504ae05e812a8a0b0abc62044ff8442037227ec193187513ee02a805702e62dba274c311032e300a272ce9109ee162c167806118ed138e07b83bb01f913361af8caa898b0c4c2c144c382060bca260c3f114cd12f61798a3c89773afc52244b98a3e12de64e80b4895f07bc0f98a0e894f065c72f44a193b202444ba444783ce37c2209c1ef088d0a1e08a806e8153335428b80a88417082c209887084171de40c98197153906f60dc81bd00b106261438188825b024c09641f9841607e2144c45d0511127e0488d1c893b024c708449b85623ab2248c4511d09123e0488e1e82d30a0c0b4448d8012336a244c09319b9084622c821088fb114c73d447b802e2f62234c49308a211ac1388e8a88cf08f40e64463803e141222fca9b07de2802227cb0d07de289a223c1f3154111161bb848888870fbc449443387de242a217c103121900ee11e803b02e105ee0bd817702f21f3a211c1e108dd05fe0bb817f10fd107e11e8c728837007400f8e148827104c44a4419921a10560ca88ec8827065443e434f832a2162144c289069e0d445854405808e230a069c1ef03e2034a200c3c91632301451443e7863622ba1f1ccc714d9085653b83f516c9034610a80d087b7292c1ebc3f516750f561b58a688217042c1ea8aab06c22af21eac36306ce2a921a5c34b12850f3629c85a487930f240ec81db12350f2673588ca878f035450943a7964e0fbc51643a587de25b21cdc96907ea24fa1c8c4f315990e261b48a0e870f0e1c46b801f14890e1e0108385803a24421b5c3f516ad0da61fa8aa086af0fcc5b1435385360a34257434b87ea25ba1a1c94707ea25ca068c48f071614a40684341804634e219bc19b183d0cce2538cfe82f71f1c0bd886686633a840cb8a990a990c5622c8346860b0e5c6188c8885f70e14121803a85f30b74186858285ef256c4a942e99bfe336450042df810e18120e2c1c508010b6e0f88152856b0d9c0fb8da280e701c46e98072853f0a7c4588979069a262214fc29f115a0d444b9429f869e0d2c4554069855e0ac40348320851323f4480834b11f109de467892703b623f20e3c2ab092e32dc0e3840483eb148c0fa413385c61eaa075c133026203aa139c1db194509860ae80da84bf101c6be843f037e15a212ec2c10586330212dc3f10f290966145829501ed095611f83d884a7005400f857e849f07dc700423b98d23194638423788b60acc60d422587da24d2111cd19076601b417b4213822a0d6c065421180062dca107c3b50685081e22c8b7283eb099461041078132096c1088525020d05f662f817c83db00a43de41eb85420aa40d141d7878a03e20e4c3130aa9070e6818a60836f06dc4c3836f16e106de1b6837112fd067614e812a82d30f540b44189982e15740ce418582ba07c406d418183e2328a042c4470a26021204dc09901361b320bec2630975046e13e811a82eb17942f1416b80463254139805682d311d426540858666021209bc30d1d4504b61b78dbf068104861c9823f199e0cec2d1854f0bd2108c0b8411982d228ca085c95512ba0d7c4ac4109946a04161f78b3281cb09045bb40db83b22f4a033c1d911e9012e51183f515c901264a7803987ea25ea017c15d002630ea003c177003233e2002c00507c600e401783bd077e0f046df8067020a016c02480070e0e1a940258237100101261f1802f077e0ef40338105000a0f0402d8dbf0072193431f8e2908d22002003c0490072001c06d84611441036e00380db009200e4072846114dd0396033810507c600bc6df83bd009200e40bd869506060392003c0db0072001c5098109145d001e01c80b1005e036c4c0845d009209741f183bd00ce041400283c100b636fc01c810908d212ec6c385fd02ea234401783bd0072282406d81330092097427183c1076a001c0eb80990202269431780f9193600bc1de8067045a00e469d8949017607ac370410980ce04141f1802f1b7e0ef401c817b0d2a0c141818a3a81b700bc1de8067020a00141e0805b007213ec4004067805e0efc1da803907ce0f8c25880670216046408480db0732284c73886f48213001c01783b5035e0f8c6df81088233001c01783b500ce06bc1f383e3077e12c40248039146e23640ee8a7c8217001c01783b500ce06bc1e080fb009200e44cd89a903ba22d2082c02f07820ef40c2406787c600bc6df83c1077e0ed401c83e7000e03ec258810b0dea04dc0908a130482) (q (ReplayFast.packedGroup 6 0x359c50b41b59972219a0bdc3130a6a084c2864031868a1bec035840b056205ec01881b50dae194c37741b580d606d401846ef948a040c00a85130f2d06d650a8103002a1bba018c40b00d62de415881b5081601ac5bc849909ee36f42a484f30a8a2f740f4803082f71bec035840b05621c140bd87071846194c2be470790be006c3e3417b8df61c1411e84f30aa630240bd8dec8afb291400d88048a93102c15886530562291453b864b0af906d6329886c806313bc60e84f70b96347c189819b0b06018c01881b502c615242ff816908511c1603580b0868b391c37d806b068a28e470a806b1b86290427985531c9228521a2c06b1c1a0d12380c2b10e010d1603586fb068a1c0c279855315ea1bfa381c8611b8621a2380c6f108ae36bc5298381149d1bfe50b8dc3143d0d1637d83450dfb08f427a43458df6039c081806b01be0d12378c40b056218c4378434590b6285c49e8bdd03ce07c4511845706891bee0358a2700d63b0237cc34d11891bd600686548a4f102c15887f51dda149a378c65314a51bbe28987868ddb007c41e45278a4e194c51140178ff6005c465406b8bda01aa246c40b08b61232375cadd17a2100c5aa862516ad198e1fa8b0f15aa198c586406b80d61b9e1fa86dc8dc3008436ec3ef16a11b6e1fa86d987de25d2364c64d0ee90eae1fa810587de2c32035c06b020a0eac20586d705620e44010801d0d911b5e293856719c91b1e00e88ec875701ac1d5810508160ac436b86c70d830fd436046c78a4e1b1c0f8856702ba073c0ec87728daf102c158864d0206194c4768ae503b233ec29346d392220e0448646cf80423772082c06b08160ac4329840b020a149c3678527003a13da367c4f7004223e2353c3f507de2d7a2acc3ef10250eae2ac86a70d9e0fd44078817104a0eac6a48d81012620a45d887de8d9f1a9c03583f51c720fd420584f70a4e193c41646a78ab21a9c00c84f30aa60fd4367817717c637b45858b0f07563602367c40b15ba116c2468d488d4f01ac1fa840b003213dc29384f30aa60ac436781771bda1a9a367c40b09ee149c3278ae48d972d543258b528d93194c48846c78a4e151c16d46a587de22822acc40b0562156436386530d4a1f2c3e881f10ba61f3a352c2b10816156436380190ca61a9432586c908062f4445246c987de2212363c87b0f92006432984f3110215940f881cf03b220fa354c3ef11fd156620582b10ca6156435486c318461b161f788388d870fbc40e46a98d3e1562353c653162515661fa806b05622b5434686a70d522b741058ae1174e0c4c715855918d91a9e27b82b10d52102c15886a70d83194c57246b187ea1abe1f78ade8d5b0fbc3e746a98c960fcc57146a78b16373c1898ae08d4b13cc2a986a50806199444346a591163924451428987de1ef2035ce470d2236cc0358dc308160ac42da83f505111a8e1fa83f3112d0a2610583f3000e20aa035c68d0d2236cc6e1806b07ea1eac570869510f901ae14486911b760ac420585b509e22f941ad83350d462b8c03583388d470d6c47983388d3f006434c469d803211ea34cc17719591a5e0bb8be289fb32b409e84fc8d230fd41f78b3c8d130084701468787ea2cfa23dc3f510410d461fa8b408513102c15886890b6a17b43438db30562102c32785b51c8e0a241a883f3113d0d4634885451d6620d45cc8b5712520d4423d469582ba2fd4773469387de2c9a144c81b16560a2423d88fc8d2313cc010801910490d1673483448d1b008400c880e8d13102c15885b50bda1a246e183f3172d1a26158840b0b6a1a1e1f98b748d030d7c625467b805227b20e3c1c713c505b60c6816c8b2331b42c88c808cf3115431846759d521592339c1f3125516662cc82ee8ce32eac5da84d1080e054c0a881e7031a3064632843e8cdb06540174669803a3992333c30d03562fe2331c1791bb1197e24984510cc6197a332c4eb1bb22eac09e8c0c8cc7114431888b906e610d4248465f86e638fa32ec2c31a49196e0ec81ce8cb313dc70c4005800a323a1a0c005068105d600281748937001424d4657800a34e232ac00516f5194e0028c2a8bdb00142f6464f800a198a326c0051afd192e0028d428c9300146454647800a310a2f1c0050bc5174600285d08c4b001462b400b800a002a0d5c195061a06aa29dc1e70c49134e1b880930a7506ae2e181aa895300141598c2b0926115c244836d0922121426984a9177a07fa069c38b01a518e60ae86388c7b303c31e46458282328a320cdbb06b6338231fc36f041d18f668986248c773a7c4ce45a58b4a0fd474f463998ea303231ac36303ee3a546058e728c63001462a43e9800a0fa2317c01119e918ae23481e11d1518965da8bab059a35dc0a946238c462752107c4550126083c5d9462387da27a230fcba9061a31e230ec35b1dad144e00285128c2f00347114615847e2dda309cd210b5118466a9860d825e1202305c3f5162118260ec8b768c0f384c07e45dd8bba0fb42bf45fd8292052c12a45fb927a0fd44b045f9847a39da2fbc3f5160d137614e8d61063613722f9c3f5161117c61f785dc8bbf0fbc59a45dd8bba177c72789c08bbf08fc11e89f08bbb2b5c59a82431399173e14681a4889331a42248c988b9b31ac60a8d98868b0dcc065425184a2348a199c24103a1) (ReplayFast.packedGroup 6 0xfd41f7882706822cf2164c6b107ea137c16481d9074305dc1d042c982ee01145838e7903162c3c1848195198a33dc16444df920a39e40c5890d08320c24207890a8963124c1f2811f193201bc184818d0ece35bc2ac84d103490e862798ca30a7a001c0a7814c838f063466440d5838e00846ee81c70042006400e80d50dc20acc32687d6838f0fd425881c700620e8467383ef046e2d6a1d0cadb056613cc2a283a10c9a1ee40ae8c0d0ca50e862798553104605dc5f1865286af2ca47208b8e838f0e842588cdf08b61cd41b681c708ae0fd426f815d09e615143148c0d046e0d5a314c3c705b62b9226fc7ab03db07b43e044b181aa1b9a1d0c1c707420fd43db8ad90c7208dc59f43a181aa0f5a0e3c45701aa1c641fa86911cf2062c1718dbb06820c243a5845b06da18a41d081af077e12c40e38cb6896312b426f84b08df72b5437d88168e972b745a9882502ee0654662830316a1035638980d48e7716d401086ae81ab169422b839501aa367434083ef06b61cc41fa847b197a2d7a398c4f70b361bc4318c3ef07ea2d6a06ac45701aa169439883ef0e7218c41fa847a8c63101c1f784530c620fd459e473987de0fd459e8e5909f239245ad473188ae199c2d2472b8e0e101c22986310a41199e76c85208a1b1344249850c82db0fbc39840d5806205b400c802100262c240068657160e035440b87b10c9a0f9430580210b4a0e5438c80130f62006440b8667161e021c2fb8b1309a2124c5868491090605e40f380c31b2a32ea2fbc029161905b601885a501aa17dc2f984f30aa613dc2cd839519021bc434083f506122c3c589840709a22c340b6843e8bef03542fb872a8a77192c29d473388a618c2395c3f50cca2c3a22bc3f5038b00c422b416582ca0712394c3ed15e11c8e1fa8a888e3b02546ea471988861c4e00e802108651c260c981f10e11110e1fa844309fa1ac2384c149197516f620384d10b7a37f22fbc5f707de0abc32583f31661182e1f9860a8e0f0fbc1f98afc8e0b00c42f9470191060fb444246f1861a3b72362cb5307022d5a361c01d10851b0658786ad87da2cba352c3f312f119162758bab03e2191416d469983b2399234bc2b30701194e11b8b488b6b05240a5837a8ab3124c2488c87090515260a48143177114ee1f98b108a1b352c241835b0a75084e0f382128a170fd4221447b87e62d7222bc3ef168d0f9e465801f14710c5e1848bc8806317b4018406b862631b2018c031097a01ac18b8d49012a37ea18bc0310dcd01e6251893c80a7178c02981748063391c23d850d08f601e401885b511c60ec44578309056231b41b083c502ea1bba018c47b0a1a0c5c2108079006222bc1848c6d06be11ec2a4431780f200c445782c7064900c623d8031109e26742ac847b0062064c3f1801b09e6154c69b89a480f301e422b847b0b6a22bc1f383b106321fec51c8a29149e006c25181951286318c637407988ae11ec01885b5115e238c1d8830900f21f1c28587f680f316d445783b108ae11ec329807908420c5c3818a39003613cc2a28b170e01142e28681930a162e9c08a81d70d1b040c718407988ae069c23d85b5115e0ec4471865306121a3403c469587e229d203cc3350a1a078c6c783590d2a064c27b850b09de1cec2d48115183a100419c81d700c60d6c06c80791b761e2a34ac86b0e0620f40ee81950e75194e184885d144e006c081819318e61e9c28545b588f600c420582b1133a0fc42da89a888af11ec22b8559115e0c6450b445788f6216c5098e0b0dfe2f740f8845714451566018847b1331115e22b86f08a430fbc575447b8ab2194c23d88af06120ec41f388e308160fd434a852101221a5c41488170fbe0654360469780321a5a290c30903ae045408f8655001a1a5c40b85210fbd1a5e0bb84f318da154c1b08be312ed1a564768ad503b21a540eb809112c207bc1b08cf3039d1a5608a811f12c214860f783610a4111ee3298559115e0c6423d80190ab2194c457831907ce0fd456c8b3f02ee3762346c40b056216d2329c0310d3200c434a82b107ea05dc00c84ef0a9e2f8c1f989db0c9627722acc68d0d2e1a9445783090ab21b0c20582b10ca61ab40c98d970d891b060f7836117fd1a9601886970d330fd43f446978d2e22bc3468309003231b41af86c100321a6420582b10ca61a92360c019061231b41af840b05621b0234bc03105621a5400c81770d3213cc2a98be310aa192c1f988568d2b00c46da468d8d2a1c141fa87071b86082c3468e3b0d2e2e9c42646978f4a13cc3ef89770aa61a5a346c68d12c22b84473887c8e0f2084447896f00321e9456c470587ea2b5458388171b86006437dc1771bb22c3a34ac0310df60fd434a8091115e238c1d883090e0a1c1c3e68655001a13f2383c8e3076222bc184870508160ac434f83f30b6a225a382c0910d1a21f456c8dc309de082c60e8065022a075a34ac85113a61fa46e1801909e6276c2a286951d661e0c07189de8a17064c28546fb87ea2b5440b817f000d00c672380308ddf36244a046d79bd628e2293c949176229b2018c03100d61432018c0310df601ac293840309e6154c72485488a4f149c50a403180d600c4286ce0d1c290d16687894e80631bec018806b09e6100c2a98e490e01039e51c80e7128500c6018806b0816))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc2eb85df12a21806298893c8bbf011c5d381930161175e4a78a7f0af6288a033c47b008e191431f8067132a1e9458240678c7e399c4b380671cc916f60c98a1e8b6b15e41fa86a48af325341f889408233182c08c41b58d4606d221ac45906da0abc1f4843505ad11ee2bc859508f628fa2cac3f107ea29ba21ac435064512a61cc8c7f0482165c5e785eb1b6d107620e8a4688272a8c209892a86f3324c51743698d6202c2023c4b7008e122417b808d150a011c1b485a50b2a16d42548379071116d611e84ef17a2153c5648ea110ed0da65428047055e33bc1b4864b0b6a0de601483788b6b2b1443c8e5115950da61b481f3005209cc561459f87da21c22cac237008d097e268825e8ad70ae432e453b8d1a38da295c2530b3d128675b84a08a230084706420d85660012098c1310a21034e10680d285f3005417c45299d962802292c51507e6023228acaed153d137e22c809516e5011e0238a84896f2a3422bc3ed152510ce0ec88dc85eb0e6417a441d87e62daa20cc3ef16c10f5e012800a87930dbc19182d6874b0fd41bdc3ef15350de61fa8a9a86bb0fc44c743579d8e291a0e6ccc310cd06be52083311489011e0d781cd040a011c046420596fa2a8a023c36f1b7608fc02381d907de07445e387a0835f07340d785a5047a081442c8a1118b624ea102c23d09de14ac102895f10960e6462380ee840b13cc2a98e41158e081443a41af835e0232197c3f511350a261fa8b66841f0254107423b83b60fd45b54231881a19e20d7c095074606bc1fa83f3153d083e1d181ae839b07341b78231041e0462118c1cd06de083c30541cd839a217449f8a37040a266c04a8a27074606bc77041cd839a1694118888d09ee0e6412184ef0b363a04697888484630e942ef82058486316a0e6c095074606bc305409f831a073204ec09f0bea0ce404e8bf083db161c5da851d096d02861b181ef1cca329405085e683bf32cc23341cd845a16f20e2c64d0eed06ce0f385288333021c6ef82a30c0a175c02c41818d921f5a0adc3af020a345a0acc395047a10742e08ccb1cb505362af8ce4826705dc1bd40d5922e03644844001829a007401080d5000204cc47685b50b4a02544844133829a0074010813301aa115c00080090e76169404888ab11da07bc1b082c907e624343258ab8829b04cc06a8457000200240a681590b4a02540ad84f30aca1c8c7558d2b07ea1b2a0adc00108ae0354099814d02b21c742d241598012056c1c8815882b7101c11b83f50dd505660d984f30aca13dc2c5818103de2e9c6a2815b02b20fd43b288ed15c207641868659175206640e68c810b060cbc1e5835d046215aa0c0c3f51c55053609980d508ae00040048103029a169404883ef0bee25d20a6c3950d021cc41c0839115c904ce22b87190266008400e8ddd09be23b2099c0010266169404a80d5001207140a683d701b238bc48481d903023aac36241c5800204cc2d28091012a0354004871902060714325838103be0de464b41df92de0f2473241c582061abc0e283ef0941071673281d90cca2432099c0d508ae000438c8133038a08dc0ef8021003a38b44768bb11219077e11b81df07e607b42798403083e154c0ca8e41173a12a45cd41ed846e107c0ca868683bf148404984f30aca077c1f689611a562b8c32284a915c9077e279856512ca34ac3228afd09522bfa0e2c7190002115c06a8133029a0714010801d00262cec71687bb176239e45a941c587e60f5c06c8b551d8613cc2a9814d1c920d5a0a6cae901b22b72099c103026605320a8cad91cf21eaa099c0130b6a2b640998600829b040c004814d09e615941ca8c4b06b6325c1c0872b19ca2d020a6c7390ccd035630580010012192c344866281571ca456d40a9963e0fb4584402f80420e42000c0d5005e1c640548d17069234041ad83af0566191c082800d07ea10cc0ec84eb000230d428a83ef015625d407f81ef19da34ca054c6b100621c6406a802f02da345c1a483af056605340a886a9003a0fd43d8810512d202a467381df0c51054601880d502da34041ad815107ea1ec4583852509122c4c102896882a323ec2928903005223fa0a6c2b30c9a191c00683f50a761bea082c3c102e903760ae80131a89036e0ec814c805f1c4c082802f01b60fd44848add0f7607640ae815081b71a4c017c10501aa1c641fa823b038a0a240ae81ed03b2036c0f381ef03e2037401784f30a7a15940a6c595029903764b08ae5023e031406e83f304422e5457141ed82ba00bc2758645083219c448841c5838a03540f6815d0c6a0764357815189e614f42a28565029a16540a84635920a23b415784f30a8a303416d86d283db1c643d587b70eea0764732877d093e0dcc0f6423b820a0fd406a87190c720a240ae843315aa327c01784f309d6162c0c681950a8a2c3c0a9867103ce2c4c11d863512d118e6144815d15aa2c1c15784f30a8a0fcc60686299622192c58745f783de13ac7328bab096305040a942c9861a06545ff410588ae1c6406a82c90bee0fd408283ef0c8a0fcc48581d91cca209c326808716ba25d45af84b1172917de2fb84f307de15142a983f515be05dc1d0816f0282072c0a945f787ea2b540bb84f709e6001c2cd8553031a06540b78b0f045a16f42fb8b128593115c38c80310592) (ReplayFast.packedGroup 6 0x1382209c00114290e161c482f7150a19cc1c28647001a104c323800d041e07cc1f881db92562b420bfc17f03b2076a1c2ca850ce613640f98073040617e40f287430cea0e142d846759562131c55b43858bf233fc2b28bc51d520e142638b7c870b0b9c3d189b3070916c654e84c71545063e6808d170b620d6c1e0822d1a6633fc08a818e8ce717b47578a9700522a6a28ec1ef174e13c40c6851d0c7333b403a460b85fe3a021a2c5a517620d122d8c095075e345c1e080fa8b5b24ac5b3449d803e100a17ac2f5137910665d88d4d13f50f7e33d862280e7011c18c8d6703160f7c03943c995c633d447642f581be15fc5738ad505ea2b6a1cfc2410cea33fa19bc3f116450b5e5f08a9685132d245d88ada84232c242d68b4e8337291c00d8806825b0fc45594047808e370c16b40ab947606dc00a83410f1d011e1088701015608440238289025a24fa055c2110d8208440558003008e35241448a37033627fa144c2110755011e10880470151084614480ab0422000c0068047066e296c53b839f025a252a1cfc04714b6352453c82c70ce61bfa19bc63105130a240e6850b051302ac1448337073e04b4377439f866e011c1e48944866f000c19b8d49073e0d5c343860a873f0cdc00680031a920d5c18b89fc866f011c127412d893a0f7c1cf812c851302ac144832f001a0c5c358432f87ea1062144c003008e35240b640ab81560a241bc419b83360cbc4cd83ad1b3628d4263847902320d6c22a8346865f066c1978a3503ee0cdc5ee8309031618d2197cd9b071a16c45094289875602ae16b80ab058e0a24197870314f2282c31c894b0126081c53b85310dfd18e616387030af61bfa197c32f10b221bc31c88490126195231ccd4d10b50cbe19786390d02195404983ed129215ec50e46878af61382340cebd0c730cd4500819b0caa02540498e35133a1a34767432f948e28440cd8655012623644a8801f174d0a2616b80ab065e1954049809505120fd454e890d13b625dc00e8ece865f02ac31c80930d0e1a0419746878c72024c04a80ab066a1a1c1fa868903361a344738e2d01ca24ca346ce0718fa172a344c9af05d2039446e468781260fd4551897d1226066c00e8ba68d030fd4438884d1a9a21f231cc65505ad18a61f68e1c81cb076407245bd82ee15ba254c23d1d1d129e0ec88de862f08fc74742d7808e093c023816c849f146451d41b79c2e208c00c8a3a8157011c2f6824f012a024c2d284a9094e16f40db836d05ae116c18b80aa836f011c2de8093036e129a2dec8730002218a253c9450002255a0dbc2c7008e024c04a85a5095206dc05482d708b602ac18484a688b72d241f68b848887260c4b8424f840e116c24e80470bda18a4127844315221c1451544438c72110c52f8a0503e616f2221c63908862ac45418e51155d18e6439844310c5093e4a2844312ad06de1ad824f036e25ac4b18c2312ad093e749824f156a07cc5484629808e17b4254c4a9000215c651d801f119912a65028021152d093e0008a5b14be25140cd824e870b319c0c5404785ce12a4023836d055e0b5c1c0832283b70774506417f9186076c4724047808e0e1467183850952011c00688831626191c56a817f151a271c2b8848912d115c62b88c15183d172e3148021003e229a1c2c047001a191c25485a505d200041c285cb10bd0e161c2801f11ae308c31c4385870a308c32946799482007c4694629928200744554385870a2912295c85d0042220a26fca0100322022254c52b06da36ec295845906da011c314863509be19e425483091cb919e61298783002222ea2abc6cf189d14ae2ab852a8ccf172c361885e8b970084376452b8a56155c2e546639302106c28887d68aaf155c32ec36f1b75194e31c88ed003a285231cc021003e23122e5c047001a155c2e885a5082218d431c85cb1846291400987c08b97172c3d54639804200543cb8c230f0d104665784108aaf155c31c804710920084426452b8a56011a31cc557008e003432385a50c72194c42f885d10de21b41208bef0582159432ccbc51d01194e01088990c0a220a31cc859004221c231ac2530f62004447c46298c521aac3e14629802200544894601802a172e00888ec8aaf011c2e58557127e007445445578c52155c4a88601129d155e00e88b305b707c40a1814b0aae0b6a314c93b003a0084455460583de050c0a585571ce5177e00f88d88823104450043eb87d623422e5c0470b96177c7018605148e182e2bd8a148c0b1b1c2bd870916d9177e2e580470042007c463802109c215ec76345cb85d2011a248cc450612364a033cb1107d62c32023c04700ce00042e5885d008e019c00085cb092212244244491808e124403380010b9621a4755885a8b97011c24880670002116c302836d0912177c4a5844789ee0c440cd8bdd0b96111a2efccef0b4a000408b84ef183a182c51885df1481182e1888e628bbf00040f785de8c0b011c03380010c0a289c522804703e2019c248860500022f745204605808e019c000860508b612746c44605808e124430280668b7b2e9c5ee85bc8c0b00043028a3511ce29da302c1f70bbf0fb45ee8a6c892308dc03344358d4e12ea206c40d07d1019e033847b05ce0db421a849080cf019c2ebc3ab06f1019e033850b0399019e23d8067008e)) (q (ReplayFast.packedGroup 6 0xd6c1848c8482df0fb4400412d8faa3b4c403408f811e0102071c34d11a1010608e80e3025a06dc157804102fa08fc0b78663051208c47338225047600dc1ad8d851ab508ee44c87cd03e216f20b7c047147a20946dd801902ee34ec0b789730aa20dcc5e78bef16ad05f60238b59148e20bc6dd818b00321a7c1ad83090bee226c648897d1cf20e341b98b6718de2db40ca822d0e5d01061578649008208fc0be82730b96250411d822484e70e4c0f78bdb13ce15920bec047147a09cc4b98b570c0a34ea020c2af0c92011c5ac8a4700822db4489817d12f90a263318273046208ee6dd818b06b60dcc1848d5b12261a644be4041855e19343248dbb05c6062c1ad804106120c8c6ad842d122625f411d866884e7011c51e89091b76076400e83731cca25ca118c641148d08966dd818b06b60c246ad8b6d122602844be42158c8a2d5a0dbc1b707de28520dbc047025a2d446dd818b06b60c246ad8b6082fb07c40db412d823a05f409641b786c60274050417d80020abc0c5830902fa0e045208195081e28fa0bec001148a00a451f412d88260476757845e81c71694054c12d01c602a2088c2410609038e0968111023a05f40db821514be04b406f804701c615b210acd0f1846084652d8e7910c506de0968a1882fb04440968a3a823b04440968a0482230fd410a800102fa04b406f8b4f0afe36ec1ad81110c06184c5a54111825a085400082111122044473c865f0239044656d80df12e204447668793036d084656d80010422308c4b8865f169908561fa812d152d081e50c8e4914b505f60968047168a04b40238dc482a30edc1dd8e52825b392c033c04700ce023e0238a6280cf1b7451e404b84ba0afa023c04b06de011c16a808f00ce04b4311408f82fa023a096c067042a04b419b8b08825b011c0258093040e0dbc64b8067042a04b408e83f117162e246878af2825b019c10a812d152d019e0338151042a3b7a0a8c0470096024c103815100ce05f410a8225011e0dbc64b83f1046227cc4fb89f903e222744e1423180ce0fd41f8821502a2011c0258093040e0dbc64b8a7514f6124453e406784620854033423182fa023c10a822502a2012c04982070b4a10741cc8241188a0c241778597179e17ac1998bef094a11845b4408f808e012c049820706de0abc08f85e3091e31c410d8201054a0a4c145806f15a6023a01bc11f0bc6123c63880d7006e0804149806e844b08940be821502a2011c0258093040e0dbc64b83f115a22a545678ac9188a0c2424f8d93137108960be8151008e012c049820706de325c5518a9d15422a346228309093e364c4d742158c7e012a0edc1e718e105f632e804a82a31224025411d969a16fc5a4411185122a5a025c04700960db422c8c9702220b54157840c8223012c1b6833f08f501ce08880fa8097012c084804b0736012c0a8804700e639e464b835b023a07dc1f687b3194e23fa08ec1f70f62329c47c407382a2012c08e807302fa076c10a8b25164206541f885b716461504107854f1b82188a10ac04b023a05440be81db0d5a05f4023804b023a05440ed81f7032a16dc65d85450a82150c0b98bc50b8a176410a85cd02a205f40ca85b70a8a012c08e81db1d521ed210acdbb03160d6c1848d9905d60bf41808c95103d076e2d78b15161e06542db84790a820d6c2e28bfc82fb012c1e34151809612da08ec4b700020de2025c151009204740a8817d03de08dc02581db0c8e0034495859d16d9076e023811d1cf205440be81ef046e012c0ed8253125616720edc57f0f8234ec008891082a301cc0a88443008e04740be8151046e17ec22d81f1042a08941f6898d03b624d2112c23f047a24e210ac57f126625f40edc39903b505460be811d046e05440f88047192e0d6c18e82150bba191c006851c842b325c1ad831d19fe30942af818d186a18e20a8c23703e2011c73c82c7079205441f68b0113820e7c3d6415182a215fc3008d3a82fb0e240be82f683b70c7461281c71cb505f6023811d192e0d6c73c807303e605f411b81db156e1e7c5ed855f186a3a5446f41db83e6011c73c82150c8e083c00681db125609cc50842158bf233fc2b28561178a085475487a90f02182c3d04215935e2a8c54d83991a5e3a020bec0471cf22a043cd823715160e7c4d6820f150d047608e8049023a0e140f7804b02fa0854323820f001a0f7a10ac41913ea2d94766802114ed05f602582151d5605f40c7c00d0c8d05f60008344823b0e140f8818f0462089408e820f02fa06541ae897682fb34a44c9897c823b011c1c2818f0462089426c807303e2080c02e81e505ea138449b8991047a339468583ed07e21d0c2b285610322132429785e9023a0e644c2411d9cb60474076817d094913860f88d0f127208fc2638742844b089422dc20f0b6908960398225130a343c311422585ea0894014898a844b343c11242f592ee343c49942318bf6063e1c281f105ea08c4323820f001a063c1efceab125616b41f88ba284630bd41c283df08b60fd411883450d2908c603983df0461116e0f8857f09da34ec0ca860514810f7e17a838500e60f7c3118d0f08b50f7e0008073068a00a429383de85eb0e140f8807305ea0f261e4820f1dd50f26323800d041e0f2217ac4e105ea08c477542f585ea2b82270c4130002) (q (ReplayFast.packedGroup 6 0x70c2d2406b805628ac015806b0b4a1bf4502406b805600d40328a61140a06540ba40658566056a015c02b056e072401a806500d607a417e8135862e04d2035cd5906b601ac76441e9946e26ac254886e80cb144c1d682091a920eb4032825103d204d442e41e983d207d2128ca35062e21b20f4c23f1d810196403886f11b20c4c0cb8c3318e6142403241c980560adc01a81051a920b6c17e410585660eb408f81d7020a09420bac41f0b4a08fc2768bd503ce297c1b88c7080570adc0158518809f047c637817504d2013c126828d00dd00ae15b803503d20bcc01589e505ea1e244cd885d13fe0b740e48dc085eb0c5c1a78c7285e735241d682091d823b1c11f831710b221b40ca8bd4805700ac51b803113fd00ae12e80310f0a265c015885883d30acc6a4800b05e607a417a82fd946e27fc4f284f485eb09744f28c73032a3af2179c2b307ad097650886fd135508c646b883d03eb0c4c19841e9875a043c2f2416386b614d201ac3e3097a0da401a816301c505a632687f282c70b446c440e39282289c500836103de35341648a47006228ea01ac0e3147a00d452b830d119e03ae00f8230806b038c5168a3d143600d4289858f140e00c40ca8e6d14d5038e0b1830d01c628544fe80eb1332097472b40eb942a0c3432988c5069a03ac6548a2306b63bac2288493088e121442d81fb0c562e541da81f518dd03ae1af81e881c7058c18680e30b4a1bc41ca85930b2e166c5d585c30a5a13e40758169047a17046488213842603ba071c16305d6038c67182a481c700d40b182eb061a0b9c16380e3064e069c1798195054a1acc324851085e70ba411840e381c60d6c1f682e51411038e1f680e285d728040ca8d0d147d0b960ca830d18e2079c5d28c250a8a08b45e2851b18dd0b8e1608bbe81c7038c0f4c33919a216820b1c369056e00d40b181b1801a007c32a88cc82c70b8c51587590eb6009c27784eb0a9e2eac5028195174a30345f18c7304f207a40d8816304ae152a171cec105b7009c27784eb0a9e17145d58ebd006206545f18ba5181a1094639825704f207a40d8823f02c61d842a542bf89ee162c1af8ceb05730ae42f342b7944e28ec32a800d140200c40ca8e6d148d00d601a83e283570224012403586d200d40d58557054b0c34118c583040f0adc65041ab806a28042ab81ab09d507765d88a00806b00d40ee8a3b0f1e169400a84f30aa628141038a2a8057065c18984a9047a3a842a68bb50a1200aa0fec4ef0a9e392450341dd83ba0ac4005800d09de153c0fe899b13fe00c46e08a3683fb13bc2a78ebd0062065472489ab13ca31ca0eec2b1001600344ce84f30aa6289c7248a00806b00d451d8a570f1e005416e84c510c607f44a281dd17e507f601a8a3b0f1e0b7452b81fd0f1e0b7411841fd86b60d7c6388a5f140a079c0fe819517f60c242244231859a161c5f2833903bb0d344664035806a08c40ee425b8f121e643c28d4d0ef508c617986df1b1208c45f941dd8152076e0188a00815325045138a471a9a280201ac035015104d642c8e9d10dd02a61638655001a0c9445780531d920c4c2c182dd0dbd014e5138a47062e217a01ac0a901120c2415280a900a604d4260803504b504d609a8a3d1402289c52188c9148e32a40ca81dd047e0d6c0ed8bd6854b0c240548053023e0a945168a3d0f2229ac50382dd047e06545fd8bd503ce29a406284ff17290a9618480a900a60afc01a87890ee21e14152834d032a13b465481b383ce14da01ac2b10bc60b746f385810b0a161c2c58bb50a0617145e7854707da28bc022800d023e01740d9818d084e15cc01a80cd091e03141ad81e7174a327446141b3801a047c0378ad300ee08b401a81b303a50afe18482c71402291c0ca82bf05ca0ffa044c2b10bc6047c03a8c99009e02242e780f680a70ac447183b100a50afe15f8c7b14890afe51e835f148902a615880a8854b08b411f8c6f07621e6211ccde105bd08ce1c6820986e20c520b4c30d0ea627fc0ca8137174a30346e08be3178210a41198239041206c461b81688517090c2cc402b80560b2a144c8a71762230a139c23f098e16620e1c317038631b2007c00f09cd08ee5f688c2842308443cc402b8056018a108c01111b106de0f78dd106c207b20bec7fb0c9a1e320bbc17707b105be1ad849e825b0b6c32240ab877603da054c0250bc502866ab8311032e1ebc75040658f4e0192020c041011e28ac04780410be5023e020808f014236ec0c5835b061202a467183f5187e231a054ca270002356c58a40a1808e0e9a047c4b70083010402382af025a05f40b78a3b01b2193405587fd036e023c52f82111b763aac1b98944811f01040b78a3b0152188c096817d011e011c06c80ab055e19343fe81b710c623341a6847303e202844a2803706b60ce42fa85e10b4216a40ea8a5d181e159c23b8bdb091611f453041b7832613cc2a98d3714b105f60208a1902df01040b6412d80820b5a047c0471b8a2d12020c08f008205bc096830107ea05f2096c16f0082023c0db823b003e0fd4624812c847736ec0c5835b0612356c3ee416f823a010404781b7000205bc1808dbb03160d6c18482eb0b2e2f9419c823187da038a0b7c00102dd08961ad8036836f011c06c834082fb05f46e686bc82fb23641a68dbb0316) (ReplayFast.packedGroup 6 0x9401d88c7146e27fc509899b145a0e5c6e0855317ce022201dc16900a6010405080a9024200ec4678865143628f4503801f1ccd00ee09a80d90a26198c01d88c5107a399c461403b869a04443fa803b0f8d04d6464885f00762852090c02511b2289412e801f148d02a60b480531cea0102029c02500a628b44638a370c6a266c1cb84f70b5202266c18a2680a702240128053119e1e4443289a3002212a450d40a1804a18ea029c089004a028405483970aae048427b85a91b06014c50a4121918a12a441e40a99332213c3bf88b513ca065c5db40a1842226ac43784a9144902260b4802506ae022451688c70c6a266c0508a2b1dca289a050ca2d0142266a044c16900ce0d5c01281210b4a090455d8557006e022405488c50f0e04d450a4121897a05a42ab8357004a18ec050c4b505a9022603c8edb143100ee1cb8441032e154c2a8803b17ce2f3c19d80a5066501ae36f878a804b00dc01280890aae01aa047c8c500221e1a044c2e7011e232c5148a551496285c090834d147101ae012806b011201ac01280a1145a231c51b8789136a289a09acc9f1d75028603380a1072602a4462878713fa28546c185a1186a303c7758135127a176c0f78a230c3a3a5209ac65f093e288c1ad8e7e8153048474e88c3069a2802050c067144a291c46c8a11069a3aac2f3816f12a1022604480671c8628944378a4709e6036427b84eb0aa6166c28480a0811328b47218a3680d700dc0b18a54804b00dc012800d00f20ac42ab83e70cc61954324806b01b2338a03cca49119a0104008878e806b232c008878c804b00941bc8357026a0da2012c037004a292450c8a2b14c22814020823f032a35344a284ed093e07c41b98a5e804b05a418c818b06f205a4012803501220364054402582d205d418c8657004a022403581ab143601e44fe41ab8356251c6a68a06835736242518ebc82eb0c645358a37148e284425180d912a206ac32b4169806e1b5a0b1ca29142e3a74501415b97963232002c2b307da00142ca41379ae2369c64040eb861e081c69240a38ad6333a027c62508f500de0158037009e028c1f1813701d6338c24684f71456166c1868d47145d04de329848d143213dc2cd8d1105fe2872075c093066a03ac0718bb1091a0ba45d882a5140903ae71b85cb0361038e04a85a4814700ac0278095066a290450a8e35144e07744ce404f8056013c01580a3144e040c51640a3805600d401b80a30206038c09b8a5701d6268c5d88a0681d70c3408180eb1c4104de0188a0681c7040c71b8e25003e07f2051c02b006e076c51d82eb006900de0158037012a024c0518a1f146219e44d3894b1d9a282a051c0a306d23b04049809501c6007c14488b481c7024c04a825d02b63622051c09300d702a450a4037805600dc027ca410206299201bc02b098628f4523802b006a289c11f803701c6280405681951c6223240b883970aa600ec5f380a3191100de0158035144e070c0158035133a02440544035942a040c50d402b87c60da40358037009e0b1c01582e7064e0c3401a8175032e06bc0b481a719ce07242398ce3032e12641868335026e058c66b874106b614d430f8235079e132c2d9839c8393080c39e84af13fe0ad451a4169927e05a40b185a4835f289c09b8cd706b616e42c28417147d05d63338ce680d700dc027802b01520a940358ce3032e02a41868175047e0b0460041758bbe02a2027c035005600dc056804f02ea3b240b485a5035e338c0b1c137047a058c66b41af806a00ac673804e82d3065c24c830d066a037c680835b0a6a2f045d4861f04fe05a20bac499061a0cd4513885f032e04dc66b835b0a6a2f045d4861f04fe08f40b4c5850a0237d209bc38d075e13a411e85a4809f00ac01b8035061a04dc0278209071a0bbc2c98bb505960af4152404f854a007c671804f11b104de5138a4710be08fc0d7823309d1013e11f8230806f00ac01a8037009e04dc159864d0cc6339a09bc2b30c9a02a433182a4809f013c6738c510c6a10440f78bb10592340c2d2404f81520be412d403782ea00ac01a82b3009e193401b81370fee006c67341378566193403285a5061a08f40e481d704120e3417781370b2e05a4296823a83af283c2be86fc8393343c75e4037806a0acc027864d00560c3401b85a5039228dc39f89fe8393169418681c903ae349c0ca84d3141d075e0cd825c8393343c0e48a10806f00d4159804f0c9a05d401580370fee0c0466984d3044900de15985e3001a00dc0eb81e908b20dc439a41e99d3a283a0ebca7f14220dc41724037823e0c3417382c708e600dc1ad84d903d228440b484c704e60c041c681d7063e1d1a0f4c19518c1013e0ba802b006a013c2ab8ce6809f0c340f4804f0b4a27946468399026e164c5da8de70f09013e18682b3009e0e341778bc10b260d6c5da8bab18e2379c0f38ba50f09013e2f1804f004907a617c879882eb00d415981750017003400541c9898e0e641454175805605d401a41c38dfa28020bac30d0b22289c5238a01047e227409b81f1071a0824522402b856e146437a802a80d72124437852b1a9a2162015c0351a9200ac15b806b05fa05d40ad893103631bf449d41759a9209720adcd4d1d7901ae01a820f08f500ae15b81b1005628ac015806b10c6065c1898035083e)))) (q (q (ReplayFast.packedGroup 6 0x3dc01b80e7019d03de04383e507c2068426a806f1c7a01e4259406b848a021c00082af00d6048c03781a102d101ae0358009055201ca035c24501ee01ac15640f78046038664a83c51bdd02e615983e5055e05c40d380e10076021c037812303fe111405084d101710286043800900460282070c1a702e20024011800101ee021c0378123014302840708023010e0284004824d0427043c07d40f7834e002407b81ff021e096207bc001034e0acc00483e5055e008c2d3821301ee0ab404586070143043c05040f78012043407b80f904ce097e1db805a84270acc1f282af0b4e069c00484e3052211120d3c171037600ec12281a683770acc1f282af010e0b7c03781c1033a11120d3c2b105660ecc2d281e5034b17c40d386f6817f0abc15881a5010e02fa0d3c2b305621f820b8c171034b069c01181a50346022c0dd8dde834b0acc1f282af0526135c2224171831a0abc158808702e202fe12f81a5024602fa0d2c2130349097e0048023033e068403c82ad01c304340708dee82e30acc15785a50bae0da411e81710a9a154c12f800104d2039c525426980022eac15983e5055e055401b81e709a2111212fc2b10b4a0acc1d981e50dee26dc4f0802109e509760f282b105660ecc1ca86f7009615fa12dc6d50d0604e43504257810e157416f42538436086403142218442087c03141c185260a54037406b838201aa128cdc30081091e0bc8df70bad0916000803a848708f41208af6847708f43e24239955a000452b400f801e282a0bfc17f096d08d61ac823386fa238408587108133078c0118063007a00ec028800111c21b34319865102fe026446d4231823e08be03c8bae845b167c43a422583de00ec25881ce842300040b4417d947200045a1401580420052060c2bf057a0b0c26640b981720304043802302f9030618f8bba817f0c7c03840b9810e008c1588655042219240be806f1776030405c80bf00c634c41fe864f09ba121a108c0230caa08440438097044a01bc07883071ca5089610981a50542061c1838c9484270aac0dd806a8423021c01182b30c8e1934049823902fb06f40d282a11b4903b66748ac08037021c0118399048603b200ac015003605f209ac5110c9a094a07fc54909f903b627d80ff01da0bec29681730b2e04d20fac39303e908263258a46805700ac51c404d801a13cc27b84ef0aa6166c283804c840f0c6c6eb41fd885e24920d9c7c30efa1efc6a687aa83072ed40c181b3111103be1ca80ee83eb0e5c311409d83de0d8404e41e9847a2dda0d7c23f035d073627b85a9048232241cb83491bc906be5bb81d51729013669b83030b8e06346a8804c83370dc476b4193835e13c20c1cbb5175615546f3415183de14fa016c02d059904160f7894e80e70a9c03940eb8306066a051c63107c5005e34e8016811f024408240798046054201dc1cd007612f4051807914060abc0078a0b011e192c294408f80f2028c501800f1416370c50288c314220e4c50082e91d4901e605186d703160abc23d864b0146023c6e18a1914c228ac03c8e66811f023c2d280eb0ca60d5c4748e9681d713cc2a983570e8a3a5c0c9408f9b860104075800d0c6a084404785d10af63142075c4f309ee154c2d483570b5607a4075819283d3355451341938df22852051c03b014612f2075c1931c4d028e04681e9014607d418780eb06be31b41718a2681d729141c380ea83eb0c3c25d8d9703260da2051c1e9014600dc23d8369032607f2051c1f5146e028c51341f5861e07d41f680a314e507d65238a150326214a051c30f014507a623d803703ea00c450c8193147607f40f480310ae107f622984d109261564241830904bd07d60fe837903ea0da20fec209006d00ee1b4803b008e1b5c0fe82b3070207f4103820988f6126c127420783fa1164159830f011a064c1bc835708f60fa471385590a9a10ac16241fd846e02341bc81f5886a14c41ab41db88b2076a0f4c0eb057e297a09bc30f026d07761878c8283b70ac420483e883af102410641af8a5a2f3c0d741c986ee12120e1c23f028f13cc6828565028d035606a8103120906c611f81791a0906be5f28241072e180c10981d283570d8c6d841978042004c3db418b801e0f8a0c1c021003220ba0bac0470d2105be01b8a4e80e70ea4123807282c7003c52041618d2228e209ace3305d9048600e860882230e4c69782ec81b30fbc41d40cf806e292a054c23f16cd02861db80568113033c69a407d8a42285a03dc23f17b615942b08bc505da34bc526406b810e008c6ef4063810e008c01e405386ce3b546d0400f884200ec007402581260822007c169001e010401280310119003e1bc808900a60da42ab81cd00d6065c18884f3001e31cc27585530b9208bc2848cbf00c601f403d83111a1236340c18533089502260b48025049e102c01887330a51019e1ca8c0680a70de40298169004a019c0448999011e27f40188ed914310226012816900ce014c04485a51cb213e4724808c811336cc1274053804a126406f80530ea61d443c48635142627fc0ca84f318e615142a98c0d02aa2f8c0af816104f2095c1224053804a05a4058855701be019c02986570a7603647558a0080a736cc127808d032a3aac30b8c73071a08b463786ee804b00dc01280470dad00ee0238168804b) (q (ReplayFast.packedGroup 6 0xec15782b103c201241be810b0e1a1b9437986d10396049c1878a8e80930a64084402f9ad201a40248063005e01b401083e10046021c037812500f2015c26d807f092e17542f78d5d049501fe15980d301ce23840f180ae80af01a4024806300ae003c03c82af05660dd4036808700de049412b805d005e108401083e1004610ec62e80d301ce238407086b50e22186438d86e3079606b423a818880c701a4024806d001e00841f283e11ad2021c0378125014210ec03f812b0186018c1fc848281430ac42d282b309a20ecc0f2808393621bdc2bf823b08ad01fe04383e507c2008c21d8c5d090101a6024806d00d206ec6b4406980921694036800f0842008415982af008a009c1be820302161adc03f805d010e01a203fc2af0566042c1be82f7045a045c094866a805f012403682a3005e0b7c6b4402f85460124153824b00da003c01082b30562009c05680d700ae11cc0fd8495005e0ecc4d887270d721bdc3748637071609ec0fc4057820e35a2024c2af056205c402b806d001e108401082b307ca0abc02280271ad201740378249024601240ff8069088a1344050406985660abc1be810b0c361b940d6807f0502156c287404987ca0884024806b010639f408f40578012015c034821281070884024806b020901a603c8d6880af0abc158817100da008c0078057021e00240b280f880af037c15783e105620114034828f01ea03cc307805500ae190c133824d064201740bf843b0d7612ac04182630d7d05fe1f283e11ada0f0c2564165855e015c03782f080db059415782b100da0c820b2c2af056205940b8c0870641059615782b106420594004822e82cb003c21b82af0562008c0de83210ac601e401082b307ca0f841588023078a0ef41e18def1b9611c4256814f9362038209ec2b305620ecc4d8825a819326c40644127894e2a4208fc2b3055e08d2082c2b307ca0abc237823281c30acc47083590e29032611682f7024e2e7a007c021074a003a04cc2b3013211f41ac409980420acc1f2846f11c20264366867d02721a6a05ec375019102be0bf86cc805f0f940fd84951b8d00862eb80bd015e00841598009056201e411885a503ca038412e82430dee26dc0fa89e1005e2bda070c021015e02f400482310b4a03841fa82b305622d1456e801b16b1038615984bc817b02f40578021001208c205ec0bd03ce1694057802306d208f42b7817301c102f60008105015e021c01082af0046047c108813d01ae02f403781a1037a01e415684bf108d04f60318d3107ca13441fe8482823f30640b44105815e021c01082b3055e0ac408380d7020a042408f8375027a053c00082391492297c1af81f10dc9053e0a782b3056237140a782b10b4a05944908b8d108a297a0b2c2b105660ecc15781f10dca1ba41af862c829f0acc15782b114762ce45a28b4d00020d7c1d989d70e3d04f6159811f05621694004813d029e36ac1d989d70e3e1cb43748475070e2d5c0c98b6c829f0acc157849900020da40be8a45147a08f41ca8bea827b1694159813d00020da40258a69093a233a09ec2b10b4a0acc1d983f515761ba40f8804b14d104261598009055e0dd40654107810e00240318d6b0192033c082c1c1040102be057803b056205b401d83f505660914157810511062c1c58a8b0b03522c4a082c03b07ea0914082850b055e04b41c38b4103ba2db2082c2b30dc20852073c3e50172108a069c2b307ca0d641e083bd077e016c6c5846c819f002406b8219019102be05782a1054607845ca80e701a502be06780af172a034e383803a815f02bc01180d3055a09b4137805b03c603de1de846881a7008400481fb01ae03241ad803b048a0acc15782b1065e1b9c348816d1b5a142a067c0af01a6372c06980af0042033c15682751aea11ea067c1fb01ae033a069c5d701a62e54073c03b07e606d455c84fc81a7008405780390076008c0f1849301a60ab4315826f077a016a069c02703f6035c069813d0d16053c34740d3843e19dc34280d30c41033e24a822a81730f94237827108d502be23d81650116008c02c40398046068c04581b900b1008601082a3054e00e40358245092a02bc05c82170436039c28280cf05660ac41d983b501be043c5ca829f0ca21b3438881070c65033e122803b0012181c12681a50b4902be0108039092a0acc1f282af03920acc15783770042086c0118219008600e4035849501ce0b6410b81e7019e02bc01d82b305622e5442080f706c21b8413b8d2503b22c7207bc67f027e1392073c3e50c21033e0108039092a01ac1f285050c1a02e410d8217055e14145ca8401015f1b4433080af0c4d02e624a82b307ca0abc0e4406b85660f94157804904a60722024c2270452018a01cc2b3055e0df41018039019e00e4159820306860acc157837d01ed00e602482b304060abc1be806b020a2c6c52981ef00721b92035c2b307a9008615982af01720df4101806b01ce01241ea82af020a2c6c5298b83168207bc010892b15dd04161b086e503de0422073c2b30172080c157837d019e039c07bc34b06be1b940f8839a81cf0acc1a140cf85660abc0fb86e506ce0d8c1ed4039856600e41b582af06c20d42035c0b9048a000403585a5019e0b7c0c683690bae08f46128d0b0209033e03585a50002091415982af0bae) (ReplayFast.packedGroup 6 0x4004810316c2370c1f7801b0012040c017863116ba1ef40d58d3d16bd015600d802f03de1a4401c4049803600bc0f7826080730024081802f007628e40b18251192e33343c5401f803600bc0f7800906c2358c5fb85a10b520c2461a8bab0ace02dc0aa81c70449006e0048103089d00262eb836900aa00bc0f78049012a011c004801b003e22f42e98918803f00e400dc009005e01540248095008e267c1f38ecc801300242b2805909e50026024809500aa006c00f88b5008e05a401781ef001233945ed88d70702236202cc055003e00bc0f7855f0ac22eac2a7815302ae00ec0248095005e02b400185570332198a00fc055005e07bc00f805900b6119c2af85611756153c0a9813b1bd9016e0f78145027e37b45d6815280b300bc02bc1ef1bee077c09c8d44803f038c024401b807201540248095005e006c00f8ecd133a0fb470d401f80aa00bc0f78049012a0e1c00f83670c7a0534703401b809201540238169046e00ec04a81db0b4a015c20d8557003e291c00d8a3a80af3b340174055880a12dc02483a5012a011c02a81690f0a015c11b8a1080af00ec4cb802f015a090402b82d7040e360428b87f280af090401d8399180e1fcc00d89fc80ab12dc02483a508be015c02a82dd002200bc04a899700761fcc4fe8101047a107c23180e9031a01dc143405780aa0b74008802f012a000c4cb89fd1bee118c0b9807700b101560238a0280a305242b740498dce12f2022c01103de329c0448d3b1a8a0d9408d827d02be0f3201cc3ab074a076400e8038807f00bc0f781cf086a157c1b3863c80733994017c039005e024c01f86dd1c6900fe01c83f50c5100e601c802f008a175c01f80410aae024408185a500923b6451d40498122040c2d280930002275c024403f820600e46e18163007e00e46e18369014600bc08180450072370c0b18031012215fc1f78e490aa22f3c0e881d91215012602086cf0206388c3678001120e03945a7404582060124500403d8e920d5201cc369008a00e401e804982060dea022c039007a040c500403d820600bc048803d133a00fe1f784a0807b175c081803d119200041c885fd122500f62eb823d0206048401d8037007a15dc51d403d8bae08f409080370076040c004839500ce2fac3fc8a450702291c55f801b1486155c22881cc8073040c0b0402f8b460fb41fa8948804732d4553400f801e1922010c64d001f0f941f08021001e00bc01f803d00ba008c21f843903d606fc0d182a305320a340f0803909660ee41a9403985660024158803901560eca01cc2b10566002407e89b1172a0382011c03f001e135c022808b0046012402882ad0072134401e805d005e008415980090562044c02a805701f635844d8870f0d72018433740578226017401d82b307ca0abc158826704ca09ac031805a80ab017401d82b307ca0abc15883b7076a0ee402a805e80a30acc1f282af01ae125410d81c88093003c01f84d109ae00f402e802100120124153824d00a207ec09784e305660ac42d283b30191014601f800f09a2135c02482a7049a008c24a8045011600f402e82b300120f94157848506ee03146b08187021e097c07d4049807e003c26b804501160ab4011804903c603dc02a4049807e003c26b804501160ab4011804900860f840178039087a134401e805d0076008415982af05620144034805b04ea0fdc6ba80d300ad01a602e803b05660f9415782b10786018e1de805f88e2015e47086cd0e161004187812680a30434028813c80ab362c6af4049807e003c26b80450116059c15683e1005e00e421e83f908e60084011811300aa01240ff4055807e003c26b80450116059c156811307c200bc01c843d07f211cc01083e5004612142828049815a0acc06980e711c2078c32887170c66026c0684045801e0f840178039087a00fc2688021004631742268563056600241f282b107860edc1de83c508d601540c3826701f6053a01cc00f007e135c01e805d007100f601f802f001e00841168087177601c40228c9900920114007802f010e01c41f080230872015c05d803c80af0f84007802f0872021c01f83e50046317424140498562169415983e109a207941118082808b003c0178bbb0342021c038803f05660f94157806b03fe111405f819c807f00bc007842100420acc1578045004e00fc02e80871776012417b837d0406042c38686e50c360cb4040850f0bfe015c3928431010a1c8202bc283099e07cc25b4049801e00bc01f8bbb0342067c043802105660f941f082b10046326408380d7055a05ac024843918ba0f0c06980b911c201e438a84ad1361012601f800f005e2eec0d0819f020e035c156816b010e01c464c802107c2008c6d5807f092e044c6c885ef1bdd00fe017800f07c2008c01f844d037a10f201fc05700920acc00482af007e035c1ba805f053a0a5c065405f85660abc1ba800904020ab40658d6100e636aa01fc05705660024157805f017a01246d5800900ae00fc01d8201043a085c6a980cf0131017e004804900ae00fc01d80c5018e080410e821708fe059c04c403f853a0a5c062403d807e0fec01e405780920084159822d005e0abc1be810b025e1c34335806100be1adc30d829b0116068a024c021005e003c1f0843f087207ac0df856903460a3415182b3045a))) (q (ReplayFast.packedGroup 6 0x141b482e7002216941ca85d7047a0ecc0f286f7148e000c4a0802f03de35e4006803f00f5000e00580028023004c2eb80270aae13dc2cd84ef002a0fb40088a731c86001a00ac369148e28fc11f811080270da4013855709d6062c203847b08a61ccc0038011147e00a42868434802313ac01d82d103063622007c2af0015001e34886d6800b0014003850b000e1ac408e80ff000f00ec002c007096e001c54280070566002c00780050c2a0812002c00f05660014005806503d21692007c007011a0fd42194007800e117423d4007800e00442eb4007800e0acc005800f06d2290c5228033041e1692008c007025a10d2007c0070566002c23d820f07ea16941b480331d7d001e2698007000a004408c4007801e001c2eb400f808e05d40b44007806e0fd401b8007001e0054477879d000a004c1f9851508aa2a7401e82d7011e0e444d74015800e00dc00a80370002001c00b8b670cda1f0a00bc2b30016070c01b400f806e00140078001002e21f4105889b047e2f54351819b1131005e01b8007001e03fc00ac001000a1eac47683f3030a2b8c0cd8ae4801f001c01b800f045a2a0454e8caf062e017a007c22d000e00dc16b8caf00b6014c22a8514800f005400b8037000a2a0454e820b000e2024021800f05ae16941748054802f005400280370002082c00b857f09a613b40f381f111322b940248b64802f005401b812d000a003c00b8899105a1a7c57240178746009200ac017006e00540008021000a006c2bf812d18720fcc416819b1055006e00b8037002a0004323800d028e19940544017802a00dc0008005025a2b940cd8706802b00dc4778021006e001440488dd03b205dc099823f135e0194102401183b6006a002c04d0022005c00281750062011c1598a170076295400f816f1b020eb44cf802f002a28e2002c017002200c402681ef000a008c2bf84ed06d211ec0ca81d70145008e1d6801d00460da423d801f041a1024318402380620cba00ec03b1b0200da002c01107ea00dc2048004802f004401183a5006e075c2944011802e00440114017808a004402681ef002e00d400e83f5008e24ac0be401d808e0acc009801d00b900d600b8011008e008401a80470022011402681ef09e600e4495856500a239844654017809a07bc0228011008e005c27980390aca2f6c0288e611a56232a028c04700a20004528801b02dd01460238b8100362dfa00bc047002d0116008804700f900461b48011008a11ec00d8037000201340f783f5036601442fb802101d5014611f805112550116022852480a70fcc01b404585ae004422a801b00a637fc3ce802109bd004602680590022006c0228c2908aa014e01e80ec808b037401b4011809a14940f78369002218bc06e836907d6004606e80090ebe1d7446a81ef0022328c0178044809b013422185b500ae075c029405f8bda0812029c6db006d0136026805705ce0fc41fa803700362532026c05705ce1b6401b85790037006c02c8369031e01341fa85d700a600041bd405389e22f3c02983ef12ea2d840f78bda80a708140d88a9a809b0de404682b3009a014c1f6894903de2f6c3258a72809b00ec159894100be008432387f9009a28fa02fc1ef0aae24ac104405982da093a02bc0470695006e00d83f51d7a169400d83f501620acc02f83ed005e2522029c2b30aca017c279401b8b4a011c02b8a39144e280451d8a15128208f40f78059148a006c0a8855f02ae2ed4607805280b3285411e8a3f0d2e291c0e983990aca1584697865880af1694031805705d22a346fb81791535015e2eb823d18720164123897500ae175a02cc2b30026007402c406395022b544b080010afe05440a185f680c300843314023808e008a01ec30d190200f4636405582b60154102403d86b60e3401e40038006064a02fc00302690056001801480bb000c0e2402b800600aa02dc003026d002e001800a80b3000c0c040558006339a024c00302f5010e0018512807f000c32b40218006008201ec003068d00d60cb803480733aac2eb40338806175a017cecd0bad007e6a685d6803733942eb400980ba00ea001c0090206117c00f80330a8a000c00f80090206232400d8033005e07bc00483f30002150c5e781cf03aa176400f81031226243c0d58b95122100ce00f801b005e07bc00481030066055420a80038006006c0048103066a232406a81fd04a21b3c2794033803e002400d802f03de15940e781030066054a001c01b005e07bc0048103007205540a980030aca073c019c1411191000e0ab818d005e00241b0801b03de040c00185890a3e0b346ed8523016a0b64184811500c20334019807500861dba01cc02f00120d8400d81ef020615142a185890a3e2f9c5e782cd1bb602cc2918d63067a073c1c1832b07a2119401e401f803600bc0f7800900720d8400f8545175612e200fc039009200bc004801b1af6040c521803b03de0d840f682cf061206dc16c8335015a025c00f82c702aa054c0c6815700ea0b4c078820306fa00fc05287368093006c004802f036e07bc1b081ed059e0cac19a80ad012e007c1c1809d09ca037c081865b0092157c2b282e1186a2eac5f3858d0a46055419e853907a20a1201cc01b005e07bc00481030072196c2af8c0f00920fcc1f7805500b201043de405987de) (q (ReplayFast.packedGroup 4 0xc1b48557028e13cc11f853d0a8a15943e1891302ba036c5e140058bae0da40018007000a08fc12a8149028d00160018001000a0362003c0030bae0da4000800503b2001c11f87dc800f175c1b480030296051a002c00506d2175c001811d0032051c0e581411a3500161b485d7023a000c00c83a0800304740008003811a001425e83690012175c0018a3b0062291c11f82b10016001c015801d08120e345f5804f1489002e6e181628013002c00480071b86062a005c0030a31002601b803b003a0edc6b240038012000c173800b001a003c00380410dbd003e15c80a6801b003c15d800680170024005855700421442005c03b03160d6c64b8007001203041f68a7106d2062c004835b0bae00ec64b80070182002c1f68a73035e3b12005cec5197a10d2004c3690006062c17385d7001200ec3ab878b0082001c00684f709e213ac005859b179e2eac2d2801106b60d841af8941148a31c40f3892b03a6055404f8a4680231d5c3aa8c4b18da179c053838f06160e0c1ee400d800601843c5400386d2062c2eb8009007600442d2823d072a000c02587570016003401f800717d629140ac81e718320d6c2dd85a1176a00b4338400b86d2175c11e84f1005e2f3472b85751b3a107c296832906fe0f4c0c8813101dd000e00885a50096) (ReplayFast.packedGroup 0 0x183f5000a0084000811d0bae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22095 : (runProg 6 (evenMask 217) (s22095,get4 s22095 0) p22095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h69 h74 h82 h83 h85 h89 h98 h110 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s22095 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z6954 u82 82) u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R (R Z7491 u82 82) u83 83) u98 98),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3881⟩,⟨⟨Z375,(R Z7116 u85 85),Z375,Z375⟩,⟨(R u32 Z1577 32),(R (R (R Z7568 u83 83) u85 85) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z3046 u115 115),Z4294⟩,⟨⟨Z676,(R (R Z7245 u74 74) u89 89),Z676,Z676⟩,⟨Z1931,(R (R Z7681 u85 85) u118 118),Z1931,Z1931⟩,Z3339,Z4602⟩,⟨⟨Z1119,Z7367,Z1119,Z1119⟩,⟨(R u48 Z2249 48),Z7795,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3642,(R Z6780 u83 83)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6992 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1451 96),(R (R Z7509 u82 82) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2787,Z4060⟩,⟨⟨Z475,(R Z7165 u118 118),Z475,Z475⟩,⟨(R u96 Z1643 96),(R (R Z7595 u83 83) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3121,Z4352⟩,⟨⟨Z762,(R Z7270 u74 74),Z762,Z762⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7708 u89 89),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3430,Z4680⟩,⟨⟨Z1194,(R Z7403 u82 82),Z1194,Z1194⟩,⟨(R u110 Z2327 110),(R Z7848 u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3699,(R (R Z6813 u83 83) u118 118)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7042 u74 74) u89 89),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1485,(R (R Z7527 u82 82) u98 98),Z1485,Z1485⟩,Z2840,Z4134⟩,⟨⟨Z551,(R Z7201 u74 74),Z551,Z551⟩,⟨(R u50 Z1731 50),(R (R Z7623 u83 83) u118 118),(R u50 Z1731 50),(R u50 Z1731 50)⟩,(R u110 Z3203 110),Z4422⟩,⟨⟨(R u50 Z898 50),(R (R Z7310 u82 82) u98 98),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z2131,(R Z7739 u98 98),Z2131,Z2131⟩,Z3501,Z5561⟩,⟨⟨(R u96 Z1238 96),(R (R Z7429 u85 85) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u110 Z2387 110) 112),Z3764,(R Z6846 u98 98)⟩⟩,⟨⟨⟨Z320,(R Z7086 u82 82),Z320,Z320⟩,⟨(R u32 Z1534 32),(R Z7545 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u50 Z2964 50),Z4204⟩,⟨⟨Z621,(R (R Z7220 u74 74) u83 83),Z621,Z621⟩,⟨(R Z1844 u52 52),(R (R Z7648 u85 85) u98 98),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u48 (R u32 Z3274 32) 48),Z4478⟩,⟨⟨Z997,(R (R Z7333 u85 85) u98 98),Z997,Z997⟩,⟨Z2204,(R (R Z7762 u98 98) u118 118),Z2204,Z2204⟩,Z3557,(R Z6397 u82 82)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z7452 u98 98),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u113 Z2516 113),Z3861,(R Z6927 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6961 u83 83) u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1418 32),(R (R (R Z7496 u82 82) u83 83) u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2719 113),Z3978⟩,⟨⟨Z382,(R Z7125 u89 89),Z382,Z382⟩,⟨(R u32 Z1582 32),(R (R Z7576 u83 83) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3051 u115 115),Z4314⟩,⟨⟨(R Z695 u46 46),(R (R Z7250 u74 74) u98 98),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1977,(R (R Z7689 u89 89) u98 98),Z1977,Z1977⟩,Z3384,Z4618⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7380,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2259 48),Z7812,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3649,(R (R Z6795 u82 82) u89 89)⟩⟩,⟨⟨⟨Z153,(R Z6997 u98 98),Z153,Z153⟩,⟨(R u96 Z1458 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2813 u51 51) u53 53),Z4074⟩,⟨⟨(R Z483 u9 9),(R (R Z7177 u74 74) u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1649 96),(R Z7602 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3133,Z4370⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7276 u74 74),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u48 Z2032 48),(R Z7714 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3437,Z4702⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7408 u82 82),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u110 Z2331 110),Z3706,(R Z6817 u83 83)⟩⟩,⟨⟨⟨Z262,(R Z7054 u82 82),Z262,Z262⟩,⟨Z1508,(R Z7531 u82 82),Z1508,Z1508⟩,(R Z2865 u52 52),Z4146⟩,⟨⟨(R Z562 u67 67),(R (R (R Z7205 u74 74) u82 82) u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1770,(R Z7627 u83 83),Z1770,Z1770⟩,Z3223,Z4438⟩,⟨⟨(R u50 Z902 50),(R (R Z7315 u82 82) u118 118),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z2136,(R Z7744 u98 98),Z2136,Z2136⟩,Z3508,(R (R Z6195 u74 74) u98 98)⟩,⟨⟨(R u96 Z1247 96),(R Z7436 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u110 Z2399 110),Z3824,(R Z6889 u85 85)⟩⟩,⟨⟨⟨Z335,(R Z7091 u82 82),Z335,Z335⟩,⟨(R u96 Z1548 96),(R Z7550 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2988,Z4218⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7226 u74 74) u83 83),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1873,(R Z7653 u85 85),Z1873,Z1873⟩,Z3317,Z4496⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z7343 u89 89) u98 98),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2211,(R Z7766 u98 98),Z2211,Z2211⟩,Z3572,(R Z6529 u89 89)⟩,⟨⟨Z1362,(R Z7463 u118 118),Z1362,Z1362⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3869,(R Z6936 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6974 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1425 32),(R (R Z7500 u82 82) u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u50 Z2747 50),Z3998⟩,⟨⟨(R u65 Z443 65),(R Z7129 u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1602 96),(R (R Z7580 u83 83) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z3078 u52 52),Z4326⟩,⟨⟨(R u110 Z707 110),(R (R Z7255 u74 74) u98 98),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1993,(R (R Z7694 u89 89) u98 98),Z1993,Z1993⟩,Z3395,Z4652⟩,⟨⟨Z1159,Z7394,Z1159,Z1159⟩,⟨Z2307,(R Z7824 u118 118),Z2307,Z2307⟩,Z3656,(R Z6799 u82 82)⟩⟩,⟨⟨⟨Z160,(R Z7011 u118 118),Z160,Z160⟩,⟨Z1472,(R (R Z7518 u82 82) u89 89),Z1472,Z1472⟩,Z2822,Z4094⟩,⟨⟨Z531,(R Z7185 u74 74),Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7608 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3156,Z4386⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7293 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2044 48),(R (R Z7724 u89 89) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3451,Z4722⟩,⟨⟨(R u32 Z1212 32),(R Z7415 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2341,Z3733,(R (R Z6829 u89 89) u98 98)⟩⟩,⟨⟨⟨Z287,(R Z7072 u98 98),Z287,Z287⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7536 u82 82),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u113 Z2921 113),Z4164⟩,⟨⟨Z588,(R (R (R Z7210 u74 74) u82 82) u118 118),Z588,Z588⟩,⟨Z1796,(R Z7631 u83 83),Z1796,Z1796⟩,Z3248,Z4448⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7319 u82 82),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2156,(R (R Z7749 u98 98) u118 118),Z2156,Z2156⟩,Z3522,(R (R Z6357 u82 82) u89 89)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7443 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2405 48),Z3830,Z6899⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7097 u83 83) u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R (R Z7559 u82 82) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2997 u114 114),Z4246⟩,⟨⟨Z645,(R (R (R Z7233 u74 74) u85 85) u118 118),Z645,Z645⟩,⟨Z1899,(R (R Z7662 u85 85) u118 118),Z1899,Z1899⟩,Z3323,Z4530⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7354 u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2231,Z7774,Z2231,Z2231⟩,Z3615,(R (R Z6750 u74 74) u82 82)⟩,⟨⟨Z1375,(R Z7482 u118 118),Z1375,Z1375⟩,(R u50 (R u49 Z2530 49) 50),Z3873,Z6945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6984 u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1444 96),(R (R Z7504 u82 82) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u50 Z2751 50),Z4024⟩,⟨⟨Z471,(R Z7135 u98 98),Z471,Z471⟩,⟨(R u96 Z1606 96),(R (R Z7590 u83 83) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3105,Z4342⟩,⟨⟨Z747,(R (R Z7260 u74 74) u118 118),Z747,Z747⟩,⟨Z2016,(R Z7702 u89 89),Z2016,Z2016⟩,Z3420,Z4666⟩,⟨⟨Z1166,(R (R Z7399 u82 82) u85 85),Z1166,Z1166⟩,⟨Z2315,Z7830,Z2315,Z2315⟩,Z3668,(R Z6805 u82 82)⟩⟩,⟨⟨⟨Z184,(R Z7029 u118 118),Z184,Z184⟩,⟨Z1480,(R (R Z7522 u82 82) u98 98),Z1480,Z1480⟩,(R Z2834 u115 115),Z4114⟩,⟨⟨Z539,(R (R Z7191 u74 74) u89 89),Z539,Z539⟩,⟨(R u50 Z1726 50),(R (R Z7613 u83 83) u118 118),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R Z3182 u46 46),Z4404⟩,⟨⟨Z894,Z7306,Z894,Z894⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7733 u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3460,Z5455⟩,⟨⟨(R u96 Z1229 96),(R Z7420 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2377 110) 112),Z3758,(R Z6840 u98 98)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z7082 u82 82) u83 83),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1522 32),(R (R Z7541 u82 82) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2933 113),Z4182⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z7214 u74 74) u82 82),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1818,(R (R Z7643 u85 85) u98 98),Z1818,Z1818⟩,(R (R Z3258 u111 111) u128 128),Z4462⟩,⟨⟨Z990,(R Z7325 u83 83),Z990,Z990⟩,⟨(R (R (R Z2186 u74 74) u98 98) u108 108),(R Z7753 u98 98),(R (R (R Z2186 u74 74) u98 98) u108 108),(R (R (R Z2186 u74 74) u98 98) u108 108)⟩,Z3531,(R Z6369 u82 82)⟩,⟨⟨Z1315,(R (R Z7448 u98 98) u118 118),Z1315,Z1315⟩,(R u48 Z2409 48),Z3855,(R Z6909 u74 74)⟩⟩,⟨⟨⟨Z354,(R Z7105 u83 83),Z354,Z354⟩,⟨(R u32 Z1573 32),(R Z7563 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z3025 u51 51) u57 57),Z4270⟩,⟨⟨(R Z666 u69 69),(R (R (R Z7238 u74 74) u89 89) u98 98),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1922 u69 69),(R (R Z7668 u85 85) u118 118),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3328,Z4538⟩,⟨⟨Z1102,(R Z7359 u98 98),Z1102,Z1102⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7787 u118 118),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3619,(R (R Z6759 u74 74) u118 118)⟩,⟨⟨Z1385,Z7487,Z1385,Z1385⟩,(R u116 Z2672 116),Z3877,(R (R Z6949 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6956 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7492 u82 82) u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3885⟩,⟨⟨Z377,(R (R Z7118 u89 89) u98 98),Z377,Z377⟩,⟨(R u32 Z1579 32),(R (R Z7570 u83 83) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z3047 u115 115),Z4296⟩,⟨⟨Z677,(R (R Z7246 u74 74) u89 89),Z677,Z677⟩,⟨Z1934,(R Z7685 u85 85),Z1934,Z1934⟩,Z3351,Z4606⟩,⟨⟨Z1121,(R Z7372 u118 118),Z1121,Z1121⟩,⟨(R u48 Z2253 48),Z7796,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3644,(R Z6783 u98 98)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6993 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1452 96),(R (R Z7510 u82 82) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2807,Z4062⟩,⟨⟨Z477,Z7168,Z477,Z477⟩,⟨(R u96 Z1644 96),(R (R Z7596 u83 83) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3128 u57 57),Z4354⟩,⟨⟨Z764,(R (R Z7273 u74 74) u118 118),Z764,Z764⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7709 u89 89),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3432,Z4686⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7404 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u110 Z2328 110),Z7850,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3701,(R Z6814 u83 83)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7043 u74 74) u98 98),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1486,(R (R Z7528 u82 82) u98 98),Z1486,Z1486⟩,(R Z2861 u52 52),Z4136⟩,⟨⟨Z557,(R (R (R Z7202 u74 74) u82 82) u83 83),Z557,Z557⟩,⟨(R u50 Z1732 50),(R (R Z7624 u83 83) u118 118),(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R (R Z3206 u118 118) u128 128),Z4426⟩,⟨⟨(R u50 Z899 50),(R Z7311 u82 82),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z2133,(R Z7740 u98 98),Z2133,Z2133⟩,Z3503,Z5662⟩,⟨⟨(R u96 Z1241 96),(R Z7431 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u110 Z2388 110) 112),Z3820,(R Z6847 u98 98)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7087 u82 82),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1535 32),(R (R Z7547 u82 82) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2965,Z4206⟩,⟨⟨Z622,(R (R (R Z7222 u74 74) u83 83) u118 118),Z622,Z622⟩,⟨(R u116 Z1854 116),(R (R Z7649 u85 85) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u48 (R u32 Z3280 32) 48),Z4488⟩,⟨⟨(R Z1015 u52 52),(R Z7335 u85 85),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2205,(R Z7763 u98 98),Z2205,Z2205⟩,Z3559,(R (R Z6453 u85 85) u98 98)⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z7453,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u113 Z2517 113),Z3863,(R Z6932 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z6966 u83 83) u118 118),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1419 32),(R (R Z7497 u82 82) u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2724 113),Z3986⟩,⟨⟨Z391,(R Z7126 u89 89),Z391,Z391⟩,⟨(R u96 Z1599 96),(R (R Z7577 u83 83) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3052,Z4316⟩,⟨⟨(R Z697 u46 46),(R (R (R Z7252 u74 74) u98 98) u118 118),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1978,(R (R Z7690 u89 89) u98 98),Z1978,Z1978⟩,Z3385,Z4624⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7388 u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2261 48),Z7815,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3651,(R (R Z6796 u82 82) u98 98)⟩⟩,⟨⟨⟨Z154,(R Z6998 u98 98),Z154,Z154⟩,⟨Z1463,(R (R Z7514 u82 82) u89 89),Z1463,Z1463⟩,Z2815,Z4078⟩,⟨⟨(R Z484 u9 9),(R (R Z7178 u74 74) u98 98),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1652 96),(R Z7603 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3135,Z4374⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7283 u74 74) u118 118),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u48 Z2035 48),(R Z7715 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3445,Z4706⟩,⟨⟨(R u32 Z1203 32),(R Z7410 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2338,Z3708,(R (R Z6819 u85 85) u98 98)⟩⟩,⟨⟨⟨Z267,(R Z7055 u83 83),Z267,Z267⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7532 u82 82),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2866 u52 52),Z4150⟩,⟨⟨(R Z564 u67 67),(R (R Z7206 u74 74) u82 82),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7628 u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3234,Z4442⟩,⟨⟨(R u50 Z903 50),(R Z7316 u82 82),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z2144,(R Z7745 u98 98),Z2144,Z2144⟩,Z3510,(R Z6307 u89 89)⟩,⟨⟨Z1255,(R Z7437 u89 89),Z1255,Z1255⟩,(R u48 Z2402 48),Z3825,(R Z6890 u89 89)⟩⟩,⟨⟨⟨Z336,(R Z7092 u82 82),Z336,Z336⟩,⟨(R u96 Z1549 96),(R Z7551 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2993 u114 114),Z4232⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7655 u85 85) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3319,Z4518⟩,⟨⟨Z1044,(R Z7345 u89 89),Z1044,Z1044⟩,⟨Z2212,(R Z7767 u98 98),Z2212,Z2212⟩,Z3589,Z6716⟩,⟨⟨Z1371,Z7473,Z1371,Z1371⟩,(R u50 (R u49 Z2527 49) 50),Z3870,Z6938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6977 u85 85) u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1426 32),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2748,Z4006⟩,⟨⟨(R u65 Z447 65),(R (R Z7132 u98 98) u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1603 96),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 Z3080 116),Z4330⟩,⟨⟨(R u110 Z717 110),(R (R Z7256 u74 74) u98 98),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1996,(R (R Z7695 u89 89) u98 98),Z1996,Z1996⟩,Z3397,Z4654⟩,⟨⟨Z1160,Z7396,Z1160,Z1160⟩,⟨Z2312,(R Z7825 u118 118),Z2312,Z2312⟩,Z3663,(R (R Z6801 u82 82) u118 118)⟩⟩,⟨⟨⟨Z161,(R Z7017 u118 118),Z161,Z161⟩,⟨Z1474,(R (R Z7519 u82 82) u89 89),Z1474,Z1474⟩,Z2823,Z4096⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7186 u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7609 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3157,Z4392⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7297 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2050 48),(R (R Z7725 u89 89) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3452,Z4730⟩,⟨⟨(R u32 Z1216 32),(R Z7416 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2347 u111 111),Z3739,(R (R Z6834 u89 89) u118 118)⟩⟩,⟨⟨⟨Z291,(R Z7077 u118 118),Z291,Z291⟩,⟨Z1519,(R Z7537 u82 82),Z1519,Z1519⟩,(R u113 Z2924 113),Z4170⟩,⟨⟨Z590,(R (R Z7211 u74 74) u82 82),Z590,Z590⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7632 u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3250,Z4450⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7322 u83 83) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z2157 u46 46),(R Z7750 u98 98),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3524,(R (R Z6359 u82 82) u89 89)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7444 u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2406 48),Z3831,(R Z6902 u74 74)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7099 u83 83),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R (R Z7560 u82 82) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2999,Z4254⟩,⟨⟨Z647,(R (R Z7235 u74 74) u85 85),Z647,Z647⟩,⟨Z1911,(R Z7664 u85 85),Z1911,Z1911⟩,Z3325,Z4532⟩,⟨⟨Z1095,(R Z7355 u98 98),Z1095,Z1095⟩,⟨Z2235,Z7775,Z2235,Z2235⟩,Z3616,(R (R Z6752 u74 74) u85 85)⟩,⟨⟨Z1376,Z7483,Z1376,Z1376⟩,(R u50 (R u49 Z2531 49) 50),Z3874,(R (R Z6946 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6985 u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1445 96),(R (R Z7505 u82 82) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u50 Z2752 50),Z4028⟩,⟨⟨Z472,(R Z7136 u98 98),Z472,Z472⟩,⟨(R u96 Z1607 96),(R (R (R Z7592 u83 83) u98 98) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3108,Z4344⟩,⟨⟨Z748,(R Z7262 u74 74),Z748,Z748⟩,⟨Z2019,(R Z7703 u89 89),Z2019,Z2019⟩,Z3424,Z4672⟩,⟨⟨Z1167,(R (R Z7400 u82 82) u89 89),Z1167,Z1167⟩,⟨(R Z2316 u46 46),(R Z7843 u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3670,(R (R Z6806 u83 83) u85 85)⟩⟩,⟨⟨⟨Z186,(R Z7030 u118 118),Z186,Z186⟩,⟨Z1481,(R (R Z7523 u82 82) u98 98),Z1481,Z1481⟩,(R Z2835 u115 115),Z4122⟩,⟨⟨Z544,(R (R Z7192 u74 74) u98 98),Z544,Z544⟩,⟨Z1727,(R Z7615 u83 83),Z1727,Z1727⟩,(R Z3184 u46 46),Z4408⟩,⟨⟨Z895,(R (R Z7307 u82 82) u83 83),Z895,Z895⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7734 u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3467,Z5514⟩,⟨⟨(R u96 Z1232 96),(R Z7422 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2378 110) 112),Z3759,(R Z6841 u98 98)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7083 u82 82) u85 85),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1531 32),(R Z7542 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2936 113),Z4186⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z7216 u74 74) u83 83) u89 89),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1819,(R (R Z7644 u85 85) u98 98),Z1819,Z1819⟩,(R (R Z3260 u111 111) u128 128),Z4466⟩,⟨⟨Z991,(R (R Z7327 u83 83) u118 118),Z991,Z991⟩,⟨Z2189,(R (R Z7759 u98 98) u118 118),Z2189,Z2189⟩,Z3536,(R Z6371 u82 82)⟩,⟨⟨Z1316,(R Z7449 u98 98),Z1316,Z1316⟩,(R u48 Z2411 48),Z3856,(R (R Z6912 u74 74) u118 118)⟩⟩,⟨⟨⟨Z359,(R (R Z7107 u85 85) u89 89),Z359,Z359⟩,⟨(R u32 Z1574 32),(R Z7564 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z3031,Z4286⟩,⟨⟨(R Z669 u69 69),(R (R Z7239 u74 74) u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1923 u69 69),(R Z7672 u85 85),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3333,Z4546⟩,⟨⟨Z1105,(R Z7360 u98 98),Z1105,Z1105⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7789 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3620,(R Z6765 u82 82)⟩,⟨⟨Z1396,Z7488,Z1396,Z1396⟩,(R u116 Z2673 116),Z3878,(R Z6950 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6957 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7493 u82 82) u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3886⟩,⟨⟨Z378,(R (R Z7123 u89 89) u118 118),Z378,Z378⟩,⟨(R u32 Z1580 32),(R (R (R Z7573 u83 83) u85 85) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z3049 u115 115),Z4304⟩,⟨⟨Z692,(R (R Z7248 u74 74) u98 98),Z692,Z692⟩,⟨Z1943,(R Z7687 u85 85),Z1943,Z1943⟩,Z3352,Z4610⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7373,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2254 48),(R Z7808 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3645,(R (R Z6793 u82 82) u83 83)⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R Z6994 u98 98),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u96 Z1456 96),(R (R Z7511 u82 82) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2809 u51 51) u53 53),Z4070⟩,⟨⟨Z478,Z7170,Z478,Z478⟩,⟨(R u96 Z1645 96),(R Z7598 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z3130 u53 53) u57 57),Z4362⟩,⟨⟨Z767,(R Z7274 u74 74),Z767,Z767⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z7711 u89 89),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3433,Z4692⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7406 u82 82) u118 118),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u110 Z2329 110),Z3703,(R Z6815 u83 83)⟩⟩,⟨⟨⟨Z247,(R (R Z7048 u74 74) u118 118),Z247,Z247⟩,⟨Z1489,(R (R Z7529 u82 82) u98 98),Z1489,Z1489⟩,(R Z2862 u52 52),Z4138⟩,⟨⟨(R Z559 u67 67),(R (R (R Z7203 u74 74) u82 82) u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1734 u33 33),(R (R Z7625 u83 83) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z3211,Z4430⟩,⟨⟨Z900,(R Z7312 u82 82),Z900,Z900⟩,⟨Z2134,(R Z7741 u98 98),Z2134,Z2134⟩,Z3505,Z5733⟩,⟨⟨(R u96 Z1242 96),(R Z7433 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3821,(R Z6877 u118 118)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7088 u82 82),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1546 96),(R Z7548 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u50 Z2966 50),Z4210⟩,⟨⟨Z628,(R (R Z7224 u74 74) u83 83),Z628,Z628⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7650 u85 85) u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u48 (R u32 Z3283 32) 48),Z4492⟩,⟨⟨(R u116 Z1034 116),(R (R Z7338 u85 85) u118 118),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2207,(R Z7764 u98 98),Z2207,Z2207⟩,Z3560,(R (R Z6455 u85 85) u98 98)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z7454,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u113 Z2518 113),Z3866,(R Z6934 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6971 u85 85) u89 89),Z35,Z35⟩,⟨(R u32 Z1420 32),(R (R Z7498 u82 82) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2731 u85 85) u118 118),Z3990⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7127 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1600 96),(R (R (R Z7578 u83 83) u89 89) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3075,Z4318⟩,⟨⟨Z705,(R (R Z7253 u74 74) u98 98),Z705,Z705⟩,⟨Z1989,(R (R (R Z7692 u89 89) u98 98) u118 118),Z1989,Z1989⟩,Z3388,Z4628⟩,⟨⟨Z1148,(R Z7391 u118 118),Z1148,Z1148⟩,⟨Z2295,Z7817,Z2295,Z2295⟩,Z3652,(R Z6797 u82 82)⟩⟩,⟨⟨⟨Z157,(R Z6999 u98 98),Z157,Z157⟩,⟨Z1466,(R (R Z7515 u82 82) u89 89),Z1466,Z1466⟩,Z2816,Z4080⟩,⟨⟨Z512,(R Z7181 u74 74),Z512,Z512⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7605 u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3152,Z4378⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7284 u74 74) u118 118),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u48 Z2039 48),(R Z7717 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3446,Z4708⟩,⟨⟨(R u32 Z1209 32),(R (R Z7411 u83 83) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2339,Z3710,(R (R Z6824 u85 85) u118 118)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7058 u98 98),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7534 u82 82) u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u116 Z2873 116),Z4154⟩,⟨⟨Z565,(R (R Z7207 u74 74) u82 82),Z565,Z565⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7629 u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3235,Z4444⟩,⟨⟨(R Z904 u17 17),(R Z7317 u82 82),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z2145,(R Z7746 u98 98),Z2145,Z2145⟩,Z3519,Z6345⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7439 u89 89) u118 118),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2403 48),Z3827,(R Z6891 u98 98)⟩⟩,⟨⟨⟨Z346,(R Z7093 u82 82),Z346,Z346⟩,⟨(R u96 Z1556 96),(R (R Z7557 u82 82) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2994 u114 114),Z4234⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z7228 u74 74) u85 85) u98 98),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7657 u85 85),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3320,Z4522⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7348 u89 89) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2229,(R Z7768 u98 98),Z2229,Z2229⟩,Z3613,Z6724⟩,⟨⟨Z1373,(R Z7479 u118 118),Z1373,Z1373⟩,(R u50 (R u49 Z2528 49) 50),Z3871,Z6939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6981 u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1432 32),(R (R (R Z7502 u82 82) u85 85) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2749,Z4014⟩,⟨⟨(R u65 Z450 65),(R Z7133 u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1604 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 Z3087 116),Z4334⟩,⟨⟨Z724,(R Z7257 u74 74),Z724,Z724⟩,⟨Z2001,(R (R Z7696 u89 89) u98 98),Z2001,Z2001⟩,Z3412,Z4656⟩,⟨⟨Z1161,Z7397,Z1161,Z1161⟩,⟨Z2313,(R Z7826 u118 118),Z2313,Z2313⟩,Z3665,(R Z6803 u82 82)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z7020,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1477,(R (R Z7520 u82 82) u89 89),Z1477,Z1477⟩,Z2827,Z4102⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7188 u74 74) u82 82),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1723,(R Z7610 u83 83),Z1723,Z1723⟩,Z3158,Z4396⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7302 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2083,(R (R Z7726 u89 89) u118 118),Z2083,Z2083⟩,Z3455,Z4984⟩,⟨⟨(R u32 Z1218 32),(R (R Z7418 u83 83) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 (R u110 Z2375 110) 112),Z3741,(R Z6838 u89 89)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7078,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1520 32),(R Z7538 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2927 113),Z4174⟩,⟨⟨Z591,(R (R Z7212 u74 74) u82 82),Z591,Z591⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z7633 u85 85) u89 89) u98 98),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3252,Z4452⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7323 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z2162 u46 46),(R Z7751 u98 98),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3525,(R (R Z6361 u82 82) u98 98)⟩,⟨⟨Z1307,(R Z7445 u98 98),Z1307,Z1307⟩,(R u48 Z2407 48),Z3852,(R (R Z6903 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7102 u83 83) u118 118),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),(R Z7561 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z3018,Z4262⟩,⟨⟨Z660,(R (R Z7236 u74 74) u85 85),Z660,Z660⟩,⟨(R Z1919 u69 69),(R Z7665 u85 85),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3326,Z4534⟩,⟨⟨Z1098,(R (R Z7357 u98 98) u118 118),Z1098,Z1098⟩,⟨(R (R Z2236 u108 108) u111 111),Z7779,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3617,(R (R Z6754 u74 74) u98 98)⟩,⟨⟨Z1378,Z7484,Z1378,Z1378⟩,(R u50 (R u49 Z2532 49) 50),Z3875,(R (R Z6947 u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6987 u89 89) u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1446 96),(R (R (R Z7507 u82 82) u85 85) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u50 Z2753 50),Z4050⟩,⟨⟨Z473,(R Z7147 u118 118),Z473,Z473⟩,⟨(R u96 Z1608 96),(R (R Z7593 u83 83) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3109,Z4346⟩,⟨⟨Z749,(R Z7265 u74 74),Z749,Z749⟩,⟨Z2022,(R Z7705 u89 89),Z2022,Z2022⟩,Z3427,Z4674⟩,⟨⟨Z1173,(R (R Z7401 u82 82) u98 98),Z1173,Z1173⟩,⟨(R Z2318 u46 46),(R Z7844 u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3680,(R (R Z6808 u83 83) u98 98)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7039 u74 74) u82 82),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1483,(R (R Z7524 u82 82) u98 98),Z1483,Z1483⟩,(R Z2836 u115 115),Z4126⟩,⟨⟨Z545,(R Z7193 u74 74),Z545,Z545⟩,⟨(R u50 Z1728 50),(R Z7616 u83 83),(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R u110 Z3190 110),Z4414⟩,⟨⟨(R u50 Z896 50),(R (R Z7308 u82 82) u85 85),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7736 u98 98) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3495,Z5524⟩,⟨⟨(R u96 Z1235 96),(R (R Z7424 u85 85) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u110 Z2385 110) 112),Z3761,(R (R Z6843 u98 98) u118 118)⟩⟩,⟨⟨⟨Z300,(R (R Z7084 u82 82) u89 89),Z300,Z300⟩,⟨(R u32 Z1532 32),(R Z7543 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2946,Z4194⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z7217 u74 74) u83 83) u98 98),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1822,(R (R Z7645 u85 85) u98 98),Z1822,Z1822⟩,(R (R Z3261 u111 111) u128 128),Z4470⟩,⟨⟨Z992,(R Z7330 u83 83),Z992,Z992⟩,⟨Z2198,(R (R Z7760 u98 98) u118 118),Z2198,Z2198⟩,Z3543,(R Z6389 u82 82)⟩,⟨⟨Z1317,(R Z7450 u98 98),Z1317,Z1317⟩,(R u48 (R Z2471 u46 46) 48),Z3859,(R Z6916 u74 74)⟩⟩,⟨⟨⟨Z360,(R (R Z7108 u85 85) u98 98),Z360,Z360⟩,⟨(R u32 Z1575 32),(R Z7565 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3032,Z4288⟩,⟨⟨(R Z670 u69 69),(R (R Z7241 u74 74) u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1924,(R (R Z7679 u85 85) u118 118),Z1924,Z1924⟩,Z3335,Z4550⟩,⟨⟨Z1108,(R Z7361 u98 98),Z1108,Z1108⟩,⟨(R Z2241 u111 111),(R Z7790 u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3639,(R Z6769 u98 98)⟩,⟨⟨Z1405,(R (R (R Z7489 u82 82) u83 83) u85 85),Z1405,Z1405⟩,(R u116 Z2674 116),Z3879,(R Z6951 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z6958 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1413,(R (R Z7494 u82 82) u83 83),Z1413,Z1413⟩,(R u113 Z2718 113),Z3974⟩,⟨⟨Z380,(R Z7124 u89 89),Z380,Z380⟩,⟨(R u32 Z1581 32),(R (R Z7575 u83 83) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z3050 u115 115),Z4306⟩,⟨⟨(R Z694 u46 46),(R (R Z7249 u74 74) u98 98),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u110 Z1959 110),(R (R Z7688 u89 89) u98 98),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3375,Z4614⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7375,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2255 48),(R Z7811 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3647,(R (R Z6794 u82 82) u85 85)⟩⟩,⟨⟨⟨Z141,(R (R Z6996 u98 98) u118 118),Z141,Z141⟩,⟨(R u96 Z1457 96),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2810 u51 51) u53 53),Z4072⟩,⟨⟨Z479,(R (R Z7174 u74 74) u82 82),Z479,Z479⟩,⟨(R u96 Z1648 96),(R (R Z7600 u83 83) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z3131 u53 53) u57 57),Z4366⟩,⟨⟨(R Z771 u80 80),(R Z7275 u74 74),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z2029 u111 111),(R (R Z7713 u89 89) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3434,Z4700⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7407 u82 82),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u110 Z2330 110),Z3704,(R Z6816 u83 83)⟩⟩,⟨⟨⟨Z261,(R Z7050 u74 74),Z261,Z261⟩,⟨Z1502,(R (R Z7530 u82 82) u98 98),Z1502,Z1502⟩,Z2864,Z4142⟩,⟨⟨(R Z560 u67 67),(R (R (R Z7204 u74 74) u82 82) u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1765,(R (R Z7626 u83 83) u118 118),Z1765,Z1765⟩,Z3222,Z4434⟩,⟨⟨(R u50 Z901 50),(R Z7313 u82 82),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z2135,(R (R Z7743 u98 98) u118 118),Z2135,Z2135⟩,Z3506,Z5795⟩,⟨⟨(R u96 Z1245 96),(R (R Z7434 u89 89) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3823,(R Z6887 u82 82)⟩⟩,⟨⟨⟨Z334,(R (R Z7090 u82 82) u118 118),Z334,Z334⟩,⟨(R u96 Z1547 96),(R Z7549 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2985,Z4212⟩,⟨⟨Z634,(R (R Z7225 u74 74) u83 83),Z634,Z634⟩,⟨Z1871,(R (R Z7651 u85 85) u98 98),Z1871,Z1871⟩,(R u48 (R u32 Z3284 32) 48),Z4494⟩,⟨⟨(R u116 Z1035 116),(R Z7341 u85 85),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2209,(R Z7765 u98 98),Z2209,Z2209⟩,Z3561,(R (R Z6473 u85 85) u118 118)⟩,⟨⟨Z1360,Z7460,Z1360,Z1360⟩,(R u113 Z2519 113),Z3868,(R Z6935 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6972 u85 85) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1424 32),(R (R Z7499 u82 82) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u50 Z2746 50),Z3996⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7128 u98 98),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1601 96),(R (R Z7579 u83 83) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z3077 u52 52),Z4324⟩,⟨⟨(R u110 Z706 110),(R (R Z7254 u74 74) u98 98),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1990,(R (R Z7693 u89 89) u98 98),Z1990,Z1990⟩,Z3392,Z4632⟩,⟨⟨Z1149,Z7392,Z1149,Z1149⟩,⟨Z2306,(R Z7823 u118 118),Z2306,Z2306⟩,Z3654,(R Z6798 u82 82)⟩⟩,⟨⟨⟨Z158,(R Z7000 u98 98),Z158,Z158⟩,⟨Z1471,(R (R (R Z7517 u82 82) u89 89) u118 118),Z1471,Z1471⟩,Z2821,Z4086⟩,⟨⟨Z519,(R (R Z7183 u74 74) u118 118),Z519,Z519⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7607 u83 83) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3153,Z4382⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7286 u74 74) u118 118),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u48 Z2041 48),(R (R Z7723 u89 89) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3447,Z4714⟩,⟨⟨(R u32 Z1210 32),(R (R Z7413 u83 83) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2340,Z3716,(R Z6826 u85 85)⟩⟩,⟨⟨⟨Z284,(R Z7068 u82 82),Z284,Z284⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7535 u82 82),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4162⟩,⟨⟨Z567,(R (R Z7208 u74 74) u82 82),Z567,Z567⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7630 u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3236,Z4446⟩,⟨⟨Z941,(R Z7318 u82 82),Z941,Z941⟩,⟨Z2146,(R Z7747 u98 98),Z2146,Z2146⟩,Z3521,Z6347⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7441 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2404 48),Z3829,(R Z6896 u118 118)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7094 u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),(R (R Z7558 u82 82) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2996 u114 114),Z4236⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7231 u74 74) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7658 u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3321,Z4526⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7353 u98 98),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2230,Z7769,Z2230,Z2230⟩,Z3614,(R Z6738 u98 98)⟩,⟨⟨Z1374,(R Z7480 u118 118),Z1374,Z1374⟩,(R u50 (R u49 Z2529 49) 50),Z3872,(R Z6941 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6982 u89 89) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1440 96),(R (R Z7503 u82 82) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2750,Z4022⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z7134 u98 98),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1605 96),(R (R Z7589 u83 83) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z3101 u108 108) u128 128),Z4338⟩,⟨⟨Z735,(R Z7258 u74 74),Z735,Z735⟩,⟨Z2015,(R (R Z7700 u89 89) u118 118),Z2015,Z2015⟩,Z3417,Z4664⟩,⟨⟨Z1164,(R (R Z7398 u82 82) u83 83),Z1164,Z1164⟩,⟨Z2314,Z7827,Z2314,Z2314⟩,Z3666,(R Z6804 u82 82)⟩⟩,⟨⟨⟨Z178,(R Z7028 u118 118),Z178,Z178⟩,⟨Z1479,(R (R Z7521 u82 82) u89 89),Z1479,Z1479⟩,Z2833,Z4104⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7190 u74 74) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u50 Z1724 50),(R Z7611 u83 83),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R Z3181 u46 46),Z4400⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7303,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2084,(R Z7731 u89 89),Z2084,Z2084⟩,Z3456,Z5132⟩,⟨⟨(R u32 Z1221 32),(R Z7419 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2376 110) 112),Z3756,(R Z6839 u98 98)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7079,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1521 32),(R Z7539 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2930 113),Z4178⟩,⟨⟨Z599,(R (R Z7213 u74 74) u82 82),Z599,Z599⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z7638 u85 85) u89 89) u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3255,Z4454⟩,⟨⟨Z989,(R Z7324 u83 83),Z989,Z989⟩,⟨(R u110 Z2168 110),(R Z7752 u98 98),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3528,(R (R Z6363 u82 82) u98 98)⟩,⟨⟨Z1310,(R Z7446 u98 98),Z1310,Z1310⟩,(R u48 Z2408 48),Z3854,(R (R Z6907 u74 74) u98 98)⟩⟩,⟨⟨⟨Z353,(R Z7104 u83 83),Z353,Z353⟩,⟨Z1572,(R Z7562 u82 82),Z1572,Z1572⟩,(R (R Z3023 u51 51) u57 57),Z4268⟩,⟨⟨(R Z665 u69 69),(R (R Z7237 u74 74) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1920 u69 69),(R Z7666 u85 85),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3327,Z4536⟩,⟨⟨Z1101,(R Z7358 u98 98),Z1101,Z1101⟩,⟨(R (R Z2237 u108 108) u111 111),Z7781,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3618,(R Z6755 u74 74)⟩,⟨⟨Z1380,Z7486,Z1380,Z1380⟩,(R u116 Z2671 116),Z3876,(R (R Z6948 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6991 u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1450 96),(R (R Z7508 u82 82) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2754,Z4058⟩,⟨⟨Z474,Z7155,Z474,Z474⟩,⟨(R u32 Z1642 32),(R (R Z7594 u83 83) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3115,Z4350⟩,⟨⟨Z761,(R (R Z7267 u74 74) u118 118),Z761,Z761⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7707 u89 89) u118 118),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3428,Z4676⟩,⟨⟨Z1184,(R Z7402 u82 82),Z1184,Z1184⟩,⟨(R u110 Z2326 110),(R Z7847 u118 118),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3688,(R Z6810 u83 83)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7041 u74 74) u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1484,(R (R (R Z7526 u82 82) u98 98) u118 118),Z1484,Z1484⟩,(R Z2839 u115 115),Z4130⟩,⟨⟨Z550,(R (R Z7197 u74 74) u118 118),Z550,Z550⟩,⟨(R u50 Z1729 50),(R Z7617 u83 83),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u110 Z3194 110),Z4416⟩,⟨⟨Z897,(R (R Z7309 u82 82) u89 89),Z897,Z897⟩,⟨Z2130,(R Z7737 u98 98),Z2130,Z2130⟩,Z3500,Z5537⟩,⟨⟨(R u96 Z1236 96),(R Z7427 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u110 Z2386 110) 112),Z3763,(R Z6844 u98 98)⟩⟩,⟨⟨⟨Z309,(R (R Z7085 u82 82) u98 98),Z309,Z309⟩,⟨(R u32 Z1533 32),(R Z7544 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2959,Z4198⟩,⟨⟨Z618,(R (R Z7219 u74 74) u83 83),Z618,Z618⟩,⟨Z1840,(R (R (R Z7647 u85 85) u98 98) u118 118),Z1840,Z1840⟩,(R (R Z3262 u111 111) u128 128),Z4474⟩,⟨⟨Z995,(R Z7331 u83 83),Z995,Z995⟩,⟨Z2203,(R (R Z7761 u98 98) u118 118),Z2203,Z2203⟩,Z3555,(R Z6391 u82 82)⟩,⟨⟨Z1327,(R Z7451 u98 98),Z1327,Z1327⟩,(R u113 Z2515 113),Z3860,(R Z6922 u98 98)⟩⟩,⟨⟨⟨Z374,(R (R Z7113 u85 85) u118 118),Z374,Z374⟩,⟨(R u32 Z1576 32),(R Z7566 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3044,Z4292⟩,⟨⟨Z671,(R (R (R Z7243 u74 74) u89 89) u118 118),Z671,Z671⟩,⟨Z1930,(R (R Z7680 u85 85) u118 118),Z1930,Z1930⟩,Z3337,Z4594⟩,⟨⟨Z1114,Z7362,Z1114,Z1114⟩,⟨(R u48 Z2243 48),Z7793,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3641,(R Z6779 u82 82)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3880,(R Z6952 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22095 ok22095)
