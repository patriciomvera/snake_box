import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s41371 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3457325) (lf 882795697723179044) (lf 2113602)) (node (lf 22542605918217) (lf 6420151563962208682000) (lf 7231871364596804927524) (lf 22542605918217)) (node (lf 1468220762355195970) (lf 7822239228152575868956) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 9372080995515052818484) (lf 778329) (lf 778329))) (node (node (lf 95118293049483) (lf 3539287) (lf 115459526115398) (lf 95118293049483)) (node (lf 7583703057) (lf 8043591143241168617488) (lf 7583703057) (lf 7583703057)) (node (lf 6375989263) (lf 900815587817930782) (lf 6375989263) (lf 6375989263)) (node (lf 13577380161131920359472) (lf 9298239987019668127816) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 46732801187861) (lf 3539325) (lf 747672309632122888) (lf 46732801187861)) (node (lf 135801968320663) (lf 963853888912605208) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 7822203205952626606120) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204713140411) (lf 1044923633363648520) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 51129237069837) (lf 131948912074782) (lf 747680004065902612) (lf 51129237069837)) (node (lf 16980091037) (lf 8855401009271242670104) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 7379508373079091216430) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 141298250317844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1157532867514368038) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 6641530507245635469328) (lf 1125997771565350962) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 9298059818845317169180) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810593) (lf 8855392018564662329398) (lf 1810593) (lf 1810593))) (node (node (lf 7527046286980775231620) (lf 3260771) (lf 1157560357721391178) (lf 7527046286980775231620)) (node (lf 168229171806259) (lf 7896107262643771342864) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965261) (lf 900819985864507422) (lf 7583965261) (lf 7583965261)) (node (lf 138555110105300) (lf 9372081009808703979598) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118209782161559) (lf 900799095143686160) (lf 7453124193896525578252) (lf 118209782161559)) (node (lf 8120639513) (lf 6715398552731947221016) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 7379535391378320605224) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599029) (lf 747686058225090572) (lf 16980599029) (lf 16980599029))) (node (node (lf 34636696870927) (lf 837765192699297838) (lf 91264163037204) (lf 34636696870927)) (node (lf 17114325175) (lf 954848888546902044) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 9297996778346138517550) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211543) (lf 141303753916436) (lf 3211543) (lf 3211543)))) (node (node (node (lf 92918464454789) (lf 3375433) (lf 97867339972658) (lf 92918464454789)) (node (lf 11879686309) (lf 954842291477135376) (lf 1126015363751493702) (lf 11879686309)) (node (lf 113263389532298) (lf 8855401011470265925660) (lf 113263389532298) (lf 113263389532298)) (node (lf 66527500509225) (lf 7822338323837052616762) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 1157560360539963508) (lf 7600842263877932630150)) (node (lf 93091568025198314593222676) (lf 7896161305839299887120) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 1080973869248479262) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 9372063014101892137072) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107194376) (lf 918817891968114712) (lf 747675606019375118) (lf 84628054252200188107194376)) (node (lf 3959840795) (lf 6863008534118911098904) (lf 3959840795) (lf 3959840795)) (node (lf 1108007568621101206) (lf 9371873823335123632168) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153061708849987774) (lf 141296773791758) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1319065) (lf 1080962874132160564) (lf 1108000964973576212) (lf 1319065)) (node (lf 1548465) (lf 6420241642551826022428) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 8855392014166615818286) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1044923634303172630) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10403029131) (lf 3440975) (lf 107760797139012) (lf 10403029131)) (node (lf 105015105872015) (lf 8043555114444149587984) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432133) (lf 927833887449874462) (lf 14027432133) (lf 14027432133)) (node (lf 16980517037) (lf 9372026955618059157562) (lf 16980517037) (lf 16980517037))) (node (node (lf 79724190736521) (lf 3473785) (lf 945830694041583624) (lf 79724190736521)) (node (lf 30239992635415) (lf 6715317487938654404632) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369429) (lf 1144031961552699422) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554793) (lf 88519813005320) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102814874558603) (lf 918820090991370268) (lf 7453178238191565750286) (lf 102814874558603)) (node (lf 4094124061) (lf 7896107267041817853976) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 7822230229749414133804) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 1157536164438687758) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 1144026463994478659) (lf 9076680872263355498518) (lf 30239724216359)) (node (lf 1459208065542299714) (lf 7822203199355556839452) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6376087631) (lf 9371765743541136310324) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 141297579507738) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 1157536165915082788) (lf 1138823)) (node (lf 57727112241161) (lf 7379382255796850196496) (lf 909817289648947236) (lf 57727112241161)) (node (lf 48933166964805) (lf 9371765730346996776988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 7896107283534492270646) (lf 1056857) (lf 1056857))) (node (node (lf 95117487743109) (lf 3490139) (lf 134151224066118) (lf 95117487743109)) (node (lf 16174686383) (lf 9297978747454954586128) (lf 16174686383) (lf 16174686383)) (node (lf 122059751022794) (lf 981880382318559262) (lf 122059751022794) (lf 122059751022794)) (node (lf 2007157) (lf 9372081008709192351820) (lf 2007157) (lf 2007157))) (node (node (lf 1243039680132513813) (lf 3441023) (lf 8560172030501967134728) (lf 1243039680132513813)) (node (lf 9076626847213796245654) (lf 1143997876691779608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 9150368779262130241576) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139654890217658) (lf 1107974028146950152) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 85837127537679366701088780) (lf 900812289283219496) (lf 945838390622994452) (lf 85837127537679366701088780)) (node (lf 4228341791) (lf 9371927857734559154200) (lf 4228341791) (lf 4228341791)) (node (lf 104575551798932480008470554) (lf 7600878309163263246382) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3375377) (lf 107762944606228) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 1157536166049300518) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 7822122127965194256400) (lf 1098986069003124804) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 8043699236229295472668) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105553) (lf 8855401025763917086774) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3342697) (lf 1157552661676752978) (lf 43432789811215)) (node (lf 102816619585683) (lf 9298059812248247402512) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965201) (lf 981884780365135902) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 9371909876321398472788) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963870386017198226) (lf 963849490866397200) (lf 7231799293808627335180) (lf 963870386017198226)) (node (lf 16711622839) (lf 7895990173451506008088) (lf 16711622839) (lf 16711622839)) (node (lf 103366625961301253300994070) (lf 7527172394363048755240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 88520081850380) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 963865983540813870) (lf 882803388063301652) (lf 52228882882575)) (node (lf 499769) (lf 1144000075715035164) (lf 499769) (lf 499769)) (node (lf 138003407855771) (lf 8855337970971087274030) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408153) (lf 738678859641421846) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111941) (lf 3539273) (lf 945853789087875122) (lf 110512261111941)) (node (lf 12684992653) (lf 6346436645261274316816) (lf 9224480033421971603530) (lf 12684992653)) (node (lf 44535388921869) (lf 8855419025868775440412) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081641) (lf 9298086856935755857978) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187857) (lf 3342709) (lf 5534653800828964536328) (lf 1187857)) (node (lf 134702859460787) (lf 9371900831738748370960) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846519874) (lf 963883575726948382) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204310192311) (lf 88520216551438) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454280) (lf 981868287690825752) (lf 1044913185855012878) (lf 972878685320454280)) (node (lf 138001394393243) (lf 7896026202248525037592) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 8855401018067335692328) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 1157509776159227918) (lf 1056889) (lf 1056889))) (node (node (lf 160531650773029) (lf 1144014369366499382) (lf 8559982887014198624278) (lf 160531650773029)) (node (lf 1515681) (lf 7527046286976412385308) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 9150548926545760272430) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 1107974029086474262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624369291) (lf 3277139) (lf 1157540566109143108) (lf 13624369291)) (node (lf 104465417232526) (lf 7527055287578597376016) (lf 104465417232526) (lf 104465417232526)) (node (lf 121509793800333) (lf 1134999473395925022) (lf 121509793800333) (lf 121509793800333)) (node (lf 16913399980) (lf 7896134315027861192776) (lf 16913399980) (lf 16913399980))) (node (node (lf 7674638256168252850312) (lf 3195259) (lf 6124994647185017716744) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 7600761203478323494936) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1144034160575987742) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 725164211529007112) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073868939) (lf 981870486714081308) (lf 7231871352502177021966) (lf 120409073868939)) (node (lf 4094009373) (lf 9371846792941266337816) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 7527109346167288709164) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 1157552657113350158) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 1144027563506122819) (lf 8560235088593331830806) (lf 161631833538599)) (node (lf 112713432342661) (lf 9297942725255005323292) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 9371783757939645825076) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 1157540563290570778) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 9463472261) (lf 3391797) (lf 1157559255659610148) (lf 9463472261)) (node (lf 89464347826477860678582280) (lf 7895891089861657165840) (lf 882796791127900198) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 8043618171436002656284) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 9371846809433940754486) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 3408225) (lf 137449758998598) (lf 112711552868493)) (node (lf 11879653521) (lf 7822257235954015617040) (lf 11879653521) (lf 11879653521)) (node (lf 122059751022734) (lf 837768490630152222) (lf 122059751022734) (lf 122059751022734)) (node (lf 68727329169461) (lf 8855401038958056620110) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447000599) (lf 702640711203520528) (lf 9224281838754483224584) (lf 47832447000599)) (node (lf 3825655861) (lf 6862945483724127797272) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 7822230227550390878248) (lf 48934106587207) (lf 48934106587207)) (node (lf 139654822838458) (lf 88520081440780) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 121506572230797) (lf 1080956277062393896) (lf 801725399422943252) (lf 121506572230797)) (node (lf 4228243487) (lf 756690501989810204) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 9150404811357684154414) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490065) (lf 111061479538708) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 1157552658723962918) (lf 40133852274697)) (node (lf 19998818348) (lf 9150287701274697891856) (lf 8560235113882099269700) (lf 19998818348)) (node (lf 1486230763086635074) (lf 9298086840443081441308) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 2023657) (lf 9150666024534118629430) (lf 2023657) (lf 2023657))) (node (node (lf 1216014783430770703) (lf 3342703) (lf 1157560358258262098) (lf 1216014783430770703)) (node (lf 102266796662930) (lf 7896125277042280857616) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027448465) (lf 981886979388424222) (lf 14027448465) (lf 14027448465)) (node (lf 66528440148023) (lf 9150666042126304673878) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 702645109250031640) (lf 9076545758776975998988) (lf 1253401)) (node (lf 12416524441) (lf 6715425574329711493144) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 8043681228427855724584) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800671) (lf 1044923633632083980) (lf 8523800671) (lf 8523800671))) (node (node (lf 86441664369572614550798350) (lf 819754092724666420) (lf 107756837699604) (lf 86441664369572614550798350)) (node (lf 1056817) (lf 6715371533333206204444) (lf 1056817) (lf 1056817)) (node (lf 9224371956933029675162) (lf 7822347324439237607470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 1157522970835828758) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 1098976176418750514) (lf 110512261243017)) (node (lf 3288719399) (lf 7600815242275805528080) (lf 3288719399) (lf 3288719399)) (node (lf 100344237589254090412032012) (lf 9298239962830412316700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016041) (lf 9150548933142830039098) (lf 16712016041) (lf 16712016041))) (node (node (lf 26939175854089) (lf 3252619) (lf 6051171642093026263048) (lf 26939175854089)) (node (lf 1098981675520925874) (lf 9371927853336512643088) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 120410953375891) (lf 1144027563506122782) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 91270270689318) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738724379) (lf 1143997876692082712) (lf 6124994650483552600078) (lf 50031738724379)) (node (lf 855787295844221082) (lf 7379535382582227583000) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973385241) (lf 9150666016837537234984) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 1157516373229092878) (lf 2105593) (lf 2105593))) (node (node (lf 95119098552453) (lf 963872580610580538) (lf 7453232285785140805654) (lf 95119098552453)) (node (lf 2105505) (lf 8043555121041219354652) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 9298140893534214635566) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 738678859909857306) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143965709) (lf 3391829) (lf 1157559257807093828) (lf 42333143965709)) (node (lf 3288719405) (lf 8855220860888101011472) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 900814488306286622) (lf 1695823) (lf 1695823)) (node (lf 8523751503) (lf 9371873840927309676616) (lf 8523751503) (lf 8523751503))) (node (node (lf 14161207443) (lf 3309947) (lf 9076473698983914684424) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9297861658262689251352) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 1144052852273938462) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827377979483) (lf 882794046778015752) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983818403978) (lf 1144000075715338268) (lf 8560036925811680657422) (lf 981886983818403978)) (node (lf 12685107373) (lf 8855364980474223640600) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 8043681230626878980140) (lf 67626206978131) (lf 67626206978131)) (node (lf 3514795) (lf 1157560353694859278) (lf 3514795) (lf 3514795))) (node (node (lf 12282306727) (lf 1117012562409111619) (lf 7748434236359582302234) (lf 12282306727)) (node (lf 954875284611965060) (lf 7600869292068403839004) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523603999) (lf 7822347327737772490804) (lf 8523603999) (lf 8523603999)) (node (lf 3506473) (lf 1157559254988521498) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13221601413) (lf 3277119) (lf 1157562554194542628) (lf 13221601413)) (node (lf 128104447402149) (lf 702640708720492560) (lf 882803388197666866) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 7600959364060951412764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1826977) (lf 9150512902146787754038) (lf 1826977) (lf 1826977))) (node (node (lf 112711552966797) (lf 3514795) (lf 1157552661139882058) (lf 112711552966797)) (node (lf 32439284441139) (lf 9371783738148436525072) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 963869282075574302) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 9150666037728258162766) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047979033116695) (lf 783705504496336912) (lf 5534662810227242549260) (lf 1252047979033116695)) (node (lf 3825639449) (lf 9371702677753190219800) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 8855256902879259574312) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020102025499227619420) (lf 725164211797442572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 990895282853224588) (lf 810742495423397932) (lf 90164651393044) (lf 990895282853224588)) (node (lf 12819325111) (lf 837755296490438684) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139035) (lf 7896044228741662457902) (lf 138003542139035) (lf 138003542139035)) (node (lf 3277077) (lf 141302814277652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92918464454791) (lf 3227975) (lf 1157560355305472038) (lf 92918464454791)) (node (lf 3288702989) (lf 837748699420672016) (lf 1107996566926999622) (lf 3288702989)) (node (lf 113813212455051) (lf 9150539909450900865052) (lf 113813212455051) (lf 113813212455051)) (node (lf 1908841) (lf 9372080996614564446262) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3457393) (lf 1108013062487457896) (lf 113811198713999)) (node (lf 64324987412517) (lf 8043708236831480463376) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 927851479636181022) (lf 16174948553) (lf 16174948553)) (node (lf 17114800375) (lf 9372081014206750490710) (lf 17114800375) (lf 17114800375))) (node (node (lf 31337759285257) (lf 783709902542848024) (lf 945832893065248780) (lf 31337759285257)) (node (lf 4094124059) (lf 7822230218754297856024) (lf 4094124059) (lf 4094124059)) (node (lf 135804116164759) (lf 7896134297435675148328) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578693311) (lf 1107974028415385612) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270365) (lf 927840484519862324) (lf 134148203790356) (lf 270365)) (node (lf 1564849) (lf 7895963154052764991516) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 9150512897748741242926) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 909815645481811990) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793297612932) (lf 3440973) (lf 1125997774183022642) (lf 7379454317793297612932)) (node (lf 516143) (lf 7527046280379342618640) (lf 516143) (lf 516143)) (node (lf 13758980293) (lf 774711497837576222) (lf 13758980293) (lf 13758980293)) (node (lf 132506789159081) (lf 9298140900131284402234) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 675614712372822024) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 702645106767003672) (lf 1499191) (lf 1499191)) (node (lf 119860996235410) (lf 1144030862041055262) (lf 119860996235410) (lf 119860996235410)) (node (lf 113643749955258445950943288) (lf 725156514947497992) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1270064576834273307) (lf 783712101566103580) (lf 7453160223793056235534) (lf 1270064576834273307)) (node (lf 1126003273486450842) (lf 9371783742546483036184) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 103972048106303450790821912) (lf 9372080988917983051816) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195139) (lf 1157532865903755278) (lf 3195139) (lf 3195139))) (node (node (lf 94569275629700) (lf 1080973869248479299) (lf 9076599807470062682134) (lf 94569275629700)) (node (lf 614467) (lf 6862972507520915324956) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 9372026949020989390894) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 1157522971104264218) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1207006483456327693) (lf 3539285) (lf 111055641034785) (lf 1207006483456327693)) (node (lf 3288702993) (lf 7379508356586416799760) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 1135001672419213342) (lf 43435743043599) (lf 43435743043599)) (node (lf 201219084517422) (lf 8855401035659521736776) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 945853788618670227) (lf 3416479) (lf 7231862342004387381256) (lf 945853788618670227)) (node (lf 105015642841255) (lf 810731499300306968) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311307530437) (lf 6862972514117985091624) (lf 119311307530437) (lf 119311307530437)) (node (lf 1702429936701104218) (lf 909815644542287880) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 15944730714125) (lf 102259078152222) (lf 945833992576876558) (lf 15944730714125)) (node (lf 12685058205) (lf 9150539907251877609496) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195859) (lf 8043744281021662281772) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211529) (lf 141297310679060) (lf 3211529) (lf 3211529))) (node (node (lf 12282290311) (lf 1144052852273938499) (lf 945840589646643226) (lf 12282290311)) (node (lf 47834058006599) (lf 9371756723147742019612) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 9298113875234985246772) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 1157562553523453978) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 90170758578212) (lf 1106053)) (node (lf 57727112241189) (lf 6641512492847125954576) (lf 801730898323456036) (lf 57727112241189)) (node (lf 1468220762757849154) (lf 7896026204447548293148) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761945) (lf 8043618185729653817398) (lf 761945) (lf 761945))) (node (node (lf 112710479093899) (lf 3211609) (lf 141301337702470) (lf 112710479093899)) (node (lf 11879702701) (lf 7379517363785671557136) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 927837185984806942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145169) (lf 9372026963314640552008) (lf 16175145169) (lf 16175145169))) (node (node (lf 1243022086335823893) (lf 3359103) (lf 9076545756577952743432) (lf 1243022086335823893)) (node (lf 7010591510958326464662) (lf 981868287690522648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 7895990182247599030312) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067032763) (lf 1157552656710696968) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 33537050976269) (lf 136347495456798) (lf 882787994900283412) (lf 33537050976269)) (node (lf 1564735) (lf 9298122867041077215256) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 7600869301964008489006) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293453) (lf 91270269943828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 91270270205990) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 6862891436130552741904) (lf 909834881834991684) (lf 8560081976655523119240)) (node (lf 1044953874766045380) (lf 9371846795140289593372) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1777873) (lf 9298113876334496874550) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980976582788) (lf 3309923) (lf 1126010968322555978) (lf 7527046286980976582788)) (node (lf 102816619602099) (lf 8043681215233716191248) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448785) (lf 927841584031383582) (lf 5436448785) (lf 5436448785)) (node (lf 138555110105268) (lf 8855401042256591503444) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782145159) (lf 918813493921603600) (lf 8559928838321111941132) (lf 118209782145159)) (node (lf 12416639157) (lf 7379481339386699038744) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 7896044225443127574568) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980599005) (lf 801729253753634828) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882915343) (lf 900815587818102830) (lf 945847186716147732) (lf 52228882915343)) (node (lf 17114325167) (lf 963856087935860764) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 9371783754641110941742) (lf 138003676356763) (lf 138003676356763)) (node (lf 3277079) (lf 137449758998548) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499205) (lf 3424585) (lf 141299190120498) (lf 110510650499205)) (node (lf 11879686285) (lf 963849490866094096) (lf 9224317903835385970762) (lf 11879686285)) (node (lf 119860459298954) (lf 9150548916650155622428) (lf 119860459298954) (lf 119860459298954)) (node (lf 1621361844068098120) (lf 8043699252721969889338) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837190414786698) (lf 3195253) (lf 1157562559563251828) (lf 927837190414786698)) (node (lf 101716973740197) (lf 8043735258429244735504) (lf 101716973740197) (lf 101716973740197)) (node (lf 12470404365078758056002) (lf 927853678659469342) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905775308983) (lf 9372081028500401651824) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972865490711134344) (lf 927825091357073432) (lf 882783596853755918) (lf 972865490711134344)) (node (lf 8254873651) (lf 7379517368183718068248) (lf 8254873651) (lf 8254873651)) (node (lf 1777753) (lf 7896161319033439420456) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 725162012908371982) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 1116991671687995444) (lf 1108013059601661972) (lf 1319057)) (node (lf 1548449) (lf 6641602571436743295004) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 9298113871936450363438) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 1157552657650221078) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624254603) (lf 3162451) (lf 141300398080068) (lf 13624254603)) (node (lf 855780697969049742) (lf 9371720687753653223440) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 963862685005709342) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174915757) (lf 9372062984415078187066) (lf 16174915757) (lf 16174915757))) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 1044909887320129544) (lf 6493974569610265067656)) (node (lf 65424633258023) (lf 6862891440528599253016) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 1080983764853276702) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 141296371138568) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120407060603019) (lf 927827290380328988) (lf 8559982882616152113166) (lf 120407060603019)) (node (lf 8389107771) (lf 8043681219631762702360) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 9297978762848117375020) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 945844441963970574) (lf 3293443) (lf 3293443))) (node (node (lf 1324087980348211239) (lf 963883575726948419) (lf 909809593067552790) (lf 1324087980348211239)) (node (lf 1459212463588810818) (lf 7895990175650529263644) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8523604059) (lf 7822257255745224917044) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 909815645750247450) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 1044925284308811812) (lf 1204359)) (node (lf 26940786647049) (lf 7526956208386795044880) (lf 945846087204782116) (lf 26940786647049)) (node (lf 57729259987013) (lf 7527109337371195686940) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056849) (lf 8855337975369133785142) (lf 1056849) (lf 1056849))) (node (node (lf 112709673787525) (lf 3539291) (lf 141303619682374) (lf 112709673787525)) (node (lf 11879686313) (lf 9371765723749927010320) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 1135002771930857502) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867093) (lf 7896161339924160348238) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 3506559) (lf 909801896486158344) (lf 1237015)) (node (lf 9076653869361651826838) (lf 6420223625954293252120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716114) (lf 9297942731852075089960) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144052860663316666) (lf 1125988426656464904) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736280084) (lf 918826688061136936) (lf 1044917583901540372) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 9298239960631389061144) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357961242) (lf 7822239238048180518958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408145) (lf 141300398063636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 747680011046158471) (lf 3178821) (lf 945847192018108454) (lf 747680011046158471)) (node (lf 3959808045) (lf 7895909104260166680592) (lf 1107993268392083524) (lf 3959808045)) (node (lf 1663051) (lf 7822347314543632957468) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 9371909859828724056118) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3211631) (lf 1098993768604794962) (lf 43433863553039)) (node (lf 102266796671155) (lf 9371846788543219826704) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 1080963973643681822) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 9298239993616737894484) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 981863889644314640) (lf 8559964867118130970636) (lf 7896026202252887867526)) (node (lf 12416622761) (lf 8855220865286147522584) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 7600959370658021179432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523833463) (lf 909815644810723340) (lf 8523833463) (lf 8523833463))) (node (node (lf 86440483642843358226989070) (lf 981880382318731310) (lf 97861232902164) (lf 86440483642843358226989070)) (node (lf 499761) (lf 6346436651858344083484) (lf 499761) (lf 499761)) (node (lf 138003407790235) (lf 9150485876150976970798) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 747686058896179222) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3162443) (lf 1157540564901183538) (lf 92919001391241)) (node (lf 846773498580074636) (lf 6420223621556246741008) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 9150566931048665137180) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 9371873833230728282170) (lf 16175145161) (lf 16175145161))) (node (node (lf 9346855575561) (lf 3162487) (lf 639585915219591176) (lf 9346855575561)) (node (lf 134702322573477) (lf 8043744265628499492880) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 981897974504865822) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577650871) (lf 10805583892) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 1080947480969371672) (lf 1107963581577723918) (lf 1269787)) (node (lf 138001528610995) (lf 8855256894083166552088) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401625) (lf 9150548923247225389096) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 738678859104550926) (lf 1056881) (lf 1056881))) (node (node (lf 160532187643941) (lf 900822184887869498) (lf 9076491721079005593622) (lf 160532187643941)) (node (lf 2105529) (lf 7600833263271384809500) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 9298122879135705120814) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 1157560354231730198) (lf 3408159) (lf 3408159)))) (node (node (node (lf 909811796654784651) (lf 3293523) (lf 1044942876494856260) (lf 909811796654784651)) (node (lf 855780697969049742) (lf 7600842263873569800208) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13758931085) (lf 1144006672784883742) (lf 13758931085) (lf 13758931085)) (node (lf 16107798700) (lf 8855365006862502707272) (lf 16107798700) (lf 16107798700))) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7231799291609604079624) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 7822122132363240767512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 1135039055815114782) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302006923448) (lf 738678858701897736) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 837755303000948874) (lf 1080949679992627228) (lf 747675608167006222) (lf 837755303000948874)) (node (lf 8389107757) (lf 7822338305145354944536) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 8043618180232095678508) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 1098966829294845966) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 963886874261880899) (lf 9076843001849941131286) (lf 100617059377319)) (node (lf 117111478853765) (lf 9371729701549977747484) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054815) (lf 7822320306140008218676) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 1044923634571608090) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074084997) (lf 3359031) (lf 1107975679092113444) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 8043465042451602014224) (lf 909818389160575014) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877828) (lf 9297996768450533867548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827033) (lf 7822347328837284118582) (lf 1827033) (lf 1827033))) (node (node (lf 95118293049477) (lf 3440993) (lf 141304022384710) (lf 95118293049477)) (node (lf 16174686377) (lf 7896044212248988041232) (lf 16174686377) (lf 16174686377)) (node (lf 122059683872910) (lf 900818886352863262) (lf 122059683872910) (lf 122059683872910)) (node (lf 1675407239156768820) (lf 9150548944137946316878) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447049751) (lf 79169333739536) (lf 8560235080896750436360) (lf 47832447049751)) (node (lf 3825655849) (lf 7379454317788934766616) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587159) (lf 7379517376979811090472) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 141296639574028) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 1116985074618228776) (lf 882790193923571732) (lf 990879889489084556)) (node (lf 8523341871) (lf 774704900767727644) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 9371765740242601426990) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522833) (lf 115459526115348) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3342661) (lf 1098969579348983846) (lf 40134926016521)) (node (lf 19998916652) (lf 9371648630159615164432) (lf 945866977925742662) (lf 19998916652)) (node (lf 1486237360156401730) (lf 7896161312436369653788) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1908903) (lf 9298239977124063477814) (lf 1908903) (lf 1908903))) (node (node (lf 96216999387275) (lf 3375473) (lf 1157562557281550418) (lf 96216999387275)) (node (lf 1482805) (lf 9371864802941729341456) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1080966172666970142) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 9298239994716249522262) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13745439023113) (lf 83567380250648) (lf 7748434228663000907788) (lf 13745439023113)) (node (lf 16711622825) (lf 6862999526919656341528) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 8855337967672552390696) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186634616894) (lf 1157552656979132428) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 837768491234181172) (lf 1107993268392067092) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 7379454319987958022172) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029609626) (lf 7896134300734210031662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 882794047717539862) (lf 3162395) (lf 3162395)))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 1157559256599134258) (lf 6198790635083801870468)) (node (lf 3154436111) (lf 7895963147455695224848) (lf 3154436111) (lf 3154436111)) (node (lf 12249052440094493458444) (lf 9372026939125384740892) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638012073) (lf 9371909862027747311674) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361898505) (lf 3277175) (lf 6124958618387998687240) (lf 44531361898505)) (node (lf 1098979476296319140) (lf 9298239956233342550032) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119861130461395) (lf 963886874261880862) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440393817) (lf 107762945105988) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50031738740763) (lf 85766403506204) (lf 6567716508253387145230) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 8043618169236979400728) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901705) (lf 9298239969427482083368) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 801729253887852558) (lf 2105585) (lf 2105585))) (node (node (lf 99517145063557) (lf 981886979388497978) (lf 7748380190965030502422) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 9150359765465805717532) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 9371927869829187059758) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 747686059164614682) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217707533) (lf 3424597) (lf 1107993271278157892) (lf 42334217707533)) (node (lf 3288719401) (lf 9297942718657935556624) (lf 3288719401) (lf 3288719401)) (node (lf 44535523106831) (lf 918828887084204062) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751471) (lf 7896161336625625464904) (lf 8523751471) (lf 8523751471))) (node (node (lf 12013756563) (lf 3342715) (lf 7231817306008113594376) (lf 12013756563)) (node (lf 101717107957927) (lf 9371648634557661675544) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 7527046293573482151976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979451) (lf 1157532865501102088) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618171440365453450) (lf 95662008287262) (lf 8560090969007209201678) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9371873814539030609944) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978123) (lf 7600977387255553949740) (lf 67626206978123) (lf 67626206978123)) (node (lf 3547567) (lf 1125988427059118094) (lf 3547567) (lf 3547567))) (node (node (lf 11342766215) (lf 1144034160575987779) (lf 882790194058133530) (lf 11342766215)) (node (lf 112163609419908) (lf 7822230220953321111580) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967070935) (lf 7896161325630509187124) (lf 14967070935) (lf 14967070935)) (node (lf 3522857) (lf 1107974029354909722) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221798021) (lf 3350935) (lf 801732003941990438) (lf 13221798021)) (node (lf 128104447402121) (lf 6198808649475800924176) (lf 9224254840246463135794) (lf 128104447402121)) (node (lf 128107132035269) (lf 7822320292945868685340) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 9298086854736732602422) (lf 1810649) (lf 1810649))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 1098989370558283850) (lf 6346382602072256233604)) (node (lf 1378133375436881971) (lf 7527172381168909221904) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 981883680853491742) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 9298239990318203011150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615582834835) (lf 810727102260609040) (lf 6051171644292049518604) (lf 100615582834835)) (node (lf 8120639541) (lf 6641602569237720039448) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 9150404808059149271080) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 1157509776025010188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 17044242358287) (lf 837764093187670060) (lf 945846087204503572) (lf 17044242358287)) (node (lf 12819325103) (lf 900805692213149724) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 8043618181331607306286) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 134151224066068) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499207) (lf 3260743) (lf 1125991177113255974) (lf 110510650499207)) (node (lf 3020201997) (lf 900799095143383056) (lf 1126010965704917062) (lf 3020201997)) (node (lf 120410282221707) (lf 9298113862040845713436) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 8043681238323460374586) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697611) (lf 3482023) (lf 1157560359734657128) (lf 113811198697611)) (node (lf 64324987412501) (lf 9150512881256066826256) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 954873077803057182) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 9372026973210245202010) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 48929945329673) (lf 810731500307120152) (lf 1107962482066505740) (lf 48929945329673)) (node (lf 8254890043) (lf 7896017195049270280216) (lf 8254890043) (lf 8254890043)) (node (lf 1108007568621101266) (lf 8855364989270316662824) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153061709118619870) (lf 1125988426924900364) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 270361) (lf 954862082686738484) (lf 945866977925742612) (lf 270361)) (node (lf 1564833) (lf 8043537106642709839900) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 9298086850338686091310) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 1157536164975558678) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793767399558) (lf 3457357) (lf 1157562555134066738) (lf 7379454317793767399558)) (node (lf 385039) (lf 7600833256674315042832) (lf 385039) (lf 385039)) (node (lf 112713566560397) (lf 783718697226534942) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 9371927876426256826426) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 738665108095533064) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 6198808653873847435288) (lf 31339772796967) (lf 31339772796967)) (node (lf 119861130453138) (lf 981902372551442462) (lf 119861130453138) (lf 119861130453138)) (node (lf 113643749955258445950812216) (lf 1157502079175065608) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270064576834289691) (lf 810733699330375708) (lf 7748308128972945932302) (lf 1270064576834289691)) (node (lf 1126004372998078618) (lf 7527172385566955733016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564384981) (lf 6862972516317008347180) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 88520216068110) (lf 3219847) (lf 3219847))) (node (node (lf 98967322140804) (lf 1117002666804314179) (lf 882787995034877974) (lf 98967322140804)) (node (lf 680003) (lf 7379481341585722294300) (lf 680003) (lf 680003)) (node (lf 16980353181) (lf 9372062977818008420398) (lf 16980353181) (lf 16980353181)) (node (lf 3260709) (lf 882794047985975322) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1207006484530069517) (lf 3359063) (lf 111061479538758) (lf 1207006484530069517)) (node (lf 7583703085) (lf 7600869285471334072336) (lf 7583703085) (lf 7583703085)) (node (lf 5302214671) (lf 1144008871808172062) (lf 5302214671) (lf 5302214671)) (node (lf 201218144714798) (lf 9150548940839411433544) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 29139004497941) (lf 3441021) (lf 738665110377365512) (lf 29139004497941)) (node (lf 100617327796375) (lf 900803493189894168) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 7379481348182792060968) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702428837122097210) (lf 1157536164036034568) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 33537051025429) (lf 113254932701214) (lf 1107963581578133518) (lf 33537051025429)) (node (lf 16980091061) (lf 9298113859841822457880) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 9298122878036193493036) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 88521021014036) (lf 3293449) (lf 3293449))) (node (node (lf 819750800968704134) (lf 5756068777307456864272) (lf 1044919782925189146) (lf 819750800968704134)) (node (lf 12027664488512367419458) (lf 6863008536317934354460) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587351) (lf 9371900851529957670964) (lf 17114587351) (lf 17114587351)) (node (lf 3260715) (lf 747687708901818404) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1138821) (lf 3162419) (lf 141298250596388) (lf 1138821)) (node (lf 26940786663433) (lf 6715299469142098378768) (lf 882795691616272420) (lf 26940786663433)) (node (lf 1646665) (lf 8855256896282189807644) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 8855274924974350483510) (lf 761937) (lf 761937))) (node (node (lf 112711552835723) (lf 3359067) (lf 127554154201158) (lf 112711552835723)) (node (lf 11879702697) (lf 7600878292670588829712) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 954858784151683102) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145137) (lf 9372062992111659581512) (lf 16175145137) (lf 16175145137))) (node (node (lf 1243039678521868309) (lf 3383707) (lf 882780298453483528) (lf 1243039678521868309)) (node (lf 9076653869361651925158) (lf 1080947480969068568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 8043564134837543878696) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204578660539) (lf 1098966828892192776) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51129237020685) (lf 139646432993310) (lf 82468069883924) (lf 51129237020685)) (node (lf 4228341815) (lf 9371909843336049639448) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 6863008546213539004462) (lf 67626072629275) (lf 67626072629275)) (node (lf 3244303) (lf 141298384551956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 141298384814118) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 7379400270195359711248) (lf 945863679390826564) (lf 8560118005452542083208)) (node (lf 972891882211803272) (lf 7600977378459460927516) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105561) (lf 9371900852629469298742) (lf 2105561) (lf 2105561))) (node (node (lf 1171471) (lf 3342691) (lf 1157562556744679498) (lf 1171471)) (node (lf 100617462112403) (lf 8855337954478412857360) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583965257) (lf 954863182198259742) (lf 7583965257) (lf 7583965257)) (node (lf 136355885252788) (lf 9150548947436481200212) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 819738705199775878) (lf 927820693310562320) (lf 9076437672385918910476) (lf 819738705199775878)) (node (lf 12416639145) (lf 7600842268271616311320) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 8043618178033072422952) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549853) (lf 882794047046451212) (lf 16980549853) (lf 16980549853))) (node (node (lf 52231030431771) (lf 918829986596020270) (lf 1044926379994693652) (lf 52231030431771)) (node (lf 516153) (lf 1080949679992324124) (lf 516153) (lf 516153)) (node (lf 138003407855819) (lf 7600959373956556062766) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326231) (lf 725164212468531222) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001325701) (lf 3457353) (lf 909824992068845618) (lf 92919001325701)) (node (lf 12684992677) (lf 981863889644011536) (lf 9224416983027188301898) (lf 12684992677)) (node (lf 119860593516682) (lf 9298122869240100470812) (lf 119860593516682) (lf 119860593516682)) (node (lf 1621361844068098088) (lf 8043708259921224646714) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 927837190414786694) (lf 3277173) (lf 1126035157578367094) (lf 927837190414786694)) (node (lf 134702591025331) (lf 8855391997673941401616) (lf 134702591025331) (lf 134702591025331)) (node (lf 1522263958689046594) (lf 981896874993221662) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 17114783959) (lf 9372081032898448162936) (lf 17114783959) (lf 17114783959))) (node (node (lf 972878685320454294) (lf 954846689523949592) (lf 78070023356430) (lf 972878685320454294)) (node (lf 67623924949019) (lf 7600878297068635340824) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 8855392010868080934952) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 1157507577135939598) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 7231817313704694988822) (lf 1351717)) (node (lf 2105533) (lf 6862963500321660567580) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 9371900848231422787630) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 1098966829831716886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10403045515) (lf 3195219) (lf 909834887673495620) (lf 10403045515)) (node (lf 104465417232550) (lf 6715398548333900709904) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432077) (lf 981877083783626782) (lf 14027432077) (lf 14027432077)) (node (lf 16980222125) (lf 9372080998813587701818) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 1107960283042840584) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 7379400274593406222360) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995624981) (lf 1117012562409111582) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641238745) (lf 725162012505718792) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073885339) (lf 954848888547205148) (lf 9076491716680959082510) (lf 120409073885339)) (node (lf 4094074909) (lf 8855337958876459368472) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 9371765739143089799212) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 1157540562485264398) (lf 3318163) (lf 3318163))) (node (node (lf 161631296618535) (lf 1080977167783411779) (lf 1044917583901933590) (lf 161631296618535)) (node (lf 1459212463857246274) (lf 8043564128240474112028) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6376087583) (lf 7896044232040197341236) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 1157536165243994138) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 1157552658589745188) (lf 1204363)) (node (lf 57727112224777) (lf 7600743184681767469072) (lf 1044925280483328036) (lf 57727112224777)) (node (lf 40136939708425) (lf 7822257242551085383708) (lf 40136939708425) (lf 40136939708425)) (node (lf 663585) (lf 9150485880549023481910) (lf 663585) (lf 663585))) (node (node (lf 95118293082253) (lf 3318163) (lf 135250735710278) (lf 95118293082253)) (node (lf 11879686289) (lf 7379535378184181071888) (lf 11879686289) (lf 11879686289)) (node (lf 114363102478478) (lf 1144009971319816222) (lf 114363102478478) (lf 114363102478478)) (node (lf 68727597867061) (lf 8855392031758801862734) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 3539327) (lf 945830694041993224) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 6641584554839210524696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854716100) (lf 9371729708147047514152) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144052860663316666) (lf 725157614727577612) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736280076) (lf 927833887450095656) (lf 1107967979624251412) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 9372026936926361485336) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608357357895706) (lf 7896026214343152943150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440913) (lf 10805100564) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1157540564095877158) (lf 1122313)) (node (lf 163831125229612) (lf 8043483056850111528976) (lf 1126007667170000964) (lf 163831125229612)) (node (lf 50033081294923) (lf 7896134290838605381660) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 9298140897932261146678) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3244399) (lf 1157559258746617938) (lf 43433863667727)) (node (lf 100067639189650) (lf 7600977371862391160848) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027448521) (lf 1135007169977434142) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511255) (lf 9372026969911710318676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386017198214) (lf 1080943082922860560) (lf 693631313126834188) (lf 963870386017198214)) (node (lf 12416622745) (lf 9297942723055982067736) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 7822320299542938452008) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523833439) (lf 945844441829752844) (lf 8523833439) (lf 8523833439))) (node (node (lf 86441664234464075638292494) (lf 1080959575597277230) (lf 945853783786012692) (lf 86441664234464075638292494)) (node (lf 466993) (lf 6420223628153316507676) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 9298059828740921819182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473689) (lf 1157516373765963798) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3195211) (lf 1044932980890206258) (lf 110511187435657)) (node (lf 1433647) (lf 6862945479326081286160) (lf 1433647) (lf 1433647)) (node (lf 51132458688525) (lf 9298140883638609985564) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145129) (lf 8043735281518988918842) (lf 16175145129) (lf 16175145129))) (node (node (lf 26939175854093) (lf 3211639) (lf 5534662808028219293704) (lf 26939175854093)) (node (lf 846777897163571364) (lf 9298122862643030704144) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211795902611) (lf 1080977167783411742) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371592886) (lf 88520753422358) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673631771) (lf 1116976278525206552) (lf 5682272792713718054926) (lf 32437673631771)) (node (lf 138001528610971) (lf 9297978751853001097240) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385289) (lf 9298122875837170237480) (lf 5973385289) (lf 5973385289)) (node (lf 2105599) (lf 1157515273717448718) (lf 2105599) (lf 2105599))) (node (node (lf 160532187676709) (lf 918836583665786938) (lf 9076536757075279380502) (lf 160532187676709)) (node (lf 1450145) (lf 7822194192156302082076) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 9371909855430677545006) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 1125988427595989014) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1155085) (lf 3342675) (lf 1157552660737228868) (lf 1155085)) (node (lf 104465350049934) (lf 7822203192758487072784) (lf 104465350049934) (lf 104465350049934)) (node (lf 14832738445) (lf 783720896249823262) (lf 14832738445) (lf 14832738445)) (node (lf 16913105068) (lf 9150512912042392404040) (lf 16913105068) (lf 16913105068))) (node (node (lf 10403111059) (lf 3244411) (lf 7748308125674411048968) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 7895909108658213191704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 1144046255204073502) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854496202495295672) (lf 747686057956655112) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981870491076804746) (lf 1116978477548462108) (lf 7453232281387094294542) (lf 981870491076804746)) (node (lf 8389107741) (lf 7822347312344609701912) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 9371783753541599313964) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 1157559254183215118) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 1144030862041055299) (lf 7231925402294775332890) (lf 96218610196615)) (node (lf 117111747289221) (lf 6862999529118679597084) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604047) (lf 9371846808334429126708) (lf 8523604047) (lf 8523604047)) (node (lf 3424553) (lf 1157552657918656538) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221568645) (lf 3424567) (lf 1157560355171254308) (lf 13221568645)) (node (lf 101716168335525) (lf 8855121781696298680336) (lf 945847186716409894) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 9371783744745506291740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827025) (lf 7896134305132256542774) (lf 1827025) (lf 1827025))) (node (node (lf 112710479093893) (lf 3473761) (lf 945866983227408458) (lf 112710479093893)) (node (lf 16174686353) (lf 8043618164838932889616) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 927840484519739422) (lf 1712209) (lf 1712209)) (node (lf 1675405039931916340) (lf 9298122896727891165262) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047977422454807) (lf 756683906732064784) (lf 9076842994153359736840) (lf 1252047977422454807)) (node (lf 3825655833) (lf 7895963151853741735960) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470535) (lf 7822239234749645635624) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727732084829) (lf 725162012774154252) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990895282853224602) (lf 1144006672785104936) (lf 84667093172244) (lf 990895282853224602)) (node (lf 8523341855) (lf 783712100156686364) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 7379535394676855488558) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178773) (lf 141301337702420) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 1157559255793827878) (lf 40134926082057)) (node (lf 19998916654) (lf 756683904920043536) (lf 1044946171204288582) (lf 19998916654)) (node (lf 1486237360290619458) (lf 8043735265026314502172) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 2023591) (lf 9372026953419035902006) (lf 2023591) (lf 2023591))) (node (node (lf 96216999387271) (lf 3408241) (lf 1099005863232700520) (lf 96216999387271)) (node (lf 64325524299827) (lf 7822347307946563190800) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 1135009369000722462) (lf 16174948557) (lf 16174948557)) (node (lf 1684412239320891446) (lf 9372026971011221946454) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759301653) (lf 756688304778575896) (lf 882782497476739084) (lf 31337759301653)) (node (lf 16711622809) (lf 7379508360984463310872) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 9371846801737359360040) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578889951) (lf 1098966829160628236) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1318945) (lf 900818886352986164) (lf 111055641034772) (lf 1318945)) (node (lf 1564861) (lf 7600815248872875294748) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 8043708253324154880046) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 88520752939030) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379382255801213173892) (lf 3375437) (lf 1107983375673507890) (lf 7379382255801213173892)) (node (lf 385063) (lf 6420241635954756255760) (lf 385063) (lf 385063)) (node (lf 12249052440094493409292) (lf 9298275991627431346204) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 8855419042361449857082) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361882121) (lf 3309943) (lf 6567680476157833232392) (lf 44531361882121)) (node (lf 1098981675319574692) (lf 9372026932528314974224) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 981902380739747986) (lf 981901273039798302) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528306077785) (lf 10805583942) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1270046982769180699) (lf 756690503801831452) (lf 7231799294908138962958) (lf 1270046982769180699)) (node (lf 9224227824150620029082) (lf 8855274908481676066840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 9372026945722454507560) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 1157522970298957838) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 1144016568389754938) (lf 9076545764274534137878) (lf 99517413499013)) (node (lf 565315) (lf 9371720694350722990108) (lf 565315) (lf 565315)) (node (lf 14832803997) (lf 9150666020136072118318) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 1157516374034399258) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217805837) (lf 3473749) (lf 1126007669787672644) (lf 42334217805837)) (node (lf 3288719377) (lf 9371729694952907980816) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 927836086473162782) (lf 52232104534087) (lf 52232104534087)) (node (lf 7583948847) (lf 8855392028460266979400) (lf 7583948847) (lf 7583948847))) (node (node (lf 14161240211) (lf 3375485) (lf 693629114103578632) (lf 14161240211)) (node (lf 101717107957911) (lf 756688302966554648) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 8043555127638289121320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727731871803) (lf 88519813414920) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983751221386) (lf 98960543219742) (lf 882783596988366862) (lf 981886983751221386)) (node (lf 16980091067) (lf 7896161310237346398232) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 7822338316140471222316) (lf 67626206978075) (lf 67626206978075)) (node (lf 3383707) (lf 1157562552718147598) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 1117024657037197379) (lf 9224254827052323602458) (lf 100617059360903)) (node (lf 116561655931012) (lf 9150395794262824747036) (lf 116561655931012) (lf 116561655931012)) (node (lf 14967070927) (lf 8855392017465150701620) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 1157560354500165658) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 882795696314450053) (lf 3375425) (lf 1157522971909570598) (lf 882795696314450053)) (node (lf 128104447385737) (lf 6346382602065745772560) (lf 909824986230341682) (lf 128104447385737)) (node (lf 114912455598217) (lf 7896107269240841109532) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810641) (lf 9371873831031705026614) (lf 1810641) (lf 1810641))) (node (node (lf 7526974222789667537028) (lf 3195235) (lf 1157559258209747018) (lf 7526974222789667537028)) (node (lf 168228903354419) (lf 7600959357463881646096) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465169) (lf 1144013269854748702) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 9372026966613175435342) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118207768879251) (lf 819734301515366416) (lf 6567680478356856487948) (lf 118207768879251)) (node (lf 3825541145) (lf 7527046284777389129752) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 9297978760649094119464) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227422780) (lf 738678858970333196) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696870935) (lf 918828887084392492) (lf 1044925280483049492) (lf 34636696870935)) (node (lf 17114325179) (lf 918820090991067164) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 8855274920576303972398) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326229) (lf 141303619682324) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111943) (lf 3293511) (lf 1157562554328760358) (lf 110512261111943)) (node (lf 4094009357) (lf 918813493921300496) (lf 1044950569250865222) (lf 4094009357)) (node (lf 120410416439435) (lf 9371900838335818137628) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642281) (lf 8855337977568157040698) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783705509597364358) (lf 3506545) (lf 1157562558757945448) (lf 783705509597364358)) (node (lf 64324987297813) (lf 9298086833846011674640) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 963880277192015902) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 9372063002007264231514) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210772) (lf 837753098071392280) (lf 675618010907705358) (lf 84628054252200188107210772)) (node (lf 4228341787) (lf 9150395792063801491480) (lf 4228341787) (lf 4228341787)) (node (lf 999917878962176150) (lf 9150512894450206359592) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445881521099733975230) (lf 1157562552583929868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270353) (lf 963869282075697204) (lf 1126010965704917012) (lf 270353)) (node (lf 2105535) (lf 9297915703657241051164) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 9371873826633658515502) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 945844442500841494) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399556) (lf 3490125) (lf 107756837699617) (lf 7379454317793767399556)) (node (lf 4228243495) (lf 7822194185559232315408) (lf 4228243495) (lf 4228243495)) (node (lf 14832738507) (lf 819747494782369822) (lf 14832738507) (lf 14832738507)) (node (lf 1117024664621220008) (lf 9150666026733141884986) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 747672307484491784) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 6346382606463792283672) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1080981565829988382) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 725157614459142152) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558611) (lf 837755297094647836) (lf 8559964868217642598414) (lf 102814874558611)) (node (lf 1548349) (lf 7600959361861928157208) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 7527055302971760164908) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 141296774201358) (lf 3227907) (lf 3227907))) (node (node (lf 98967590576260) (lf 1144024264971190339) (lf 7748515298953851863062) (lf 98967590576260)) (node (lf 1613893) (lf 7527055294175667142684) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 9372080992216517935150) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1157532866709061658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95117487743115) (lf 3424599) (lf 111059332055110) (lf 95117487743115)) (node (lf 3288670225) (lf 7822230214356251344912) (lf 3288670225) (lf 3288670225)) (node (lf 52232104501263) (lf 819750793317302302) (lf 52232104501263) (lf 52232104501263)) (node (lf 201219084238894) (lf 9298122893429356281928) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 46731190542357) (lf 3473789) (lf 8560027915313891016712) (lf 46731190542357)) (node (lf 135801968418983) (lf 927825091356770328) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785989) (lf 7527055300772736909352) (lf 121510330785989) (lf 121510330785989)) (node (lf 1702429936633724986) (lf 945844441561317384) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51129237069845) (lf 117653516083230) (lf 9076707889463073259534) (lf 51129237069845)) (node (lf 12684992669) (lf 9371900836136794882072) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 9372026947921477763116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 141297579147284) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 684626310210977808) (lf 1107970178647900186) (lf 1384489)) (node (lf 12027664488512367419458) (lf 7379517370382741323804) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587343) (lf 8043744285419708792884) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 1157516374705487908) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1204357) (lf 3195187) (lf 909817295487451172) (lf 1204357)) (node (lf 31338833174537) (lf 6862873421732043227152) (lf 8560172045895129923620) (lf 31338833174537)) (node (lf 44535120453701) (lf 9297978754052024352796) (lf 44535120453701) (lf 44535120453701)) (node (lf 729169) (lf 9371783759039157452854) (lf 729169) (lf 729169))) (node (node (lf 86321394720901) (lf 3473755) (lf 141302814277702) (lf 86321394720901)) (node (lf 11879702673) (lf 7896026197850478526480) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 963865983540641822) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011328954544) (lf 9372081006510169096264) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1243039680132481045) (lf 3408255) (lf 7748515291257270468616) (lf 1243039680132481045)) (node (lf 9076653869361651925142) (lf 1134990677302820888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 8855220874082240544808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654890217690) (lf 1157559253780561928) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 51131384569877) (lf 810740296400142376) (lf 909809593067159572) (lf 51131384569877)) (node (lf 4228341807) (lf 9298140881439586730008) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 7379517380278345973806) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 97867339808788) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 909818394999078950) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 7600761199080276983824) (lf 1044942872669372484) (lf 8560118009301034123400)) (node (lf 1044953874766045320) (lf 7822338307344378200092) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1777825) (lf 8043744286519220420662) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3211625) (lf 1044950573076250706) (lf 25840603766799)) (node (lf 102816485367955) (lf 9150485859658302554128) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436416017) (lf 963870381587218462) (lf 5436416017) (lf 5436416017)) (node (lf 138554908508340) (lf 9298122900026426048596) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 963853893275631750) (lf 954842291477438480) (lf 6124994649384040972300) (lf 963853893275631750)) (node (lf 12416639129) (lf 7822203197156533583896) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151174) (lf 9371783751342576058408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345000124) (lf 1157532865769537548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696838159) (lf 927837185984978990) (lf 1107976775717404692) (lf 34636696838159)) (node (lf 516145) (lf 1134992876326076444) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 7822320302841473335342) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375385) (lf 1157509776696098838) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370117) (lf 3490121) (lf 1157536166854606898) (lf 110511187370117)) (node (lf 11611185293) (lf 1143993478645268496) (lf 9224471026222716846154) (lf 11611185293)) (node (lf 1679437) (lf 9371909845535072895004) (lf 1679437) (lf 1679437)) (node (lf 1621361843598065704) (lf 8855364999165921312826) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 927837190347636870) (lf 3309941) (lf 1157562559697469558) (lf 927837190347636870)) (node (lf 103915996995749) (lf 9298113855443775946768) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157712302146) (lf 954876376337989662) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 17114783927) (lf 88520082333708) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161576584) (lf 963853888912908312) (lf 909805195020632078) (lf 7969822190145161576584)) (node (lf 8254873627) (lf 7822239225953552613400) (lf 8254873627) (lf 8254873627)) (node (lf 5973401673) (lf 9371900844932887904296) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 725164211931660302) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447624741) (lf 1116992771199623222) (lf 7748326147769501958166) (lf 1315079681447624741)) (node (lf 1515697) (lf 7379472334386467536924) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 8855401021365870575662) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 1157559254720086038) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624270987) (lf 3227987) (lf 945863684692525124) (lf 13624270987)) (node (lf 96768768655502) (lf 7379481334988652527632) (lf 96768768655502) (lf 96768768655502)) (node (lf 14832738501) (lf 1080956277062172702) (lf 14832738501) (lf 14832738501)) (node (lf 16913400012) (lf 7822347338732888768584) (lf 16913400012) (lf 16913400012))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 5682272789415183171592) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 7526974227183351070744) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158341) (lf 1135026961187029022) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360920) (lf 1157507576733286408) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073868947) (lf 963856087936163868) (lf 6125057700878335901710) (lf 120409073868947)) (node (lf 8389107765) (lf 9298059816646293913624) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 7379535393577343860780) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 1044923633766301710) (lf 3326211) (lf 3326211))) (node (node (lf 161631833489447) (lf 1117005965339246659) (lf 9224281846451064619030) (lf 161631833489447)) (node (lf 117111747322053) (lf 8855220867485170778140) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 8043618184630142189620) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 945844442769276954) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 80273610948740) (lf 3326259) (lf 1098968479837356068) (lf 80273610948740)) (node (lf 57727649128457) (lf 7822104113566684741648) (lf 1098968476817080356) (lf 57727649128457)) (node (lf 57729259986953) (lf 7896044218846057807900) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 9298059833138968330294) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112710479126669) (lf 3375457) (lf 141303753916486) (lf 112710479126669)) (node (lf 16174686381) (lf 7527109330774125920272) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 819754091852234782) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 66528305913909) (lf 8043744299713359953998) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 684626312694005776) (lf 1044909887320539144) (lf 47830836387863)) (node (lf 1515577) (lf 6715371531134182948888) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7379508369780556333096) (lf 1761367) (lf 1761367)) (node (lf 138555311210682) (lf 1157503178955145228) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 85837127663781805736230924) (lf 963862685005930536) (lf 738675003700232212) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 9372080980121890029592) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 8855256906177794457646) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457297) (lf 17247551508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 1044926383820439590) (lf 22541666230281)) (node (lf 163831125229612) (lf 8855139796094808195088) (lf 9224281871739832057924) (lf 163831125229612)) (node (lf 12175256455500821782594) (lf 8855364982673246896156) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2900034) (lf 9371927874227233570870) (lf 2900034) (lf 2900034))) (node (node (lf 1216014783430656015) (lf 3285391) (lf 1108000967859552338) (lf 1216014783430656015)) (node (lf 102266662445202) (lf 7822338300747308433424) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948559) (lf 1144014369366392862) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 9372081013107238862932) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870385950048390) (lf 1116971880478695440) (lf 6567788564747913576460) (lf 963870385950048390)) (node (lf 16711622837) (lf 9371729699350954491928) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038389123694614) (lf 7896107275837910876200) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523833407) (lf 1157540562351046668) (lf 8523833407) (lf 8523833407))) (node (node (lf 86441664369572614550798358) (lf 1116988373153112110) (lf 1107983372787269652) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 6641584557038233780252) (lf 1056825) (lf 1056825)) (node (lf 8191345281055680184474) (lf 9371846805035894243374) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 801729254424723478) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 1157552659529269298) (lf 110512261177481)) (node (lf 401455) (lf 7379454313390888255504) (lf 401455) (lf 401455)) (node (lf 12249052440094493458500) (lf 9371927859933582409756) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16712016073) (lf 8855401027962940342330) (lf 16712016073) (lf 16712016073))) (node (node (lf 44531361898509) (lf 3228023) (lf 5682236760618164142088) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 9298140877041540218896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410819158163) (lf 1117005965339246622) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 88521021857818) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 1134990677303123992) (lf 6051207674188580175886) (lf 50029859676187)) (node (lf 138001260109979) (lf 9371765728147973521432) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901717) (lf 9371909852132142661672) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 747686058359308302) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 927843783054745658) (lf 747680006213517334) (lf 99517413531813)) (node (lf 2105521) (lf 7895981168451274506268) (lf 2105521) (lf 2105521)) (node (lf 14832853149) (lf 8855419035764380090414) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 1157562553255018518) (lf 3473695) (lf 3473695)))) (node (node (node (lf 24740957921293) (lf 3375445) (lf 1098986072023400516) (lf 24740957921293)) (node (lf 1450033) (lf 7895990169053459496976) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 837764092583575582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554572898476) (lf 9298086864632337252424) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 12013723795) (lf 3277179) (lf 8559964864919107715080) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8043483061248158040088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1144050653250650142) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 801729253485199368) (lf 2056315) (lf 2056315))) (node (node (lf 981886983818403986) (lf 1134992876326379548) (lf 7748380186566983991310) (lf 981886983818403986)) (node (lf 12685107381) (lf 7896134288639582126104) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 7527172396562072010796) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 1107974028549603342) (lf 3482023) (lf 3482023))) (node (node (lf 11745435815) (lf 1144031961552699459) (lf 801725400765317146) (lf 11745435815)) (node (lf 116561924391109) (lf 7379508363183486566428) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 7822338320538517733428) (lf 6375989279) (lf 6375989279)) (node (lf 3457321) (lf 1098966830100152346) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 11074117765) (lf 3522871) (lf 1125990077601628196) (lf 11074117765)) (node (lf 92919941079177) (lf 9297843639466133225488) (lf 9224281855247157641254) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 7527172387765978988572) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105567) (lf 8855364996966898057270) (lf 2105567) (lf 2105567))) (node (node (lf 112711552835717) (lf 3490145) (lf 1044946175029739594) (lf 112711552835717)) (node (lf 1466419) (lf 9297996761853464100880) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 954862082686615582) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 9371909873022863589454) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033067543) (lf 774698305241579536) (lf 639588114242846732) (lf 1252047979033067543)) (node (lf 8120639543) (lf 9297915701458217795608) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 7896026211044618059816) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727732084797) (lf 1157507577001721868) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8117414157133615939724) (lf 783720897659125804) (lf 747687700647411732) (lf 8117414157133615939724)) (node (lf 96114251522628260181950494) (lf 819740897712521244) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 121510733373595) (lf 7600896323561772761134) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 127554154201108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989886728962057) (lf 3211591) (lf 1107976778603741222) (lf 1188989886728962057)) (node (lf 1417261) (lf 774698303697960976) (lf 1098989367538040902) (lf 1417261)) (node (lf 120410416455883) (lf 8855392004271011168284) (lf 120410416455883) (lf 120410416455883)) (node (lf 16510681254) (lf 9372062982216054931510) (lf 16510681254) (lf 16510681254))) (node (node (lf 113809185431687) (lf 3441009) (lf 1157559260223012968) (lf 113809185431687)) (node (lf 29140480991253) (lf 7896134284241535614992) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 1144016568389681182) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537855774774) (lf 9372062999808240975958) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 48929945346069) (lf 774702703288090648) (lf 909804095509413900) (lf 48929945346069)) (node (lf 1531963) (lf 7600869289869380583448) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 7822347321140702724136) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578889919) (lf 1157559254048997388) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270367) (lf 918833285130903604) (lf 115454224416788) (lf 270367)) (node (lf 1564857) (lf 7822176177757792567324) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 8855364992568851546158) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 141297311072278) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454313395251101828) (lf 3391821) (lf 1157560356110778418) (lf 7379454313395251101828)) (node (lf 4228243471) (lf 7379472327789397770256) (lf 4228243471) (lf 4228243471)) (node (lf 14027432139) (lf 9372080982320913285148) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803241) (lf 9150566947541339553850) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82208726765350394861289480) (lf 3342711) (lf 8559928836122088685576) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 9372080975723843518480) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 117661972979858) (lf 1080980466318344222) (lf 117661972979858) (lf 117661972979858)) (node (lf 113643749955258445950943320) (lf 134151224172660) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1270064574955225115) (lf 774704902311346204) (lf 675618014128947214) (lf 1270064574955225115)) (node (lf 1126004373065261210) (lf 9297996766251510611992) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 9372062974519473537064) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 882794047180668942) (lf 3187075) (lf 3187075))) (node (node (lf 98967590600869) (lf 927851479636181059) (lf 7231925400095752077334) (lf 98967590600869)) (node (lf 581699) (lf 6715398554930970476572) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 9298239972726016966702) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 801729254693158938) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1206988891270283277) (lf 3490133) (lf 1157562556342026308) (lf 1206988891270283277)) (node (lf 7583703087) (lf 6862999522521609830416) (lf 7583703087) (lf 7583703087)) (node (lf 5302214727) (lf 981879282806915102) (lf 5302214727) (lf 5302214727)) (node (lf 8523472943) (lf 9298113886230101524552) (lf 8523472943) (lf 8523472943))) (node (node (lf 14161436819) (lf 3391869) (lf 8559982879317617229832) (lf 14161436819)) (node (lf 135802102669491) (lf 783709901133430808) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400518164) (lf 6715398561528040243240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243499579) (lf 141296371548168) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 100060054863902) (lf 909805195021041678) (lf 1286173)) (node (lf 12685058221) (lf 8855392002071987912728) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 7896161321232462676012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 88520752545812) (lf 3178761) (lf 3178761))) (node (node (lf 12282355879) (lf 1144046255204073539) (lf 909811792090808346) (lf 12282355879)) (node (lf 116561924366468) (lf 9297969746852769595420) (lf 116561924366468) (lf 116561924366468)) (node (lf 17114587355) (lf 9150539922645040398388) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 1125988427864424474) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9597689991) (lf 3408193) (lf 882796797234806822) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 6420169578360718196752) (lf 1098976173398474802) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 8855337961075482624028) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105565) (lf 7896161326730020814902) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980976582794) (lf 3228003) (lf 1107996569813041226) (lf 7527046286980976582794)) (node (lf 168229171789875) (lf 7822320286348798918672) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448841) (lf 837769590141796382) (lf 5436448841) (lf 5436448841)) (node (lf 139104664330421) (lf 9372062995410194464846) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118207768879239) (lf 837748700024881168) (lf 639588117598289932) (lf 118207768879239)) (node (lf 8120639529) (lf 7895981166252251250712) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 9371765736944066543656) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025498824769596) (lf 1157515273583230988) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915351) (lf 927836086473351212) (lf 1107975676205760532) (lf 52228882915351)) (node (lf 12819292335) (lf 927827290380025884) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 9150422825756193669166) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 135250735710228) (lf 3162391) (lf 3162391)))) (node (node (node (lf 84122371432581) (lf 3342663) (lf 882803394304573490) (lf 84122371432581)) (node (lf 11068316686594672459788) (lf 927820693310259216) (lf 1098993765584617542) (lf 11068316686594672459788)) (node (lf 119860593524939) (lf 8043744272225569259548) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129453998121) (lf 9371846811632964010042) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 927820697673220230) (lf 3539313) (lf 1108019659557224564) (lf 927820697673220230)) (node (lf 93089501971846011145191444) (lf 9371873810140984098832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 981894675969933342) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 9372081016405773746266) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210760) (lf 900803493190197272) (lf 738668406630416398) (lf 84628054252200188107210760)) (node (lf 8254906427) (lf 9297969744653746339864) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002144061571222) (lf 9298086847040151207976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153061709118423230) (lf 88520215658510) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1319069) (lf 981883680853614644) (lf 1044950569250865172) (lf 1319069)) (node (lf 1548473) (lf 9371702679952213475356) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 7896161322331974303790) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 1157540563022135318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 107762944622660) (lf 9597722763)) (node (lf 3154436111) (lf 7895981161854204739600) (lf 3154436111) (lf 3154436111)) (node (lf 13758980237) (lf 900812289282998302) (lf 13758980237) (lf 13758980237)) (node (lf 16980517069) (lf 9298239979323086733370) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 909801896485748744) (lf 82209907429036952849055752)) (node (lf 65425170161715) (lf 6420169582758764707864) (lf 65425170161715) (lf 65425170161715)) (node (lf 48933972369477) (lf 1135024762163740702) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 1157503178686709768) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407060603027) (lf 900805692213452828) (lf 693632412638461966) (lf 120407060603027)) (node (lf 4094124085) (lf 7822320290746845429784) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 7895990184446622285868) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 909815644944941070) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 1117004865827602499) (lf 8560172038198548529174) (lf 1368103)) (node (lf 46734412161093) (lf 7600842270470639566876) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 7896026217641687826484) (lf 6376087639) (lf 6376087639)) (node (lf 3326245) (lf 88521021374490) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112709673787531) (lf 3473751) (lf 141300800766022) (lf 112709673787531)) (node (lf 7583703081) (lf 7896017190651223769104) (lf 7583703081) (lf 7583703081)) (node (lf 5302181903) (lf 837765192095219742) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 9371909869724328706120) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 3506557) (lf 7231871349203642138632) (lf 46732801155093)) (node (lf 135801968418967) (lf 954846689523646488) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206611) (lf 7600842277067709333544) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140443) (lf 1157540562082611208) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 33537051025421) (lf 119852807774238) (lf 738672804676943892) (lf 33537051025421)) (node (lf 16980091053) (lf 8043744270026546003992) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 9372080991117006307372) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178765) (lf 90170758299668) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174565) (lf 6346364587667236257808) (lf 1125984577425817626) (lf 31338833174565)) (node (lf 1468216364308684866) (lf 7600878299267658596380) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778333) (lf 9372026952319524274228) (lf 778333) (lf 778333)) (node (lf 3326251) (lf 801730904430362660) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p41371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e72964c74d0c4a0f441e592c9002638940a480fd169d359679b874d079e0f14808824b047635929d9d03527664ed49db80f5001d4ede81a874d079e0ef40328f6d04c6094c6c953b5878a0ef48348354a7671d34312861f07a20f2c1e293b300264b2400b81491f3a06647128b4f01fa30229d9d0530e9a0f2c1e29011059e37849d8c2b71f394ebe1a793ad81e60ac29d5c3d908614ea623b9092a74f01940ba53a58ea61d3c33353a3a5ca13229d0c34f02d54e7e93388668eab000401b87770ea94e76225823b019629629cdc7e10eef239c3bb5399800e001430f83d1078a05b49cbc08703314a0e3a7874d25061c1a98bc7eb262e10029cac2e125894a1e11887f90ebe227c943539381ea4e46032800ea71f0af40e6538d8e9a17f4316538b8cae1bb29c4c28b039e087a2efc7490a92177c307537f89664dfa0b0d365031d05760b0815d001d4e1e0df8194a70b183c39987a1111d4e0e26b85aea70302ac0548af6a6ff0f9c21241718ac6142a0b7c171001a05ba9bec56307ed3c9e7928f2707a54dee30b861907a54de61f385d108dd4dde2e485cb07ed3e067c08f7f07a54dd621b848aa6e72bf40538b24a6e3207c1d9525b8c5e496c1184cb982262d12640ccb9015602a46404cb99972029c6d2536f843e18cc114536d839e08a29b5c06101354da63b9889aa6cf1db446e53658c1e1efc47c889099ef347c1c98cf685330e1414c41ed83da098a481c1bf0bb202640cb487191f221c244bc771112e183a22ac36b08a9170e309848a88ab170c11f84551006217644c885c8f432414481435f886e16ba15fc8eb0f410a661af831105320ecc15f881111f2207a9b1c5690dd51ede46887b6a6c3196c3764f1f9e3e3c741e9501985160ddc0e7824aa02f405c80c83d2a6bf07049aa862507a54d760e78377059d3e167c18f8507a54d6e1cc8350a6b322bc3fd535788624a6e94d8232a6ab07040a3535387360d5a9a8c6350056003a9a7c84f10cd4d364688784a6971464289860ea69323e43df5347876622e445d8822a68b219c476c8d111d921ee482887a90bf241442f5343a53610ca9a0d26d03c91e8e45787a2a67f1d4c3a7874d1d4219cc74d533d8c3e185c07b80f30b614cee31483d1079e02440735339a6220ffa99bc88d10794cd63af87f904654cce3688ff08ed31fac264876910d94cc61298234a65f007c05f532da56e1f82995d2a90f6d4ca602f92d0a64f08dc334532588e24a7a985c7530ea24c2a991c7690ffd4c863b48832a63f10d498ed29b04694c6e3b487eaa6331fac20193178ed220fa98ac75b07ae20dc201531387b64c1a967c02100ad4b1696781e8a5770b8c96292baa62320f444687e8a61f00541f9530d802a003a718c7530ea218fc3208e30a6130f6c984530b8c7e190475853098a364c1e20184c9260b20dc4758864909f234442750698e9e1d348348706a6070f94980c82b0eae4bfe3aa8000a5fb20ac4738804a5eb142c71250698c3e185c94185af0e9e1d34384833725ea49443fc875f113e41a4965c7530e9e4b72834d2cb20d14bd63a7874d25ea1c2297dc24b0cd14be63a9874f08b6199a263c3db098d4bde95b87f4a5eb0f6c19b925e90c74a2c4315277800249dc0e647b382f2056408487b325e3239c3ca52e182f2056270bc6770ce6385a450c7510e9e0f6c97084c9098e143c26e86a125e20a84405876111424bce1ed862ea5e31d443a682d905c61b3486052e187b61d443a7874d0c4a187c432886b0eb61d9441b880d05420a7c16c82e305661a8c86086310d9a422c85b850f08021014205840f20e24b8478352ef8042003a976c021044d4bae1ed868d0d160a7c96b84c6a5d3223443552e5a5ca18ba973c62f098e4b9645092e3915e21a2970c0150a160fd296fc4370ccd38663a987510e9a38dc71886711c314b7622c8666a5b70d4438452d987b6132415092d790d6223440652d584be07a2941c74f0e9a16949418708a5a711dc84752ad8c5e4ab415052d18032003a967c7e30eb6201c15052cd81fe3e72965c3d50c5d4b26312861f00361432963c17902114b160f492c3a4a6201a960c75b0fc6079a95fc2e11f954af628086a0a5770b8c15052b9914218ba95bc8e70fa94ad6956862ea5671ecc958c8e70efd4abe92c884ea55b2284955c8af10154aa6468875ca54f08dc952d25d04654a0e19b9282a5471acc6ed443387b210ca941d283113e1d7c3fc9250a5431d443a782cb0d454a7e9328434a53b18bc23b88a3253210d294dc7fd253322344285009a012080c84c52978fee1d6c3f181e4a52b1d6c3f181e29aa31d4c3a8874d1aae35443398d08a52710cc932d265109d4a46158928f85b207a2946d26b10994a2e473882aa5130d04150528787b218ba942c1e924db49b43f15283a49e18ba940c62f114649fe3b28763000149f6077927b804a003a93cc1cb000249de3ea88e70ea949d602f9273803e003a938c05f001d49be41b926d8eb61d663ac8000913b18bc201889d24d723ac41b52698c5e496c11a526791a21fe292bd25704691f960f4875f0fc949963af9263913e18ba930c7510e9e360c6dc868d1b75497e928925d8c5e496e3fc925991a2227a92bc1e924ab1fdc929c8eb0fc5494612a8234a49f0f5c1ec907ea49b0a8c351524b84aa40b2261c3db0985) (ReplayFast.packedGroup 6 0x4f529f1c0eb15a94f863208d54a7bf18f469a53dd8d623ad29edc7510e9e1d3476286b11d7110263a7874d19e21d4476287430c5218942118f6920da421c7e18e870352102430786df26ce224a9eccddd0cea3a829ebc3cf07960f141de802300524d7a9eac40d210d4f4e3a987510cba1d347608b8d1aaa3a0c32080351e054afe82b92bf20714f4608693cf8d623f2a966c68d25994f3621083f2a78f0f949dcc8d303954ece2658174a7630b840e3535d8082010c32e53218ee61e4a97ac19b1ed10fee93783faa55f009407452738c520f441e780a30142017c07450ad80c2065280ac6290c4a00f42134e2b8c520f441e7804f01d533be31792af086131ee3df88f90f5131ae3b788b8948f1a2416b427b802e0b5a046c1c7021a38ac18a87530ea21d3c3a687430c3e0f441e28c6b0d1233c46768cef0c761d6c36f8ba911ba06643b688b70d0209ec1408c7b011a291a7fec24b0ebd3bce00892fa9c6f3bdc779840b1e05336636f841911c2211645d8844993b1d443a786a298d7071c0868e2b022231ac20287530ea21d3c3a683cb078a33c46768cef19b218ec34580ff1e0e42dc64e865d043a0b5a5fcc0ff01fa2fe2715c7530e9a12946764c6b8c4a187c286850b0ea61d3431483d1079e38ac71b8ce119da133413d827f050231ec6358a4701d2039c03e80110072003a71bc6250c3e143428587530e9a18a41e883cf19c233b426682770502323452380b50166003c994801501d538ae1ee87530ea21d343a18ced19de18ec20c86811c23210c46f88b69bc30f3c1e58221044e364e00992729acb1d4c3a881cf0cb9347e3b987f2951718941e883cb028a4ef4474c0ef001d1fbe3a8874f0d411f56076800e8ebb0f9c28641c78e9a1d4471b87530e9e189430f8667038e1d742a785531c4a38441f385088ecb0a0425486808ec30d9c38f475d838e1d4c3a786670cd21d3430f83d1078a1d843ae8c09013206623aec75d0e9a1d4471b87531c6a1d3c71c87430c4a0f441e585c706da1c7c3ad88f7075a0c7c190876b1a3e2d3c45a81490d0201442528e108ec31d343a88e370e9e38e4312861f0d121a2c97a475b86da171c36f871f11b6094647c88f6838f1d4c3a786670cd21d743a687511c6e38d471c87430c3e0f441e281c71a3e0c7c13f875b04a21b7c46d88dd0ed61db447b88b70d021814254871f15160db404893b884a309440e287530e9e199c334874d0ea238dc31283d1079615242a785530aae38ac7128e11169e13340a493bd008e003c0428d6484a31d6c3a687531c6a071c68f827f0ea238dc18f875d0e8618941e883cb04a21b7c30385570d022d3c45b81490eda00b43f682128eb71d4c3a78669046e1d343a88e371c7227241e583c50d121a346f082d101ee0ac43abc337254909463a687531c6a09fc3a88e37063e1d3c33386690eba1d0c31483d1079e2374470876d0ede22dc3f78681042612a40168a8b012203aa0e3c7530e9e199c2238669046e1d743a689c90ea20f2c1e281fd04a21a8435184dd0a020acc0e782cd01ee0ac419b87610c6618c40e383cf07960f141de8ffd202a4a0c3ad9016838f071c3ea87dd0eae1d943f0883107ca079c8104761a01a41b43b081c691a71f743efc88d106109463a690ad0ea61d3c33483cb078a09449e58de08ec31f7c99083e48eb7079c3f187e70eb61d8447488d30dfa1adc2b7850f09b509463a687511c6e38442a987531c6a12943a7875d1c721d0c1e783bd0d1a0c6c85b86df0c66237481a876d116e1a0412882651b2542b6329874d0ea61d3c334866727621d743a88e371c720f2c85b868d1bc24d7407b90aca7631d443a786290c4a1a841f3865308451d763a687511c6e1d4c71a874f0c52189431c863b1c221d7433386a125930f9c211475d8e9a1d4c71a87511c6e18ec70886390c52189421393c70e9a1d4471b874f1c721d4c71a863d1a3e0f2c334935d1bc21a34829875d0c76384401e93b1042e40d49d992832592381a9d8c74d0ea238dc3a78e391bc21a349d89010a78f1d743a687531c6a1d4471b863b1c2218f468f863901ee0ab4856c7530e9e0f3c1e586690cce073c114803d0092003c04290188ebb1d343a98e350ea238dc31d8e110e9e4f1c3348667215a11ac1f3875ca76f237c47d475d8e9e1d3471c87511c6e389434593b70eb942b63a687531c6a1d4471b863d1a3e0f2c1e290ad2797073c16b47b18ee61ec2856c74d0ea238dc3a78e391bc21a3485686250c3e141c8388e2509d23e729e3c74d0ea638d43a88e370c76384431c86290c4a4f1c21153c9839e08829e3c7530e9e199c3a68e350ea238dc31d8e1107ce1a829e2cfc30a4a421a9e1cfa10da23e629e0c151277f1bd47fc52c9a1860d0c829509da6020f826b2c74f0ea60f3c1e292fa8ebf1d4c3a786688ebb1d341e2861f07a2066460486290c2e3cdc7ce81791fe23594964875d001e422c03280691eda122c84e84791c391d767ce874d078a187c1e88199181235949648f37139218a41e783cb277a2d3c07d8de100020b443ae875f05621fe419b8233046e01bc0ec8a8b007203aa9dec62507a20f2c0a2802102914ede79b874d27764edc60453bb8c3e0f441e28198a773066460453b7a76e1d3431283d107960f1407980ed05a205147ce8de101f62d3a9dbcff102f2)) (q (ReplayFast.packedGroup 6 0x1b6c01686390d56089c1828d55038e083c9d8407f8e9e1d343a98ec3078a3b9ca1180d700fa003c076861f07a20654629836d0b8e49345c68bf90d1203c40dd806d0e86185c3df88f7031a1c6c0a786ef0b623aea03ec7530e9e1d341e783bd00be50441318dd919da029c56a807f00fa19ba5fcc74f0e9a1d4c76187511d82189430f83d107960f1407780f101da0b4428581951bfe3ab45fc868d1f393b9ea1180d70e9a1d4c9268b8d07960f1480a8ee72822003ca169053286250a416854318ea61d443a7874d0c4a185c1e583bd25420c0c35081c702223ad4266853ca0a71d4c3a8874f0e9a37fc351874f0e9a1d4c76187511d821a3430f83d1078a414aa16c74d0ea649345c690151dce504406b9423001e1d3c76187511d82187c1e883c5285637fc346942d20a73e7482980fb01e650be0ca8c52a85b493480a874d0ea62e34773941101ae508c0078c9d28571d4c3a683cb078a0b34a14c2a5038e04346765427821a071aa11d24d0c5218941e783cb2845509628682d7259b3ab49668dfea8231d3c3a687531d86187c30b83c5077a017c03080631ea241a41ab85b31eea398437a8eba9dcf405406b874d0ea649345c686290c4a0f3c1e583bd19da04340cd81c706065044773800f2847005c0088019043e507621293d29dcf01847738fd4a8231d4c3a6861f07a20f1415280f31bfe06547be80fb18a53b9e3a9874d079e0ef40528ee6a76b03dc1685015a02a0ef41e78264a02b3eb43a6875304aa376206bc74d0ea6035c80a8025004e02d46ec93b504aa3eb29dac74d0ea6035c9268b8d202a33b405b8e9d0bde02d46ec8391003e009ca0e8639004a02943a88ec10642155c0dd806d0e9e3b0c3a1861f07a20f2c1e283bd2822043435581c70dba0c0c46c88db0eea1dac3e487bf0362052c0ca8c530b8e05348318e6101f60a8c6ff50158e9a1d443a98ec10c520f441e783bd01d2008c01d803927be19747b490311dcf098c1298dd881af1d343a98ad501ae007c1de8ced00460f3c1318dd9014e09547a840d781ae1d343a98ad5249a2e3480a8e8300623b9c76f8ef70ea61d343148617092211fc74e4ee78016002401280271bc23b9c3189410a02b405406b41ed879e0ef40f640d78e9a1d4c56a924d171a06ec0368d55005e09f4a1193d3284a1db43c680df01ae02949da542584fa00bc3a687510ea63b04190855703761d0c31486250f561fb446e813f0216109c31c82110dba077c3559410a8471d343a98ad51aaa09f49268b8d005e002c00480030ea23b041908557037601b43a78ec30e8618a4312861f0c2e0f441e583c5077a007c010802300ba33b4a1180df0f1a1db43d588dd027e5044087810d0d563ad40e386dd0db614f418186390d161a342118ead1bfe0f9c26582a3013a05d40ca54238e9a1d4c3148617093a124474e50158ca64052a10c1bb0282037ca0fc7ab11be1e32a0ec6290c4a0f3c1e58227084e4f4aa08c7530e9a189430b83cb077a15041858eb50222071a43bc77110ed4ed63a687530c520f3c1e880e915aa189430b849d094e3a7474193a50916116c212524da77a503c926810b0ea61d343a78ec30ea23b043a19411023a046c07780f101da33b46298eb5038e1b342a486b1062e0e347fa90b120ae053c0a692eb1cc21b6c9da941b91ca0bbc3b9c773102d4936a09940f021601b43a9874d0ea21d3c1e283bd001e017c0308063215a314c6769415206a50640e381211d6a17aca0d814d1cc249341a8541b8e9e1d343a98ec306da171c0dc8743078a0ef40c687bd0f8a1dd43b887c911fe06bc38d83890dde0d5c73054198e9e1d343a98ec306da171c0dc87430c3e185c1c69419031a1ef43e287750ee21f2447f81af0e36179437785b31d7550661c6874d0ea21d4c76083170e9e3b0c1b685c70e86187c30b83c5077a053c0a68ebb1cc216cc1a886ef20d20a5c38d82eb11ea505e4828812a06b1d3c3a687531d860db42e38ced02161d4476087430c3e185c1e283bd1fe23db40a7814d03423aec73085b306a21bbc83482970e3640d447a82fb0eea071c409831705d550563a6875319da1d3c76187511d82189430f861707960f14344868b0d1a3ab46ff850b05a2505409784db05f60a8c2d98e6120d205347ea54158e9a1d4c67686290c2e132c75d848b029e3a747a48fe508f23f82a09c62507a20f2c0088148a823187c1e883c5281e03b40ca50ad8c3e0f441e290aca81f0f441e58625028950360dc814f0bca4d969b2818ca8171d4c3a686290c3e0f441e783c508de10ec033806908723aec07381971d3a2b546298ced0152053c7a4540991c6501e44c87aea80b09dc3405403a0424ffc205940184aa40c29ffc2552049408612a9020a0e33c1c2069070a7c3019c9f053fda10e11dc84c53fb9b5e36f41fc8dcca7f31d4c3a8874d1d823a7c33a8ddaa7c3009c00753d582424d529d8c38d0765418e1b6818e8ec31a343b04e37a7aa38dc831840f20d9414e829903507960ef47e3830327614f7e3a9874d27be18ec9f053df8ea61d349ef8e82a6db0f3c1e5936ca7ef183c0d893f5a7de223a9f9c60f27e31eac46f88928edf1dbc3c7488b8ee6222a9f7c9050f914ede9db8872a7db050463d818ea7d7201c466c8eb11994fa610b81daa7cf4b5c14e53e585ca071a9eace370822) (q (ReplayFast.packedGroup 6 0x1d4c761836d0e86236c3a88ec10a9203641d988910c4a0f441e583c5029202ec00980d705ae1a2436f40bba77a0f2c3a687510ea63b042a48743078a02ec0078a8b023a0b4434486da81771d343a887531d8215243a78ec30b8e06e43a186290c2e33b42f583910c1e376424e93a51d3a02ec21c848a83570f441e5862502921d343a887531d821524448874f1d86171c0dc874300a23a0c253860f0bd633b2068c74d0ea6207c3a78ec306da06e43a88ec10e86048467681c7062e0e341d9874d0ea603346ff87cb037201f43a88ec10c5218941e883cf0796052406880d915aa012c073870b0cba02947cc8f3302f206aa06cc07d0ea61d3413e82791aaa40646be40d18ea61d34026805115aa09f46aa40cd903e1f2c3d4874f0e9a1d4c761836d037201f43a88ec10e8618a41e883cf063602245c680d90c02152475a940f024233b40e3838d076606cc05280e715aa03443a9874d074e03340d98cec81a31d343a987511d8203642a98e830a923ad430087a901122e3418d881f0f961d3c761836d037201f43a18f17024233b40e3838d076606cc13e80d11aaa014476d40d98e9a1d4c3a88ec10f5202245c6831b0e9e3b0c34682b311b61e2c0dc87430c4a0f441e586db0dbe0d9c0808149277a0514756802d01ae047400781ad0e162b543d580d901bd1eae03e87530e9a129c9d28e8307ce502a06cc02d00fa1d4c3a683cf078a0ef413e827904ea35546be8dd900a23a0c12584a727d2036405282628e17012c02693de835b0f441e5874d0ea61d4476087a901122e343128367028a0c6c3a78ec30e86207c3e5836d037201f431483cf02f2033c75a812119da071c1c681ab07660294066870a819f22443e5874f0e9a1d4c76185c7037201f43a1862907a20f3c67685eb0c1e06b405280cf0e17039c56a411d8e9a1d443a9811d1d810d9e3a687510ea63b043a78ec30d1a0acc64e8f9c823b047408d8eb50d62071a06bc047008a4f7a044c31b0372155c07d813c80fb1d3c3a687531d861d44760806d249a2e340dd855706421c2c6ff807d17f201f4044874d0ea633b406b924d171a06ec30f83d1078a06540a5806102ba0d9c0078e6111ea057c1c487751d761f242f281ae86cf1d3c3a687531d861d44760870b1bfe1a341b3808901ae1d0c030815d001e39840af8ebb0b721bd438d407d8e9e1d343a98ec30ea23b043858dff0d1a022467680d7249a2e34190855700da1d0c1e583bd021604340e3807d060e1aac36d88db0ed61efc7d38c530f56018400780f50d463b9a7d3c1bb0b8e03ec83147ab8c3e0f441e2819480fb1d4c3a6924d171a33b40878eb502161c2c6ff808900fa035c312861f0c2e0f441e286350a7e03dc007805f00c250bc07d8f7d03363d02385c0890e9a1d4c676807d01ae1d44760924d171a0c842ab806d0e9e3b0c312861f0c2e0f441e287ab20e218d47f892a1206a003c02f80612676065462985c706da4b3407e8ead1f4e042c087810d1d6a071c29f84cb05463aec3858e61029e4efa7d3c74d0ea60f1430f83d10112035c9268b8d0f5601f431a8ff1254240d40078061032a314c031868919da01b4a0c81c705f60a8c7d3814d1cc140d607780f7054a50ac9d881c69fe31eac044874d0ea633b406b924d171a4f3c7f8800f01de0a94a138fc69fe31d343a98ced0c3e0f441e2805f00c2018c7b681951fe2066c62990351f8d4f3e03e87ab0c6a41c4044874d0ea633b406b924d171a1d3c76187511d82189430f83d1078a1a2c756850d0a1603dc007932900c2018c0ca8c53282a4f3c0a6814f1cc23aec15184cb038e4f4475a53cf9fda1b447fa53c3a7863e7299dc7530e9a18a41e883cf079600b411480e91aaa00bc56a50718c6601f23d5c07d0c661eac31490710c4a109c3d5808901ae49341e583c500a6038416687ab0112076499d93a4a59b06ec9f650718112035c926805927a51eae3a6875300fa0f2c1e282cd05a218cc10b81cf0d1235f43d5907125994ec63a687510ea63b0431286171f9614fc9ee52bd8ea21d3c95e52cd8e9a1d4c676924d171a071c086807d01ae1d44760874f0c4a185c31a86a10a0214ec75a812d279d41c63a7874d0ea63b0c1b5808919da01f406b87511d8249345c683210aae06ec3a183cb078a0ef40f58dd9072209c41d988210eda237436d822b0d563984183835120a703b4409c061001d1eae3a687530c5218942148e371d050e1e1d9813f10420d8e46f87aa81131d343a9924d171a0f2c1e2801700320d8c64e82cd0e9a1d443a98ec1249a2e3400b801906c61a2419085570e860f3c00883cb20a608a431c86df11ba1db441088d90eea204c64e8ced00fa077c14b8089038e04341c682ea86c71d3c3a687531d861d4476086250c3e0f2c1e29424811301f43a687510ea63b049268b8d064206ec3a78ec30e860a8c0f58e611bb20d8c1c383b304ea09c456a80891af9414e00c8011249a18a4312941ca02b41c48454ee78e9e1d343a98ec30ea23b04312861f07960f14168850b25992fe662985c701f6418c63d813c841f20841d9407f9e0e04cc7ce407d8ea61d34676874f0e9a1d4c76183c51dce508c06b807d001e03b430f83d1032a314c1b6924d171a2fe434480ef02161d4476083210aae06ec3a183cf07960ef403f876b0f52207c46d813f0dbe) (ReplayFast.packedGroup 6 0x5447fc40b3868e368a046c08d146601d4531408d80e201cc5ea407f80fa1d343a18aab18462da471f8ded037a0a0407d829880fb1d4c3a6861f07a20f1403e807f0332314a03fd3a50e9a1d443a98ec1079e0ef41e283cb0176042c046935f171a18a41e8807d01d62b5406c874f1d8602cc03f868b0d1a3ab46ff93791d064f4c0188edb00de4f2c6be407f81661d343a983cf077a0f141e580bb021602349af807f171902ce314807d01b2187c237874d0ea21d4c76083cf077a0f141e580bb021602349af8b8d0642155c1e880eb15aa1d3c761836d0b8e06e43a186250c2e1a2495e871f11ee1dac44888db0db61aac29f8eb50a3e148c7978eff01aa183a046c0d90176042c3a7874d0ea63b0c1b685c700fa1d4476087430c520f2c1de802d05823ab418d8549171a155c190811d01661a249d293791d06023438f875b11ee4f7c3b588db0db61aac0f8830a81a31d740fd40b3a74a1d3c3a687531d86171c1b6802d05823ab418d8549171a1d44760855706420474312861f0a1603ec6ff83cb078a0b4407b850d002a0b5c0dc81ad031a02ec03e862907a20f3c1f38e8301a2023456a82a301ce398400f800f00b202cc0e78dd9045635f20d6c74d0ea600b41608ead0a922e343a78ec30b8e0db418d87511d82155c190811d01f637fc05d87430c4a187c1e583c50f8a1dc447f81ad0d12142c28682d1274a0f9c741808d0e3a0a8c73086f51d76132c75a810f19d906b63e2877111fe1d343a981ac823b06e408e431b8176042c3a9874d0c4a0f441e58ced029e0c6c75d42c181b202ec085874f0e9a1d4c761836d0b8e1d4476087430c4a187c30b83d107961a2c2a7858d029633b40a78ebb0b6616bc37784bf0e3623ec3b6887309e603f4160458d8e9a1d443a98ec10e9e3b0c05d810b06da171c31283d107960b042a781b9064203f408ec14118f6062a06cc0d90ea61d3408e8ebb0b4e02ec08587530e9a189430b83d1079614f46768eb5021e0b020b9d37f274904763a68753023a1794676411d8ade036403481770e9e1d343a98ec3023a39840b986f501e6163208ec56f01b201a40a580bb021601f43a9874d0e9e189430f83d1079e0f2c1e2870b0ec2051408e8b8d01fa3ab422184590a1a4a8497d4761878a0ef41a9411d8176042c03e87530e9a18941e883cb028a3c4c08e8b8c8ebb0f2c1de83030c6a0c1a2c6c0d9029610ac3a7874d0ea63b0c1b685c70ea23b043a183cb078a1634442877511ea1c6c344868d05a237fa385c56f0e9e1d3438340d9817601f43a9874f0e9a33b406c8ebb029e179478d8549171a04340e3811d01f637fc38587071ff11c2e3a7874d0ea63b0c1e283bd0dde1bd4730836785460d5208ec74d0ea21d4c76083210aae1d3c761836d0b8e06e403e87430c520f441e7818b0f7e1dac3d488910282183c01680d527c5036605d810b0e9a1d4c31283d107960b043a6875301b2047475680fd1ef903663a68753077a02ec67683c5033e053473083671d5a15245c680fd01b21bbc1ab45498176042ca0743678e9a1d4c05d810b07a218941e5831b823a0b060a28b8c823b1d343a986170176042c6768625021e043475a81c709961b2c29f40d98e9e1d343a98ec306da171c0dc807d0ea23b043a1862907a20f3c345854f0e3623dc3b587a91122183c9d284371d3a127424c8ad51d0603ac715804d005a35545c6831f0281035e2658508819b1d4c3a7866e81771d3c3a687531d860db42e387511d821d0c1e583c501761dac47b80cd0ec21c7c5238dfe819b03349d240cf81ee003a066c7530e9a1d3c76187511d820db405d876b11ee171c3a1871f0d163ab434480cd0c4a187c3ae40cd81761dac47b874f0e9a1d4c761836d0b8e1d447608743019a036475640cd81761dac47b874f0e9a1d4c76185c70ea23b043a180d7019e047406640cf819e004c03e87530e9a1d44760862907a20f3c9ef865d1f863ccc010817900ae3fb407380650fa904760e7875e81af033c0e280bb0ed620443a7874d0ea63b0c1b687511d82035c6ff83670d12047410e87510e9a189430f83cb078a3de4168850b278606ae29c82ff0d9904763a9875127be19747cc40d18ea61d34064806f01a235f206bc68d06360b02068c013039e015c9de805c819f02ec3b5874d0ea60d9c34480cf03561d343a980bb0ed604740688eac819f1d4c3a6811d1d5a189430f80d7019e14321b3c7530e9a02ec3b588f7035b1d3c761836d0b8e1d0c38f40d78e9a1d4c1e883cb0c4a05245c680fb1bfe18a41e7807d01d62b5474193d301ae073c0378d7c83573a0c3a687530c520f3c1e8807d01d62b5431283cb02923b8c0188b8c823b1d343a988f70e9e3b0c1b685c70ea23b043a180d98d161c7a06bc74d0ea618a41e783d100fa03ac56a862507963b6c01881491719034606786290c4a1092066c7611bfd02ee3a68753037201f43a88ec10e8618a4312861f07a20f3c3d488db01762e342ab8321027e04f401680fd01d63ab456a80311d06033c21480cd0a19033e1f393a4819b1a2431c86de817718941e883cb028a01f43a687510ea63b0431483d1079e034475a854901762b54075870b0096013432e8f331f3205e406740bb8e9a1d443a98ec101a23ad405d831f0356355205dc74d0ea603346ff80d11d6a207c0dc874f0e9a)))) (q (q (ReplayFast.packedGroup 6 0x1b7c47188990f5e06ec28b810b027e102446e88df1126236c47c88570c52187c1e783c507ba4af4290808307ce3a24228819901d6315c56b8089005e38046ac90190199114603e84a10e9e1d343a183d10c3e185c1e2806d20a6065462b85c50c1e114421585af1d7e15dc2be8fe881071d3c3a684090a421d0c344804b0c720f441e5862502922e3c3a88ec50a2e042c3c5861f078a3abc1fb80fd18ae06540cc808301da1eaa290c3eb0fdd145e204874f0e9a0f441e5862502922e3c02586290c2e0ef421292bd0a7a18c43858e390c660c2a276c74f0e9a0f2c1de8a6288131d3c3a883cb00961d4c32e86330d464e243af43a58a821c2a025c74f0e9a1d44762807d07a2189430f83cb078a012c0ca819900c20e942048149171e13b4743863b1f323c0c018813315ae3f0c04387d489db18942048629084d10261d283c50c3e0f440258199032a01840a586890e9e1d343a88ec50e86189430b83cb0022003c0ae80f502be03b40798e6519e23afc0a287c5071206dc2f28b8f0d560c842ab86db11b224143e481af021e31ea1d2c3c50c3e0f440258199032a0184344874f0e9a1d44762807d0e860f2c1de800b277a2e3c0dd83210a2e00b40118021003e33c42908e87094a18ec5ea8f991f860f74087810d193a10241d28eb91c7213b41818eaf05464eca290c51700421d3c3a687511d8a01f431486250c2e108c01e92bd1ab214f431e88f68a2f1d343a78516809714843a7874d0ea23b1402593bd171e0c84005800918ae1a2403e8743005a008400f8cf10a463a1c31d8bd51f323f0c7b483dd01fa043c0cd83a51d5e3ae47f684cb02d9148e31486250a46108a290c74d0e9e012c28bc6290c4a145c2138e868a2f1d343a793bd171e0c5c1ee87511d8a0c84344807d0e860f4431483cf0c762f547cc803102662b5c9578fc2862f1d3c3a686290c4a145a025c74d0e9e18a431283170096145e2148e371d0d012e18b874d0e9e1d44762807d0c521894025863b08463a1a203c6751bb9012e3a7874d0ea23b140258557064200b418b8c5703721a243a18f99074a1b7c07e88e31d5e22643d7813f080e004428b800f01ea133c7f68ebf029e33c228bc74f0e9a018402f8cf125ea3fb2203c5170e9e1d343a88ec50096155c190802d18ae06e434487430dbe238c44c87af027e042c46e88df11260c5c1d2906d1f3218a431286170ed63ccc211908701ea061474384070c1e102429080651bc23ae436bc6350a81145e3a7874d0ea23b14344804b0642155c3a186df11ba237c45b831720da01f431486251ab209fc21190871d0e101c340404b862e18a4312842307a20f2c312874d0e9e2e3c0a283171556315c34487511d8a01f43a18e87094a18ec2a983a501e21a8426e804b1ab209fc18f86df11ba237c45b868080973e643a6874f171e38044fc80450096003c56b85171fda1dac031805f020e42646788f690f2a053c05488e7109610d228bc74f0e9a0184799901900de35fa1d2c74f0e9a189430f8509148e3aba18bc74d0e9e2aac7008c5703721a243a88ec500fa1d0c1e8862507960f7495e8bf91d0e129431d85531f3242a466c802d17aa10641d283ad062e0c7c1908841108e210c71c8d59171e241444c88df009605143e488e30f1a2b5c08581210dae037c75c8cf102f2145c0d74cd980fa1d3c3a687511d8a18ec8548f9907a218a4312861f0c2e0f3c1e581491e062e3c01a80310266356456b8fc304524db407580e903a649cc994845b01da42642d78fed0b023afa5fcc74d0e9e315c3148625084e148e3a7874d0ea23b1429186d9863e0c846ac8051171d148e01692bd0d121d3c3a687511d8a01f43a186250c2e1b645c7855719b218f46ac804f15ae0a042548d7d0db61aac29d8eb90a463a241f38eaf01fa3e545fc8f8e8a4706e42e2807101be1e4c3c788291176226c3d6860f0a4604fa6bec07d09520a043a7874d0ea23b142ab81b911ba238c46f88990f1a1ebc06f814100e203f474483e71d5d33663a7874d0ea23b1436c8b8f0aae00b495e81b90d1201f43a186250c2e3e6485486df01fa23744718eaf11be22641f388930f5e3a2409f84a10b8a042c9a58c7b8a7a3ae236cc02d257a06e4344874f0e9a1d44762807d0e8601340288ad71ab20a04254863d2152421c5fc86d911ba1a8446f83e70f1a3a2403880de97f31d3c3a686250c2e1aac28d853b1d712f56252863b0aa63362555c2b31939298e1838810948f3e6483684e9215123de84390a91f86147475c481f8d9a1c2a408c70b1c710c6e3a7874d07a2187c1e283bd087601a41a881971cca1c3418d8c568f8b1d3c3a687511d8a189430b83cb077a14fc1838eb9038e1ac40898fca8f7f171c83187710e3d1eae3a8874f07960f143d5800f07da006c16686a88f571d443a780f30d420fb4007470b8e9e1d349ed870b1d711e2e0dd83210aae04f4a0486de8eeb171c1b6871f03161dc647f876d91321f12385c1111f95047608e8c4f182a054c5d4411d823a1c2a3b5cf331fda05e47cc4761879e3ff2385ce5b029e32da160c2c1068e0d0482d458d8cea392a2a4c1531ff10c6e3a6811d05833fe41a18fd885334d1c34041ad80fa1d443a68e630c7a349a08ec151029a33a206ac74d01aa2faa06cc347046503563a7874d1bba374c9e08da28177) (ReplayFast.packedGroup 6 0x10a0c3cf131dc6032c7a0403b8e9e1d3401d8cf08107116c031809c80771d3c3a6803b18ae01b431483cf07a2012c0748ad70ea23b1403e86250c2e0f2c0a48b8f030e06a41ee84191d0e020c0178d59034e3d040548ea125f2122a041c04b1dbe020c77b44198aae12a414081bd0c7600c406f8419074b1e4c414884883531d343a783d1079618940a48b8f007218a430f84250a1a3a1c757803101fa3b8a0c3c0390e9e1d3431486250032005c2128185202a3a1a01dc03b0e9e1d340c390ad001e0254049831f1afd061e3a7874d030e3a1c31483cf07a2012c0748ad70076001c01c874f0e9a0f44312861f0c2e0f2c1e28149032a2e3c82980f502be00c4285853d1d7e3bfc75784c11d71061e01d804b0c4a18a4212801902e2109c3a6874f079e0f440748ad7079605247718b8f005e194c6ac417180721d3c3a683d10c4a187c1e583c5029206545c78061001e03d4079817105a23abc07f8e00809700ec3a7874d0ea23b1403e83d10c52189430f8617078a00b402586390c7618f47438d59080e108c028804f00922e3c56b81bb0642155c25483a501be50843c887930f1e226441488bb104a226c3d6813f021633c40878eb90a7a061c0d3819501ea204a0d3c0390e9e1d341e583c518ae03f407d8eaf1c020f9c16b81cf0145061e3a7874d07a233c43a1861f078a3c3c0cc81a70352315c1d981870c1d0e963a6874f00fa1d44762804b0c7a35641d2821700850e96036807d0e9a1d3c3a88ec5009618ec743863d1ab201445c78639079e0f2c11081ed00721d3c3a687511d8a18d49e141ed80721d3c3a683d10c3e0f2c1e2819905ae315c07d8e0080971d3c3a687511d8a07b436c81ed080e0e94210804b0e9a1d3c0168521117e20a43f988b9117623843a88ec50e86145c6ac8051043a2e3c2ab81850dbd148603e87430d01145e10881df00850c7e3a78753046e19ba025c02d00721d3c3a687511d8a01f41e886290c4a187c1e786070c0a12a42508ad71d12039c027804d0122023c0368d59171e35fc62b831f06d24b3407e804a88a33e6416b82bd1c01101e03e874f0e9a09fc1408d59009e2b5a0f6c1ed074b3da484380838e9e1d34314861708fe020a18dc0390e9e1d34312861f07ba13bc02541ed8ea21d4c32e821b008718a430b83cf077a010a0c2c0390e9e1d343a88ec50c4a187c1e583c505ae143405bce010d1e3aba044c5a70a75020e2488ea0809714347574043892209ac3a7874d1d42101c03e403b80761d343a780431d41011644c87908087002c00180090e9e1d3403e86250c2e0f3c1de86751bba09ac9eb81f50052008c5c78e3926a20e9201cc74f0e9a1d44762807d0e861a24025863900864ef45c781bb0642155c36f88dd11be1e34022806d010600e456b82810952037c0178d5900763a840f68406807718a430b849080731d4c3a883d10c520f3c074803b00721972041c04500da1d3c3a687511d8a1a2402193bd171e0c8402586390e86155c36f88dd11be1e340dd807d014a011c56b80b5016e4f62023c2810952036a022c74f0e9a1d44762868900864ef45c78321009618e43a185570dbe237446f878d037601f41e886250c3e0f2c1e2819918ae011456b82810952020c02380a5004e036c06e806f00e200c40178d7f1d123a1c6ac938926fe1aa2023c07d0e9a1d3c021804515ae4ef45c786290c2e0f3c1de8089030a00a40234185830a032c7a081331e89061678981331e2d02263a6874f0086011456b808300fa12a41e2861f07a2066462b87511d8a1a249de8b8f0642012c31c87430aae1b7c47188990f5e237446f889303763b7c76d8ee3027e061430781a919e1020e03e82810e861d3c3a687511d8a1a2402193bd171e0c8402586390aae1b7c46e88df09521e340dd86290c2e0f3c1de802d0046007c06e849104d633c475080ad1bb901161e88629079e03ac00f80e68087012c31c86890e9e1d343a88ec50e860f44312861f0c2e0f2c1e283bd010600b431980890332315c0dc8043171e0c842ab86df11c622643d7813f021618c42a0830b1021010e3a7874d078a187c1e880890332315c0dc804b010601142108043005a18e43a886290c4a0f3c1e58145009a2b5c350850901e2003c228806f00e235fc744937906364a84125445180fa12a4140874301be1e4444c88bd0ec902260258083008a10840218633005a18e43a7874d0ea23b1403e83d10c4a187c1e783cb077a01b40448b8f028a01340288ad71ab21a840de828109520c7c28480df01e21e44007889900be1fc41318211081309546ee40898e9e1d343a88ec50aae0c84041802d03761a2402586390e861b7c47188990f5e04fc08586250c2e33c4318810f0a823ae2022c0430096020c319874f0e9a1d4403e87530c52185c1e783cb078a0ef432e821d0d460b34022808900aa0384023c491008d02263a7874d00fa18a430b83cf077a2a2c031805f0912011e13193d8808b0f1402580830ea61d4432e821d0ec1010e041804b0c721a243a7874d0ea23b1403e87530e86010c743865d0aa601140208b8f15ae0c8404440438e9e1d3402586390d121d44762807d0e86011c0218b8f15ae0c842ab80898dbe237446f88b70ec9020e3148625081210943a7874d0ea23b141e883cb0c4a05245c7855706421a2402586390e86)) (q (ReplayFast.packedGroup 6 0x187c03283c5077a0d5c1e881970ea61d3c3338447046e00243f988511096223447387fd0efe08cc06280c900f63c6c1a38f3c8fe710ac30f86170b660f642198431017702ec3f8c6770cea01f205dc75301aa19c46ce8be70dee02ea3f7c3d90fa610c43eac4771eb91f4e1ec92648f93093494347c594d22ab40568a3c8f5f047431a87ad8e5642823d5c0a9015632223c9c7530e9a3344666867319051e463a7874d0e1205a4383478f8ea61d3c23586668f1b369473886731cd51e266408a9c8f0b066c058800125521e1202ec3d9263d016e02e800300b51dae0dc80fd063a05023b0c03104f201bca10475f86fa0e22385c74b04fe18fc34046db851a039a36cc5f70e811aa62fd853a8bbf36449518dc88afb0b8c1a181e90a9f49541174523897a0a54074452189564dd228bc1b10f9224143c487bd01b60eac0c644ed8966172c31644518976039a20cc69f0ba61c9a203c74f065e1a6c3744389837e066218fc12f025200841968148863703dc26d431786da1c72152c015279907b60908327008506a62ae85f9095a18b20d3c0250179061e30793f5036506160dc85e5029e044c0d7858b11161f4a0b9c17314ea09dc56a4173850209d46ec415d837a01c42e2818e81c306e41b4806f031d033615c82bd235502de000932b02a9013e19085570093183c9f8813c808715840a2403b804223a201cc04f019a00ec02f80a50e9e1d3403e83d10c3e0f1401c802d003e03840078ad7016e06f414084a901ba315c3c4819502ba057c482814b1cca33c475f87c9071217940d840398e9e1d3401c86250092187c2868eaf07a218a41e58149171e010c62b80fd1f163b8c2128f8f081a3a1a021c0390e9a1d3c31280490c3e143475787511d8a05cc3478e01030e01b43148317084a3a1c6b280431afe2b5c047831e82e71d343a783d1079618940a48b8f0072012430f850d1d5e033401d83c51e0e3e7407e813318ae3f1c0ca802520a503360248011002e061a027c04900721d3c3a683cf078a013c0668013049606146bf901104763cda066c61f0c5201249d2846f0076019c027801f0e9e1d3400793bb18ae02de02480390e9e1d34312861f07960f142868eaf016e040407e8e01171e2a2c16840b78e9e1d3401c86250092187c2868eaf0ea23b141e583c51f3a3e2c34784e71c024ed47ca404f80fa1d343a78629079e0f440758ad709520a040de8049007602943a88ec50e8618941de84251d0e18ec71b87650c6622f413288991bba1e4481093ff081a0372024c03b014a1d3c3a6807d0ea61d443a183d10c52189430f83cf07960f140248639019a013c02f8065032e315c0dc817301d62b5c14084a90eca22f444c879101ba011c0388e89016e05245c7803101fa3a1c9bf8eae82e7108432e821d25f502de01d80cd009e017c78980391f3a1d3c3a6861f00ca0f141e8819718ae1d4476286290c4a0f3c1e580eb02923b8c56b8b8f005e00c4038806f1ab23a1c7448d7f26fe406405b40cd80721d3c3a687511d8a0f4431486250c3e0f3c1e583c5002a006400d819901d60b5c0a48c5715ae38045c780fb1f3a3b8c34780311d5e0fac743404f809e003c1e5803b004a009c02483bd019a05c6318830a828f4c5c0f340cd8e9a1d3c1e883cb00760094312801f028e2e3c02487511c72207c31286170c621502027c171009200e43a7874d0ea23b141e8862507960f140278f9d084205245c780cd1d5e1a3c70082d1054a03bc71c8f79021a33c20b8c00b00921d3c3a683d10c4a187c1e583c5009e10840a48b8f019a3abc07e8c5702e20662066c0390c4a187c28580f7099a03c431884ec809f012401c874f0e9a0f44312861f07960fd4285863101ee133407884ed028a2e3a024c03b014a00e43a7874d0ea23b1403e83d10c52189430f83cb078a03340d38eaf0a9e05cc31d863d1d0e3564213803d009e0124028802d080e003c56b8b8f037a12a406e83210f1e22ec3d6814101fe03f47008c5705a203cc0ca41739f321d343a781a71d5e1d447628039216e1a3c70080cd007618a431283cb078a13ac0b982d12152006c1fa80f7001e007c21341a7819a00ec3a7874d0352069c0b98f990036003c00f8025277a3c0c7e18133171d069e7cc8039216e1d3c3a686250c3e0f2c1e2850b01ee069a0d4c0cd0076029401c874f0e9a1d44762807d0c52189430f863b0c7a3a1c6ac842707ce0fac01e804f005a101c744800f15ae12840de80dd0f2620a444d850b099a133c75c8ebf0b6e177a066c03b014a1d3c3a687511d8a01f41e886290c4a187c1e2805f00ca065c62b81b9035218ec31e8e871ab2109c027802d080e014456b8b8f09520c842ab80dd0f1e22ec3d6814101fa03ec0f68eaf1c020f9c0e780cc83531d3c3a6861f0076017c1e283d100ca065c3b58c56834f0b4482782bb1c01061e01c874f0e9a0f44312861f07960f1416b8149030a14347008b8f1f3a03fc7574173807242dc806874f0e9a0f2c1e2845080973db47b486d11ee1010e3a6874f07a20f2c3128149171e00e43a88ec500fa00c420c8f0706363b8a01dc74f0e9a0f4431486250c3e0f3c1e583c5009603a456b803b029206645c78c57030e03f4757817300761d343a78629079e0f4402580e915ae1d44762807d1d0e18ec0218f691e06032c79940438c66) (q (ReplayFast.packedGroup 6 0x150418585de8097021404083d10c52189430b83cf07960ef402586310c6a0994244885111d2238c6ab80f31bc216145458d6527fa11dc8128bd5066e08d43fb88eb0fc607941018209200a291c77b4bd58ea61d3c5ea86711b3a1bcc6eb4d6587b21d3c3a68dbd1b761bcc378931e9aaf02041e783bd0c6a09943148617091223a431887510e9a18941e283530eba1b3429e80f50b0a2a2c69e8a7508ee40947db904306864e5269ec6290c2e12249fe8a63a09e0d0c6cb48e38c6218d442880810ea61d44a0088e301e637842c287f114c633663398d3b1d3219047354c9d9a7634f431d8d2a95ab1d443a693df1aad291e00f8013028a0162471c63511b618c4a008081079e0ef413288e90ea61d443a686250c2e0f141a9875d0d9a14f407a8de10b0a09543f8901d14c60d0c3398e4691b7095481e4851879e0ef413283d90e9e1d347ba8f511eba095423b8dbd1b761bcc2a4404b87b2021402588db0c661fbc0138a4711c62b540fb81ef193a03cc42882b0999b1cac33e4c9d8e9a189430b83c5077a0d4c6668541193a2aac39581ad0686410c7d8847711ed32769d48c9d20b5333604080bf010f03b4040861f078a003c0b580870711327684986250c2e15047e78c7b8a4a0b9470a4ad58fde18cc040874d0c4a185c1e583bd11d215042ef830703e203cc2c28a8b0e5636f45ea93fc951742f49d48a748bbf1d443a685de91c7291c31983d9218e42ec96988e301e6161453a81f715160ac253ac7530ea236e46db863b1b49291e31980810ea21d343128617049a23a42a08a4714ea2b5407985850fe21cac74f807d1d2e39c431d93c497f31d3c6a6930b1cf92f569ef93f895ab1d443a6875d0fe21cac0e38e9f0d623a5a555cfc3209e1cac9f24a75810209344748a470c660f6485d92d311c603cc2c28a7515170cdc2a44a75a67e1d4c15881f114c619cc3798e4694c71d443a693df1d3d238e1ec88e320ad291e30b86250a821d4c3a690c721264ea47e7852513f33a5c3398e9091b7012c04087510e9a18a43128617079e0f2c1de826511b612244748541061627e452385df8bbe298c35786ad1b19298e3a687510bbe071c3588dcc948f0f2c1de808111d20c2c30b86250a824b4c7e58d891b66044c64149f9877a02041e7826511d2185c31285410e9a23849ff82550fe21cac7d688f78a4a3a5a474c025018d22ae47588aa91c70d0c2a448e184aa40e246dc3d90ea21d343148617207a431c12a848921264ea46dc8dbd0d5e1ab446cd31903d122e69938230916f0204063404b8ea61d443a7874d0c5218941e783bd1eea1ebc7b882690e5601f43ea82550fe23d4474f86331ed2012c31d86a11ce24b2433347d58e9a1f546de488b810203d40ba4851866e49a240fc8a50c5d204e84c8081201208246c98efa8fe7004c00747ad804a069c007939702d51e4628784028b0b020431486250846109c00f930c8a931d4c3a786670cd2111c11b93568863146c82540398dee1bd401c4085810a187c30b85b3078a0ef41ab874f086242947f283470a9242642c28813017516161e783bd04ca07bc31a87ad035915261e783bd0c6618c41328791214110c63a9874f07b215243338669088e08dc11887fd111a214421884330b0a11dc7f047918e5602ea2a4c3d90ea61d3c3338669088e08dc11887fd111a21449d48430810b09341e283bd06ae1d4c3a7808507b2199c3348447120649943f940858c3e185c2d990a51fca0d1c3f887ef0109035600c83f2810b1d3c3a68e451c961bc472440818ea61d3c3a680810e0e22dc040879120d21d343a78709066e0f3c04280a5077a09a444587530ea21ebc814825b0c6608d484c924f20fe1fdc23f88eb1b6e36e441b863b07fd02063a9874f0cd2222c0408069010a096c85280a50f5e0f3c1e8862900c2039c1de82690e9a08dc11887f711d620dc06a90a10e5636f453a80a919190356042888b04b602943d783cf077a09a43a987510c624264927907f08fe0ffc6db863b1b7102ee3a680391ba61bd46d140818ea61d3c3348085014a1d4c3a78081103e1eba040c8b9078a0ef41ab83d1010a02941e782690e9e187c0408063032e236406a80bb0f2636ec6da85491b2d02ee06a8753017619c46e748d984b602122c6c3d524b902061e283bd06ae0f3c04280a504d2222c03580810b1922e63a9874f0c3e185c2d988b78876199a445c3d90ea61d3c333844719de11ec042484984a6496a2a4c6f30a911fbe3148848810b1fbc0338629010a212630b84888fdf02143f787530e9e3d8440fc4390ccd1fbe23883d90ea61d3c333844719dd1ebe3148617091d02163a9874f010a1fbc33480670e9e1d3411b87af0e120cdc119924f24b91ebe03380651fca187c1e283d100be065c3a68617079e0ef41ab85b3214a16343d782648b1b3f9485283470c3e185c2d9874f0b1a1cac850863520520954409cd9b0de236822c6c74d00fa163406a481191d60ac43f1928e8fdf02143a9874f1ec219a40348f4907a2187c1e28063032e1d4c3a7874d077a08dc3338459088e10ec7ac870707aa3dd41ab8347023a08cc39587fd1ee2223431888311ed23d743bfc40b07c102163a9874f0cd21d4c3a7877f010a199a3bfc2370ea61d3c3a68667088e1fbc3bf87090e0e0cdc2b787c9a68608ca3bfc2370f92) (ReplayFast.packedGroup 6 0x177c04480ba8f230ef41e58305079e09941e283530166012c04088e104aa1cac80e93a5038e0d0c1728d931f5a10dc0768174832b02041e8861f078a3dd481e88db2126416c3c886311026065431890bd01021d4c3a8874d0d9a143c3bf8d8f05c21fbc7e7477f87ae1d4c3a78671080620d4333845911ce111c83b882b0efd204e85e87ff8ea61d443a7874d0c52189403e8ddb0c761ffc6d747918c4a185c1e583bd060a431c2ef853b0b07169c44541958eba03b43d640b380960f141de835701661e4431a819517aa32cc1a385830e5606b40f888128b0718d41a38b550ea61d4441882350ffa22344358583056207dc0f88d9f1b3a18f467c458387ae03bc07b8fcb2162160c28e84c8996718e43a987510e9e1d343148625079e0f147fa8fe10e56199c334845908be108c7ee824b08164a849998e8497ab06543c8863501660f141de835700960b046598bd516a932ce0ca82c101660f141de83571062012a5aac6390ea61d443a7874d0c521894847872b16a920c668d87530e9e37fc3398e5f0de24b7c72a41958f2218d405983c5077a0d5c02587530e9e431c84983d7196606546ff8cdd0ce608d433384590ffa111c83b888d081620c41f04cdd8ea61d4431286171cba1abc3568e051c9e0bec2a04195a12618d486387530ea2189430b819519ba07dc17d81f10a823f3c2928d039b92340c31e8dc699bb424c31a90c701020ac499e80ef088a3f3c2388cdc832b424c31a90c70fe2065415882fb1f9e33762928dec832b1fc484990c71ff21d4c3a683d10c4a187c30b83c5267a03bc07b85411f9e06548598525023a4c24339815319b932ce84983d70c6a431c1e283bd06ae0b0482d8dff196619cc9344cb38ea61d4472e86af25592d5603e8e630c7638fc3ffcd850ccd1e460598639078a0ef41ab80810ea61d443a7874d079e0f2c13287910ffe380452382d91c562d546d08d9f1b3a368c378863d0c76366c67c8d95267a1fce1108227007a1fca5aac0b30f221ffc70083c5077a0d5c52382d91c560f4417f86cb00961d4c31283cb04aa37fc7d686731c9e32cc087814516a938ae1a38fd51fc2383612a83d72509380605987910ffe0f3c1de82650c720f141ab80810ea61d443a7874d0c3e185c1e582c11c0236846cf8d9d1b461bc431e863b1b3633e46ca85b10442089c01e8013001e382e26880f10eba1b32700c2c127fe0f5c70082d904aa4ab480e4e018f220b0405987ff0c720f141de835700961d4c3a8874f0e9a187c30b86cd04aa3d4468d8dff0ce6397c3788e55086e16c426884cb0b0a0fbca018e3c9bff18e43a8874d0c52189403e8e63274a18ec71f8d8588b2108a68dc7f10ea61d3472386731c951ffe1e783bd04ca0f141ab87530e9e40f446d87ff0582291c16c81e911731f8c47587f71171291e3a8874d0c4a185c3668e0b05611ffe3a987511b3e3674928863d252d1e4605986390c6d02ce1e283bd06ae012c3a686250c2e02cc3198635217a3fb485d90870e560d1c3ff879110260bec2a08fc30a4a394a409c74d0ea2398c3128617038e0ac435880ef0a82394a3c8d08707ae3fb41a3904f0f220b6495647ff868e020423887f1088a08d42b787e58ffe1bf440d88f28f231d343a890bb0e56398c6ff908681670f141de83570ea61d443a683cf04ca02cc31890bd1fda50048189087068e08d468d83d71b4636743fb82d90ce223ac36688370f2102ce1e783bd04ca36141e2835700961d3452388131c56380472487e51faa02cc81c47e588e239c470682d90e5619f43f288ac9ce31d3c3a68ff5068e08d46d18da10fee1bc44758d9b0fc64cf49484e49878a0ef41ab874d07a2187c47082551faa1cac9d28437032a0472718c50f1bd938ae3a68fed280242ec059c72b0165204e81e90c711b6424c1eb88131c1b189430b82b10bbe382e07780f70a79380604087530ea20f4431483cf07960ef42228441267a0ac418580250182003c045935d01d5291e1e783bd04ca0f141ab804b0ea21d341e583050582291c6c984711b4a23849ff872b1cc637fe0e386b11bdb0f5c44e4da58ea61d3c3a68da31b421bc496f8d9a9b271d346c888e10e561fc47254d918ea61d346c6cd971b4619c46ce4a47a07a236c5234d85878a0ef41ab874d079e3dd41348f691e9218cc31883471ea23dc412a872b1b4535fe28d93a29afb02041e88629079e0094093800f017e00fea09803f01d508be47587f7264e08ba47bc7530ea223dc7188e0b0c7a38326abc88d10d6132268dd0bd1fda34661a3925697ab08d41eb925c95174afc17182e91f61291e86392bb20b523de3a987511a32346c31d8d1291c7020410182091e9a3b7c44fc0130075204e16c92848ff3020400783d10c4a0f2c092803f02911fbe0128087810e069a025c08501021d4c3a7804b1ec2429440986350fde493c850872b0cd208dc47188f703ee18bc44f88d10ff208bc19b8343275a411a47bd0a120fe1d34312861711d23eec2a085251b99238e850907f0e9a189430b824d0fe223a47dd854111ed204e04087530ea218a430b83cf077a0994814825511c618c484c848911d2291c0798de10b0a204c67d8d070c763422523cfbb214a0f141de8353208e1d741a182e11b09238e8148255079e0ef413280812142214631486250c2e0f2c1de848911d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec11a80878fe24c2203fc3d7253901f61e783bd04ca1d4c314861707960f1418283510b561224474807d038e385c4288d8925a6428203eca8b1f5a4afc172901c80971d343a780390e0e15bc3848337079e0f2c1de82631ea23dc483492830b560d3c7b28f610f5e0c147aa82e325b209543ea86ad1c3100fe04087530b0a37843f788350ce605da01cc04b0c4a185c059803901e600fc319863500fe0b640fb82fb03e215040ca80870b0a066403e8831106a1bc4395883d17f110c6858851d1f9501f630b86250a821d3484390bb1f860f5c395852500fa373435b867511aa4cdc20141998c2e18942a08753212642f48638fcf106a14943bf81779a924c2c73c40878c2e18942a08f751ed23dc47ae8f450e5614943c8407f807e18d431980b3007203cc025808105620cdc04380270b0a003c03f81ef02ee06543ff8431033215bc4098831906220d4395883da1623f2c28e908e906b1d443a6807d27be2b5431f8e8490631d4c3c8872b211e42c41eb84c910ca23ac41b8403080219c49858d489027421c85d8fc321520f5c39585251025066604083d10c3e0f14221816d012a0662409c6fd268a13222c1c6af1a964c2c73d44318c6a18cc3a98751212642f486388f72166146c3c8877f0d5e3ac20bbc3d10c4a187c30b83c50a7615042d3812502da504c0cc407f81e60204013800f055a18d43a8874f0c4a187c30b83cf07960f1403f81fb0a82074c0ca80bba6de005428486a105ad021e01f86350166012c040874d0c52189430b83cf077a3dd41348f7109223d7439584450b4e3d9429d851b0bbe1fc474b403f879e0ef413280b3007203cc0258081007e18c40438de10b0a02ec16c82ff0d9606540bb84310b061fbc812908307b64a123f7c7ad0ea61d343fc87ef08e20fe49fd86711b511fe67d6851d20591fbe1eb81e90fd21fac446881b107a22c41ff867b0c7618fc6a847ad8ea61d4468145838ea61d3c3a690871f8642a428e8dcd1b8e372c33886f3045d10c68498fcf0862147485941778c6216140408de128024ffc46d924b07ae09543f88fad0a3a100c3c88bf9106e1bc44758865099102ee07986310b0a02046f083cf077a09943a987510e9a189430b86cd05620ab403f850f066e14f42d3844509b211c421881770b0608bc3ca80bb1ba91e5631e863f1b5508be3a9874f210e0f5c201822f106d160e3a7874d1a1a342c3788d0482ef137423882b301e602041e783cb078a0ef49ff83d704aa100c41a88e70f2a05b40bb81091f0910c63a9875111b6424c85e88130efe06b66ea8d07017719046d44087810218a430b8f5109223d7412a844507ae15bc2d38f65010e0b6417f81e91e8a1fa428e8d56810f3d947ae83d70c623da43a8874d0c4a185c366850f0a7a1da447181e4807f0f3c1de8265016600e4079804b01020f4431486250c2e0f2c043830b017600940d3800f035a14ec01f8126835b169c9cc40bb81021d3431486250c2e3dd47a88f7109223d7412a872b088a169c7b280898a76146c6e64087879e0ef413280b3007203cc02587530e9e1d343128617010e022403f85410176177c8478fcb07ae0654858851d1b9a371c6e586710de24c1a0cac5a709b502ee47093ff0fe209541eb8fad0a4a227203fc0f3010201fa044c0810c52189430b8f511ee2124412a85df01121112043c0f30102189430b8f7511b6431c2ef854100ff00943fc81a680730f141de83530166012c3a683cb032a18d4043803903ee0c1c3d68f711eaa1fbc39583431b4500e602580b3078a0ef41a98195010e18d431986250c2e01fc05d80270b0614ec3ff8831007207bc435872b035a1e441a18431208521ae31286170a761d4c3a8908f20ae42c47e583430a3a3944691863d1c9d00e631286170a76177c01c908f21623f2c28e8d9881770f3c1de826901763dc203fc04b01660f141de8353032a021c31a87530c4a185c12687ef004e160c0fd853b0ffe01fc3958673211e415c8588fcb06861474727407f8c661d4c3a783d10c52189430f83cf07960f140e386670cd2116422f8423049640640e28217028a0e240758e3700fd20c655590ba8fdf18a430b84911eaa0d0c68d40878c6a0f2c1de8f7520b6021c0fb87ad060d021e8498635218e160c859851b0c4a185c29d80270c6642f404385df03de1e443ff877f0fdd1ffe076812e8f231d443a6807d1d6e18f46a74087a18e020412687910ce6021c3f7d0c721261d4c31286170a823f3c29282e51c511e4604087530e9e071c1728fcf0cce03b44748437274d06561e283bd06a602cc02587530e9a18a430b83cf04ca06543c8875d0f5a3d442488f5504aa0d0c6c647ad81da02041e8861f078a1eb23c8c04b01660f141de8353079e09940ca87910c6220ac04087530ea21d3c3a686290c4a185c36687ef0072368c6d08d9f1b3a1bc431e86711b3633e46cb85a7092214f40768de080731d4c3a780390ffe1bcc6eb8dd10ce24b7c6dd47ef8e9a1d443c886cd009602cc1e283bd06a60f3c13281950c6220ac04087530e9e189430b82551ea240741a18dff0ce6397c3788e550b4e1fbc29e482b8ea21d3c3a6904f206250041a18da31b42367c3788d9b0b4e42a497588a08f23012c05983c5077a0d4c1e78265032a0f2c18287910176415c1a18da51b2102ee31286170e56) (ReplayFast.packedGroup 6 0xb046c8403f8072029404083d10c52189430b83cf077a02cc3198635092214ec134803f0f22012c12d80290a2a160c23f8441211e177c0f880bb0846046c22d80e68a2b00e40598635007e096c3198791079e0ef405282690c2e18a424887530ea21d3c31283c51b6e36e453a863d0846109c67f82170cd21e3c12542db8e9a1d3c384933d056100fe01c80b30c2e18a405284910c4a18d429d83cf077a09a401f87f10f59046e3148625084e1f5416d811b00a5144623f908685b718a431283e9084508be05580ad148502ce01c80a50ea21d3c3a686290c2e0f3c1e283bd0efe0b6c31880b3092209ac12d85110e121c1c19b83511026059c2c187d50fd608bc53a850f2062413c36682d92589144601c82db04b602941de83cf04d61dfc0598631078a0d4c28880ed0faa1fac05d90bd105634f2288c3c5077a1dfc1a9803904b602941e7826b0c2e18a424880810c3e0b042d88d97088a160a05dc75101750b763a9875119390b6e3bf8039014a1d443a687430c52189430b83cf07960ef429d83050c6e1244135863904b6177c847903920ae42c41eb847f1b6636246de8db90a22145416d82dd0f2a1b7437788dd0e66237c48448138e9e1d341e283bd06a60d442d587068fd702041e783cb0442089c00992ee8fab020431486250846109c00a92ee8f23421c85d851b21511dfe01c86250c2e1e44318825b0faa143c365853d148e1dfc19b822f0fd61ffe23f90248fd7185c3148039014a12440408583088a15bc3f5908721060f6c3b481e50412080c77b889f20091fae23f8038845f00e412d80a5077a0f3c13586170c5212443a987511b6e36e467f863d045d1f5601c879104b602941de83cf04d6185c31484910c621d443a7874d0d9a0b6417f87ad0faa07a43f587e3103623ac45287f70ffe1c24409847f25e6420a409c7530ea21d3c3a68db71b7a36e46dd8d970de6424c85e863b02ed1ffe01c833726611fe630b86290072029424880810e9e1d3422285831b7a36ec6da92610de2430a3f7c3c5077a41a41ab47d58ff240923c8c039014a1d3c3a686290c2e0f3c1de8791211e40e41eb8263092211fc3ca8709069e41a23cac74f0072094c6dd874d1b7a431c379925d266102ee05d87951a1218ec67d47918c4a185c29d8039014a1d4c3a783cf077a098c12d85df05b21f543c888b925a91f5630b86290072029424887ad8ea61d346d98dc70ce237323c8d0250a3640b23bfc081079e0f2c110889f044d161e93587f68b0b1d4c3a783cf078a092c22f86668b0711ec23f907e8a9323ac41b843187ae0ffa178c0f50b59071e3a8874d1c1506b62c3873311122264485419987ae23620bbc3d7267207a2059c7510e9a189430b80b281771d4c3a881ac810f416c1708fce80fb0d149ca404b80961eb4847404b8ffe10c201fc7530e9a27e46d940398e9a1d3c01c87090ea2189430b83cf077a012c318863504ca01f41a790691ea202ec01f82a901de021a01fc6310c6a02ec3a6874f0e120d3c834902520620a5c0bb82d905fe1b2c3fc803e82ef18c42c28635206202046f08835204a1aac3a686ef0ea21d0c31286170d9a23dc287853d071e042c17888171052243439985ed1bd902ee3a6874f0e120d3c834902520621c1c2b7833701021d4c3a886290c2e169407b8489205237842c28477106a336402e407d879e0ef4025863504ca1d343a780390e120cdc38380810ea218a43128617078a0d442d585a9091201f447480b38eba021e29e86cc80fb493c7ae8f6108ee1522025c74d0e9e00e4383856f0e120cdc3a886250c3e185c025863300fa0d3c05987d50a7602ec15482a701de1a8c2858177010e071c8418fb721163e3c28f8198838f189430b853b0c3e16bc3a9874f0ffe4b7c01380810ea2031c0f78791038e19c470a86af1d25071e3a987511d621abc7144087a10e42a404387ee833313ac3688ea482ef189430f850b07a20f2c0a286170a76423c8588fa11f964304275851d19a6387c0868b748177189430b87d50a76009c31987510b0a06640e384710efe02ec0fb81ef106a23dc3598582817702ec17d81f102ee1ffc3d6d0830a3e3eda0bbc8350f5a19cc0bb47ff8a3614947df41778ea605da05dc081001e1d443a786250c3e0f3c1e583c5055a07ec0e980ba8eff1d343a786330e0e15bc84393092151071e31985850e9a1d3c38487070ade0cdc3a987510efe09340fb81ef038e1fbe84390a907ae146c11a939f099106663a6874f0e121c1c1a787d50c2e187c2d7875325be1d343a78709211e0f5c19b81988fab1d343a787090e0e0cdc31486170b4a493c244819983321dfa3d7d09927fa01723bfc027116d0666126926881671d343a787070ade3dc47ae83d701663d842d28d7f1ec902ce1eb874d0e9e1c1c2b7929c80fb012c319874d0e9e00e4383856f0e120cdc04087530ea218a43128617078a0ef41a885ab02ce16a4244853b00fa009c2c28d7d018e1d740f780b30332071e47b88350d661abc75886711d250666843904f21523f0c28d82e525b102ce85092d3211e42c47e5807f8a3a37b203ec6250c2e14ec31484890ea21d347b88f5d1eaa3d847b284770a363a4c74b86af25b1012e01c804b0e9a1d3c38487070ade0cdc040807d069e41a481c902507ae01fc81485a5205a146c2648869115e)) (q (ReplayFast.packedGroup 6 0x20a43e3479b9132211a3ccc8990fa1000640d80008f27206c407479190361e923c5c81b0f391df640d877c8f0f22343dd4783911a1e6a3c0c88d0f051dee446877a8ef322ec42d4767917620023b2c8df10f91d8e46f88728ebf237c421475d91be20523a9c8f910ad1d3e4828884872f22bc1cb474d915e23123a1c8af0f711d0645787988e7f23443c0455991d6156239ec8eb114d1cee47587788e4f239c460462f914618ba307c89b0c1d1c2e44a860e8ddb224c30746eb9122183a374c88f0c1d15664418558876720941d946e790460eca1cbc819072d00063b38000835b1d1c2f186f10b7206b2262c3db098913261ed84c8835f06dc0d741b1836e06c206ec1bd01b9100e1eb8402836706dc0d946db894a1c2a049c0930ebd14862fa85208db31d3436c44198e9e1062351c75126c51a1e0e186da88a3070c22840838032020a021c1c1008518de00d83f4808f06f402346298e961d92312c56326fd187e259937881d7070c07540e583860392071c1c301c503a60e180e881cf070c0734193837e064a0cbc1bf032d185e3a98686829307040a441438382050a0a2c1c10289177e3a886ec8b0b1d343a045838ea21baa291c7510dd114563a886e68a231d3439f44938e9a1cf2246c74d0e75116e3a7872687ff070c29141ed838207b21e7c37d12050f2e10883b310420f1646f87ec877b0a84133823285bb0ecc3079369104d0b6e40e83b285830ecc414882684db0a8411a8267a6b2202a0f9c62f114622343b183d90001071e1ec9280835718bc92c88ac828f124c30a848c8243099c1dc826c8237097c23f8784810f066c641408587ae051a040c015084d012e93783fe807f22343c3403d8a4a100a01cc085007e02043a9874f009607cc01e80f5001e00e40e886688073185c3148039014a012c2488085010200fc01e877f03e603d400786330ea61d3c30f83cf079608a400a801108de199a01ec3c5077a00f409083530c2e18a401c80a50096124404281ef0582346c6c8404b807a02140fe803f0072029404086290c2e0f3c1e283bd04c604841a9804b0c72046c3ae849104b6021c2c187ff0efe1e440f240878e9e1d346cb8dbd1b76362437980872079065607a81948237021401f80f10fd502ce65380a9150d00f6042803f01021d4c3a783cf07960f1407b803d0c6607cc0f8800f055a074c7798228807b00fc01c80a5010218a430b8491007a160c3ff844508b61dfc3f782db05b21eb201ec03904b6185c31480a509220ef41e7826b007e03dc0428081079600f43bf811b016618e43f98a7482371d3c3a6834f0e1100f63a787530cd200fc07b83c5077a00e412d811b06ae0abc30b8629014a1244042803d0c7202cc0e78584823700fc3a7874d0e121c1c941845b038d00f601c80a5077a0f3c135803f01ee021404083cb0442089c95081cf03a2498400790b7007a29d2068ccd1014e2afa05dcccf014e2aea042c039014a18a430b83cf078a0ef40428633092209a40d5812106a6046c06886250176144453190bc81a306ac1e783bd007202940428269007e002c06841ab810a185c3148039014a1244319803f0e9e1d3407b862503561c24383845b066e15bc2c182dd04b61eba0d5c085007e03dc31283cf077a00e405282690c2e18a424886350c661d3408d80bb0a2242ec85e872b1b79046e12d8038810b046c042804b024300fc3a7874d078a0ef438487070b520d42025c03904b6185c31480a509220f3c1de8263007e02043a7874d07960f141a9804b0efe160c6de8dbb1b2e06ac3798631218e0c142ef404b878a0ef41a9803904b6185c31480a509220f3c131804a810b046c01f8039014a02043a7874d0c52185c24880850efe02cc2d487068167185c3148039014a12443a683cf077a098c12d85831b7a1d3c6dd81ab0c6202cc09041ab8f2640c2090d0a11aca431a059c6170c5200e405284910ea236e401f874f0e860f2c1de86ab0bbe1454059830b0c6e36cc08582a302421a8c3fc92611b062c94265878b01fe36c2042c03904b6185c31480a5092200fc07b83cf077a098c3a7874d078a021422d81ab06ae18c415882d90f5a36f46dd8d970c6e1bcc86347ad8072096c3ff81e90f231f8c47587f70f2211fc84947918f1e0d1c23f8fe08f1f096c11a46378e9e1d346de8dbb1b2e02cc379903d0332424a042c03904b600fc3a7874d0b06021438487072506071e19b856f00ba40a208dc3cf077a00e405282630f1e096c05d8639007e02043148617092218dc08d8583088a1dfc0e387908f1f00fc1e783bd0072029413180810c52185c3d6849104b61e3c08d47ad8c720f3c1de8039014a098c12d81aa81a303c406846258c66020431486250846109c011930c8f2b1b4435a42dd8ea60b743ca86410c7a39aa3cac7530ea23a6431f8e6c8f2700e42c1924f007e4a0c3a8874d0c6e421c85e90990de210d442688eb106e1f8c20192d50a1e0b6436641ab8c2e18a401c80a5092200fc07b87510e9a18dc3c880bb0a223fb43c9819b03563f0a3c8c6170c5200e405284910c4a108c3ea87910236320c7f6819b1f851e4601c92cb0b051e3e2c1877f8b4e11122efcd890a2b1d443a68dbd0d5e36e222dc03f0e9e1d342d2870687a322bc477411b8ea61d4467f8db90c7a36da059c7510e9a36f43568db88097) (q (ReplayFast.packedGroup 6 0x3d060e181c100463d027a4cf211c8e3c527a2cfd302f23e0a7a0c0131e81391e0e08e469e83085c029486387ca218c2634f3d8a3a4c4a79bc35302d53cce0e181c116de28440548b009e5f006c1bd865f08320fda78dc4af0512185a78bc6150c3a23bc9d785ae9e2719b433484b50c2d3c3e2ad8f078bf20d6a781c5a508853bfe1ec929e9df70b2c1554ef785c23612779c06708853b9e36088dc9dc71b0c46e4edf8abe160a76dc0f10a72135a3d2c3330f493b062e3825126921c741a3818c9d631dc438e4ea58bf60e8436484929bf311642204d118ada0cd40a44a579a2201c403a8a569a232f1c0398a24975f0a540754b0d8ada0512545c64b0c2d18b62b685de825b2c3468880fd175d04a6094800b025916762d28443001a136206ac46b01a913b62e585d109b10286050809d051a03a201cc0391515064601c819087a700e42ce434980720d221dfc03909d906a601c81a886b700e4316435980720f4a16ac359076a0d6a169c2d5077e0b4a6d1c06906a1161e2c38430989b09546d14bf7989a339a59fcdf9167e03f45fb4e9f9b42368c3788d9a9d3b1a5c26392e9118d3a669dc83e29d230f549404e898be20e549c24e878576211a5cbcba3021a2bb2570cb97021e2b82413c2d90a1e209a614cc29198a05347214e8581ea16a40b64bc99ad22f240a68c729c9339245e44c77972631dc0a88c6e9d07132c2d74e7b8152029c4514e71831a011c736c76f0f85397e10481e49cbb006c0ec4e51868e08d2529cc631a7202a45294e4f85c20a72626ce59029a3132725c34304d939260a78c729c8f0bec09241ab8356333271ec40507c538de3ef83e29c57007c9c94e2980d2169c221403f807e02c270cc6f1196d382e12d88a29c0b0b440ee4e0186d60b726ffc1b906d201d49b24de9840607926f0c2bd0395375623881989b23364414f4dc98406072499681e49b8f0f6494948a391464eaa42dc85b08051f963f282349b6f097c0f24dafa6020f8a6d5c25503c9369612886ea8fc71f8c3fe42cf859e0ae46f44d9f888e137440c4d9984aa07a26cacd9b0de637426c9c3430779364696b84c69b1b4b043eb4d85a4da079a6c1d3ab0a9315244264d7f84aa496a6bec2a303b9359607983529aaf018c22f84409aa30ca42c14d4b837a1c2c376876f06c603741d681409a7b17541b981969a47019c0074d1b80360fca028c05106620522684c5a901ea1362322c6d10c89341e15782ad066e0b6492b4d05818e02fc681c28701d533e623b93aa99bb4cd441c4cd986460c1a667c13100b132ce1a092ba994f17f42444c9d9f863f041e9473f8e7e498a5fcc0ab01b92f5617481e696ab16a407a84da95ab20741194abf87820f1c1684abb85ca0a82555d2b90e86055a545c37705060f4a53acf2f1e5a0f4a531cfe91fce0f4a46dc23711b60762349c6d10d25291e94a87f693f314ec09349058ace0512481c40d21ed23e642784328d0f12dc34348218ffa203441048f7802e49c2451c8a310a523be07b82b091d74c8c458489988422262473c2e52511028e97e83e4813f028c002809e91c70f64470c56f2525237e387870907421b6246ec3290a45234e07b82ae876f0f8446981c8861b4cd43ec426784ce0a7a184c30d076e0c2246dc1fd2681236620583e091ab14041fa48d18412079a462c50107ed2306422870a916f22dc26c459d8b22167431648bb8a0222e626b88b7800e0fda414c829099122be3e993aa832305b40df81910c5922b6291865c914f13ac26248318b0220c201fc03f0ff9229626e84c691474c8c11848a186420b7244fc2010391227612d82309137096c92d4899802a0fd244ac4770805224e23b83fc9123094c17481e8911f1e641d9488da51a10d2445c56f0991222697b8230910b101426e83f49107104487a487d8da21a5240ac8150c5d21ce23c93ab251a100a435c3f307ee1014434c4dd0802216e98284c490af04cc08b87a32571211e93f880d05390d261a4884690a30aec14e4847869a0f4a1c0c5db07020e22234c46907ed210e065807a907b11e46f64837881a100241ac20d039120c621a934f0fd520ae2c087eb10534d3c21947eda4c64bfc93392b70466073413bc3370fd9083e13b820e904f13ac15d93e709891ffe27487fe904b032c931873f00f5208e03092d090430d0414f82330566207611b81dc90370cdc11a481980360fda40bc3db0001205697484c49027006c0ee480fa51a4eaa405c06501da49ea400c75924d610023ffc4c50ff3218c1f247f387b649da3f8c0ef05611fbe23884348fdb0acc15747eb8b0213223f1d29908691f5623c84028fa331ac385476987b61da228bc1b90a2d05860dc81608ec3129c3b0404f8376013a0c2c5bb03091efe0dc87be8eb71d1c3ad47c78b7650323bac1b90ee91eee9c093728eff01a43bf476b8aa21daa3dcc3d926ad0c5e3a383168f5f1d2ca0247ad8372418a3a8c75127151e963a8936087cb0f541f246df8e921b7a36ec7490db906360dc818c831706e40c54189837206220c7c1b9031d1cce3a2873287c70f541f143e187aa0f821fec3d707f910061eb840081bf06f406f40db837a036a340c74b0d0105060dd8140827b06ec09e413f837604fa38dc7470e351c7e3a3871e8e331d1c38c471d8e8e1c72217c3d9085d10d61ec84348f3b) (ReplayFast.packedGroup 6 0x70457d81bf15ca24fc0e9816d16c6053c3bbcfd117b62e6a0e9c82d038206fc572893f03a61ddc5edc1011b5d1dde1e483c3079a070459a82cd05461ddc7d48ee526de0f241e183cd077607045898a8d841a080464e86331f551dde0e08b4315f624fc0898b6125fe1ddc95b8a8d17363bac36b8ffb04120ba4805863120252e6e97f92b7038606fc84e81cd088e2c8e11b809e951b00dc0e58eea8daf189c30c86d6905b070449f8ef120024bfc3bb80370402083410bd01f0c6641aa0e9c1c1037e2b941e483c3024e049406b8b5f02023fa459a4171803a004400b8755000e000c00281c102e2074c7788133005e3ecc093812505b220b47238217056e40fa416c50f203e021482f42178382049416c83c90786391c81f82cd136a211a0e9c0050006001c00e8017002205c41ea81c3037e000497f909d10664adc22383e3013e03fc11b81cc82e30f240e181bf079a07047758133005e3ea4092817117362ecc10f81eb017a074c5ed417183823bac0998fa9024a00bc1e481c3079a03ec0b88d0f1926087c0f580bd1b02074e0538f4a82e3070409283c9037e0f0c1e682cd1c8e0a8c10f816b1a42317c0a68fd0803b1d541e481c3037e0f0c1e683bb1e4a2c8c00e8a3b17363cc462f8f1101f63a6464981d31e3d007659187551e4a0f541e481c3037e0f0c1e683bb1e2200744168a2517de3cc476c80131fda4bfa00ecf1116461d5479281c3037e00745128a8d042e03f407d8a8314f20a8c7918ff51c6e203200ecf1116461d5479283c907860f341dd81711e623d24790801d1fe22fbc16c8ed903c6004c3f08fed9ff23c7a7a4cb231e623c443aa8f250792070c1e183cd077607047a48ed91e82016c78f8e991fda07ac7f84f4983be3c4459187551e4a0f545f78217256a001c00181331fea3d247914ff9a5164adc1f180ff03953fd607d829a9e63070c0e081fd005e016c76c4b23838606fc0e08a0915ca2bec00e821702e22d0c0fb8b22905b001c00281bf066e05340b58f188e770e545b44217803a001c00186270c32070c0e082d9024a3c5410b81fd00b63b6431a8f390a823ca42928a43005e2d8210bc003000e070416c81251e2a3cc400e87551e4a3fd410b81d31db23c440998037166a1cec080882c9feb000c00381c105b2049478a87551e4a0f541e483c3079a0eec78f8f111d322bec808811316c2035c5af810124f13a6607e80fb1d313cc60e08c5f021a2c4a00ec01d1e2105c600180050386401200ec1c303823fe402d8ed91e421d541e483bb003a3ff48048ff51626082479881711fea40447fc81c30382016c76c8f210eaa00747fe90091e4a001c00183c90776049c06b8b5f09de13a40808f351e5a2cd476d900c81af189c31080d6a023070457d8007000a06fc0b68b63029e3c627facff90386070402d8ed91e421d5400e8ffd2012001c00180fd01f604cc78a81270a1e40440178ff4a023189c1e481c30c420eec54f8a790a12143429c900d85960c12804c1c30382344c5a1802f15053ff63aa8f25000e000c313862103820b640928f1505c204cc79182ad0596143479a84ef16bd3fe6790800700060f241e681c11e223fe416c81251e2a0b841748f231e720ab40e9863104413fe60fe8003000a070c0e08ff914122bec7fe9005849a029c05e8f0c9ffb1d5479283c907860f341dd8ffd1db2004c78f81e30fd21f843ef92b707c604040e54ffd806e4e6c0f14ff983fa1d54792800700060f241e183cd0776070407e80fb1d323c7c0098ed902663c54093850f1feb02147944bef805a1d5479283c9038606fc1e681c1144a2b940178bb31fda09347f882d903d6087c79081d303c63c445f787e901fe38da7f8c1c1037e2b945cd8007000604945fe810d1e293fb60df8b9b038628940018005017a3fb23aac007000600141e481c3037e0f340e0801b002a00647888ed90eaa28945cd8ae5026600bc78a8bb3024a087c0f581a71fdb3fd45ed4755802a006476c83bb079a0f241e1801b1e3e1d540fe82011fda3c823aac01500323b64788801b000e000c00283c903860f0c1e681c10eaa04cc07d8f15024a3fc41668a791926343c10f81eb034e36047fac0a71e193fc600180070382006478a812505b2005400d83c9079a391c7a4821f131236123aac01500323b640e0893f0ea93fb600c83bb079a0f241e1801b1e3e077c00380031fda08343198f309fdb3c441e483c303822c4c09980fb1e920b346874fe985460b327f2c41108163bd205cc4b101713f861ea927e9d07005c12381dc818b17242f98e828187030c00480c484c309841a84fdd8b9e0e227ecd13f0336463a521ca43021a28427eac05900a6157425d835a9f9f11fc20584309f970c842ab813f1f8f507c06e4fc3814e0e440d94fbf864a0a140f582269f7700840974fb787aa0f649114245848a09041ac4fb1874217ec7d6c6c90b093e861bd84189f3b147426240b9850e02e40734f998bee1c142494f958ad2159431b4f8f873a124a7c5c01b07ee110c68d85630bea1724256835a9ebb17cc7ae4f7d8bb20e22416c82d07c53de62ea83889eeb12e430b4f718ba20d6a2fec5fd0a213db63be88329ed304cc01b40518ad601427b2c5a509b53d863828ea49ebb15741df4f5988f610d27aac37302ca4e1a7a8c28b06e20d627a6cfa91dca)))) (q (q (ReplayFast.packedGroup 6 0x70c50981bf145a05bc8298a80956708dc0df816f1fee0f240e183c3079a0eec54b8ab31fa208ec78c809f08be3f8c2bf8a631ef641fc7eb82cd06860adc53b507f81ee234c20c84d895670f0c31081bf02de3fdc0e18a9708b608dc54c8f1920fe2acc03a808d0dee288a559ca8f0dee2aca83fc1bf02de203c7f18459037e05bc7ed8f7b03862a5c3138621038241fc284869f11a63f5c1a18a07144603ec53b507f87aa06fc0b783c903860f0c1e683bb1dee298c2748a910dee2b2277bc4d309b2001c07880f703b23e9436b8fd703fa3bdc7e9480f837e05bc1e483c30c5618841e683bb085615fc2378a6300361404269850f101e3f7a54cc3c3037e05bc7fb83c903860f341dd809f1d06005c22f841901363f8c006857f09b2298a54bca970dea1bc454c4a97952e1bdc56b50778596142a736ce6d01bd41c603381c3049a02f401382551fa541b610e81d8a0d3093405e4e0b88f6382a831c3c907860b4270cce190dea1bcc6744e199c3232c2672c24d038611c4672505b81863d1a82bc0fd1ef533960618ce4a0a703ec7bd4ce581563d1a0d2c1a509520a0416e83b302fa06040229407008e066c09e41a585020692027c2810aae0c841b6804f034b06940d1819f07660114a038ce4809f0db42e384a90502155c19082dd0c1e06840ce9321008e05e4027504b996206fc1ca838d023a1af470146eda80e01142aa86ec91bb189c18e831918ca326c34e87a48e63189c1e4890d12021ccc35585230d121a6482546bb8c320eec35d8584880f06fc0a686bd023a070c52284a906c2189c0da840711ba2c0c673870d0d12431438d88ff0e62225a35ec61907761af42c2504f879a0eec132504b8e36339a376c031094e05040bc80de8d9303dc15886c9063514ae37687650a55339602381790279312e625814d19c92c0e0a685c719cd2bbe0df81c1160605345775047821a0c5444781b2a08706fc37b86f317ed32ce12a8cb2a07b0ac415783a106460c2a453c51b114d203e23b83f507ee1014223880f112540e631a85849fb33f648bf503587b60f54883503187b60f54918502d87ae102c4005029865a40962b38148a043096c33d501d8b9e065a04cc0991ef94056197869d0bbd141614680ea8a07140c282835aa0231164221500d86ee0b32802c37f0506092a01fc03f04693ff622184ab08893fe622b8e289fe31c8438742c788b60dd416388d29fdb1cf43eb4fe9895e185a797c66b1e5e19b27cbc3d91f0311ec94f4f4990a610d2787c2cb0d4d11a600c84689d9712ac27684db1e1e1362758c4e9098d3a6600892749c6f37e42fa84429b030f6c9734d0f81e64e82649c00701392fbe13280bc97b7070c0df801701392f0e0df81c1163603f45e14b9b8c6642125b4c2cb03b52d460e183cd0776030c05f802704c92cd628f92d8964714ec0944aa783822bf40888cc8951b009c05f4a798a3614747e4482d838200a4076830102491ef60e1932e89cf139c84047ad9dfa103c853477783ca4c4421847558c4e070c31581c100a6016c00a84228e773d8c2d38f468bfb101402a44e78b4e3f7a26fc201076d0e9e206801c83a70adc14f41c99dca08047d441af85c2408a0c4c1c3037e02f40618003086e02720b8c18b035e4fbc3de40d78382002403081271f49007631381c3037e18840e080050006001c3aa801d002e00440b88a25141228ec0c480fd01f62a7c53c850d0d3a1a7c3448aa715520c842ab836d0b8e072406b816d1546053c0c68fdb1dd23f443e08e9926ce083436f41c9838628ec0e08a09037e28941e483c3079a0eec0938aa1021e3ea47728fb3151a3a620c4c3c9003a0f0c1dd83cd002e3e040088ee10eaa3e240e982011f0a08343198f9682e3007400881711dc2062401783c30792005c1e683bb1f021d540e48f8883a70f0c1e483cd07763e040e4c3d5038606fc97f909d256e111c59181c883131d540b881bf03822b940e985c1003a05c43aa8f890312052c0e08afb037e2b940a7814d16a20e9c5b1801709ce17f438184df16ce23fc3b687ac8bfb07040df8ae515f606240a5814d16a20f0c1dd835689cf0f241e1862103821a2427382d71f262cd42d2869108b62d9a1d3c1c116c606fc57286190c4216cc377870316ce1eb41b68eb0831307040df8ae502e21d540e985c10311074e7c483d51b5d06260df8007000a00740b88f7b02da074c2d4801707920f0c31081c103121a2416b845b166a1a445b3418982e207040df8ae503121f0c3b787c10ec61ef49f781d3097e3dec57d87551f120f54003800509e6180430385fd03620e9c06d45fd837e05b42d38f910ade070457d80a9253d074e0028007037e05c47bd816b02da070457287551f12189c30c86211f2614245af85c109ce06243b688ff09be074c2d644df8dde1c0c5b3836d0e35074e0b881c1037e2b943aa801d0c4e18842848b5f0b8206249a48f931f12137c00280071ef605ac19b816d0ade2bec76580111dc206d42d58fa303a6029c06987e50be21baa0e9c1bf000e00140b88f7b02da16ac0b581c115f6000c30c81c307763cfc05f85fd0a221cea0b8c01d0eaa05c40e945fd83822bec1dd87bd27de06c42f88b690e0a17f20e9c1c115f606fc572893f0022005c0038005105a074c0b58b51029a1dda0e9c0050006001c00b8011105a) (q (ReplayFast.packedGroup 6 0x396413a82550e2e411c7e982fd1c05028e0df816f1fee0f0c31083cd07760aac20c808908b6062c14d81ab0dee09a439580a501463fca0d5c33b067e06fc0b78fef0c4e0f240e082cf1fe6148c1e586f50e2a38644f98b891d7a155c1268ecf036a0f341dd8269035602942f7849d27ed0f2e0df816f1fe6070475f8b8f1d8a1b4419083cd077609940e08b8f1d9e06d40ef876711de07ac6ac802f04fa0f2a167c635209d0ad60e08b89037e05bc1588e2f01de04347d2429b8556093420482b483170aac0df816f1fee062c0df816f1fae0d0c126829b056b2754934429b837e05bc3958ff2831706fc0b78ff71fae0d0c15580891fde0f0c310845b083209341e683bb03821aac1348265014a077c33e82cf0bc61bc43978c1316ae32d40d885bb046a1f2c3e687fb26921d7495586b705363fd415a818a8d6f043418a82ee859f3fbc7678627036a06fc1e681c1196e30545ac8e650bca16ec38b82cf1e823ba401780311a4e38fc0f582191eea1e947038e611cc60e3435b42cf9fae3fbc1e483c3059e3f4233ec2ab0146396a176c2bb1ef50aae30c83bb0a21028e35581bf02de3fdc1e18621079a0eec0e087290112116c051833f06861bcc7eb8b8719ce17c40d887cd0eba09940ef82fd1c5a0c5417640a3837e05bc7f7862707920f0c31083cd077607046588c1116a639641ca85f10b8e1c5c0d887cb2692062c07d80fd1bce393413282d103a6142a044c089083206fc0b78ff70146093415540a38c3218ac05180a50f56096c2488db481471a240518517838606fc0b78f4701860cfc2bc8c891ba6145c3b785f10f9e06c22bcc6190c5641c42444517837e05bc0e18f470186189c30c862b079a1bcc3958ff30c6a18c47e98feb0c2e3f7c24482551b9e019c8088be51ba2011c2218fdb084601bc332840b1ae10aae0df816f1fee1064344808901460cec19f8571055615cc05285170bfe17c42f78c4f1d7639c4037823111d619f22b9c3cd077609a2155c1bf02de3fdc1558ce88a2f145c2b8c62b079a0eec30b863304c9145e0df816f1d9e06d41e683bb038210245c48ebb0502411c71781f704c910260df816f1fee0aae1e683bb0e56099431a8ff281470f241e681c119622d4c72d85f1072a028c72a8281095205cc0d887cf0ede31ac06e8681005a00bc33986391a4a366c0f7822682e732c41e683bb014a029c1348d9a814706fc60881731ad619843318e591c86171c1b68071014505ce0df8c1102de284c1b4806f0cbe39642e380a38e3e1dc40c64089883206fc0b78ff701463f5c2b9808902e6178c37884090a2e3f4c1e683bb04ca09541554517837e05bc7e984191fee186431583cd0776099412a872f1b3a31fc6d08bd9095219c46cb8489092202940338517088601bc3328d5a881306fc0b78ff707920f0c1e683bb0b7615c4609907f14c50aae6d086610cbe284c6ad41739fa60f341dd8265189902260df816f0ae63f4c0518fd71fee106476786270c320f241e183cd07760cfc19d86f70dea1fcc53185710af20994204825502e618c47f980891fbd05ce0e08b2f0c4e0f240e181b50c560f3430b8dd902e612a42be8ddb0d36160c36082aa8fe706fc0b78ff70dea1bdc2b980a31fae0f0c83f84099fa60f341dd8265081115ce0df816f01463f5c7fb84190ae60cfc19d86f703a61d9e76786270c320f240da83c30c560f341dd81c114c615c42bc86350c663fcc2c186171fbe14ec28d8eb51d6e2e1435bc281095215f62ab88a08ae706fc0b786270c320f241e183cd0776074c53186351fe63f7c29d872b0a36394a0e9c0f711de136c17d86d682e31cac35b40a3837e05bc7fb84190146074c1a182330ff64aac93383cd077615cc2be81710c6a09947e982551342498a0b8cfeb0c4e18ac7f981711e823f7c2138ee90e56103c71f41719fe62aec14b83c9037e0eec0e08fd3060a0b8c5a08c9f1c0e0a6c5fd8ff50bca0e541b285bb02e115f631886331fe63f4c12a857c8ae701b41e183cd0496266c93141d3868606fc0b78f190ae6091c0e98fd08d3f018c22f844283a70d0c11987fb2556074c7bd45739e32070c0df8d6d178a31bc04f85f1072a16ec223845f1fc61ee473d849d0a2d028e0df816f1fee0d0c14b841907920f0c0e0823704f2284c223869f1e32117c2358fe31fb615cc7bd87f306d206343e18767047e071415b82cd16660a7c07e80a28fe706fc0b78f7b052e3fdc1e483c3182a1bc46098a991fa20b3415b8bec8d3f06fc0b78a1304f208dc76781b5038201b411d823d00de3f444ae8ae3182a2e642f883950de2304c4078fe30fe63bdc34f8bed03ba0c6400982db1dd24fbc06581b0942708dc0e181bf013e3c640398a0780de302a3f9c3bb07860f241e68a630c4e06fc310845f08b23c647ed806f0a123dec2748c0c88330f0c31081bf02de3fdc0e18a13152e2acc31383c9079a0eec20c87f31fae41fc1578a63001a15fc7bd8fe3088640443328fdb0a1213a452e47f3838606fc0b781c10686281c511905314ed10661e181bf02de3fdc0e18a13152e070420c87f31fae0d0c5038a2320ae2a423f9c2b3078618840df816f1fee070c5098a9708b62acc1e483cd077641fc1658a630fe63f42509c1bf02de3fdc0e183c3038228b45098a9515a21bcc5678a810832415c5614a818382) (ReplayFast.packedGroup 6 0xe441c68fcb1b36035c016802f0062349471d86531f7d011e65880890c3206fc31583cd0776011c1ca811d0c2e05ce3188584808f07045a9815d0356155c027804702f6070c54a81b50c560f340b986390c2d05fe2e3871e82e71d243ad86df1cb2239433082c104f235aa0aec04f008e05ec0e18a9503822d4c0448627079206d4825815d1dae177c31c82991caa1d4432a8d2500b600bc782415d8112412c027804702f6070c54a81c116a632c40da81bf1fe20aac08e874502ba395414081a50582180c2a889011c9a1c7c34c8e5882bb06fc0448ff1055615e408e404f808e05ec0e18a9503822d4c6588089036a06fc1d7831506420c6406b81ab1bce1af408e85f1009e1a6c34e84191c9a171c2a880fd0e3e1efc47f806f00e2225c6b58c290952198c72a404f83822d4c19081ab062a035c3138ee6808f07045a986270d12011c18a832101ae3b9c0d5404787861884344804f1cb2116c0e08b530c4e18641e483bb008e03f407d8e4d1bce142c16880f711de136c7d68710808f070c54a80471ad609e40bd81c116a602240da815d0c12180c2ab80e103561db482583b282bb070c54a80471ad601bc13c81c116a6022431381bf0c561d8471d815d0c0a17142e0942118523934016802f07ce3494329842882bb070c54a81c116a6011c6b587611c7601bc13c868902f632c40448627036a038496687c10eda00bc1b18d25027a1e940ce81ab0e920eca027c04f03561a2c726868d1bce07045a9832102ba070c54a80471ad601bc13c868902f6022431383c90786188416b850d038a0f9c11f8e3b0dda200a027c68903862a540238d6b04f2013c72a874702f607045a980890c4e0f240da85df20961d4432a8d251c760c7437683b282bb1a240e18a95008e35ac13c804f1caa01bc0e08b530c4e0f240df8e43013e05740d585df0ea219547988d2482bb070c54a84a3008e35ac03782790d12189c1e483c30c421a343458de71c9a0b5c28681c507ba1152023c68903862a5431383c90786011c20c815d04fa0a046928e550ea206ac34693cb1bcd057602384190b8e070c54a8cb10c3218ac0278e550cc6390c251807102ba1dbc3bc80db08a60294054817e82bb070c54a80470832013c72a86631c8601c40bd81c116a6189c1e483c30c5618841e687c302ba3e9c07e8de705ae39340ea850d15160fca027c5c70e8e05ec0e18a9503822d4c65880890c4e0f240da81bf009e12a40d585df209618e431488bd117e31ac02282c10d6e0c5469280d70f4a1af471d811d0aaa17c4385404782f6070c54a81c116a60f0c31086610cca116c72a8e43050212a403885c5008e1f0c0c780fd1c9a05cc07d8de682e71884313850b03862a540e08b5307920f0c16b82d1039e3494388851703a603dc01786c902e606ac81e810b1f95011e0e18a9509521864315876f0ef2011c22980a508f605fe215848f1c8905ee04483a907560da40bf836502f60db46b58de71cb2198472a86f503862a5425481c116a6189c06f9421008a15442ab88bd1c9a06ac340863920291bd66b58de703862a540e08b5307920f34016802f0062349471d81cf0ca608a214cc28109520a622dcc5b90e311bc625487d10c5119f60df8c49029a338a2f1c1bf011218641dd8493023a189c1e4858315de070c0e086570caa016c33e85e3005e00d4551467d837e2eec0a68c648af315e433e46b7805e0c7406f817f058119f631383c90b06070c54a81c116a6195c32a8d2500b600bc2f1cf0b0e563c222bcc62b079a1b8430b41ab811206ac72b45178792189c1e182d106363b8c4774419811206fc5fb433fa58e4bc497f41ab837e312a06bc089037e380c64f814f17f502260df816f03563c6404485790e1e106438987110d3e3f8c7f8867d07760f0c1e483cd14c60f647f786c50bc6035c7e886b71fae0ae419f851681af070c0df8247002e026c7ef851d01ad178e1ec85e28d6f0f241e182d7055d19f61ec84db0a1e178e7ef926f112915e60448619077616143884517a5fe1c9c34b4419838606fc00680070136199404e44098382000c00381268797189c310850a867f13ac7bd41ab8356022438882cf8c320eec81c41ab835606fc0b78fd301123fc47f781c3079a0eec1678fdb07aa0cfc13282550c5e1f7c1e583e500e601d450f43cb89de3dea19fc1bf02de0b3c7ed83d5067735fc7e942cf8c3218ac808845900ce0ad6248843e835706fc0b78fe3035622bc0df816f1fc6070c1e683bb08e2099423d905a8537093406141ab837e05bc7f18fd3088e112c7ed81ab056a0a6c23b8fde856b08dc11d866b1fa2006c0ec86591a350a6e22382a51dd23f4c03683c9038606fc1e183cd05363f44125821f04022eac0388a488537346c2028fdf086220e4933829a83570f6440f9323035608dc14dc255046106ae223862b079a185c335418b838606fc530807117a1028e0e18ccb1572029c6da4089814606fc0b78ff70c320f0c31083bb0a221064044845b031606ac74f86f71d3e1bd46ee41ab8386096c7a385790185062e0df816f03163fcc3958dd319ca096c77f8f4720e23f8a0c5c1bf02de3fbc0c58fd706863a7c672825b1c8a15e47a3418b837e05bc0c58dd319d2095415a82fd1fa5062e0c5825b1b29062e0df816f0e5a1cbc76781b50382145c74f8cb116a6))) (q (ReplayFast.packedGroup 6 0x1a45814a7780d229da2aac0290aa904760de811c950f032c5434cc58c6247f21b8c37106a132fe3908706996f1c843504cb5886e19aa472c51b11c932c61dc835099531a9c35082b30d9e0a749f586b4993f1c84336454f83b607740fe82370a9e0792084c2b302111b8637086a0975f4aac1e8829f175e1bea59ac2e516691be639586f89937111c3364c9985960772648c5fb0919323e3908ff10e123c4c644c3b90db131de39587e49117222c37e4c6f8ade4b82632c23b17872f0c6b04c4f8e0619b25e8c72117a23fc23fcc4e908821114223856f0ff1313639086a69897066c12f8c7c989349b496a47f98ff23ac2614c5af008d305610c81d89827066c0ad4c11889608ec3e44c0b8e2619b235bc3bb0c420f0c1aa86b697f70d0c14f4bf7a38203c48c641198336046495c4af985b204a23d1c19b15f24ae208cc7a302312a061a08a8097cb04cc159810697b3494c6cc48db84aa236c6bf4bd18e0e2f161ce858497770cbc76f4baf8e260acc3534b8986820b845acc25524ad205e15d920e870f13a41c38817106518be1ea862e96af11c433d4b53866e0a825a0c2e1108d2cee17092ac966301c45f9446d88ca11b2597c133020d2c3607a91f6952f2a5c15047f38fe60f92581c5ab08852be63a1815a873f0e7c13147eba5ca1faa577c4790baa3d22446c479111a1f5256ac2bb0eb51fae28e87ea8f9f0f5c93787ce95a313bc9814acf849a069a561c23b271d2ae615e833e900b4bc44024ab38f62240254cc2111a3e22fa54bc15b0f0e20323bcc2bb0ef12a5615d8e4e82370f5c08d4a8b88fe2a0612d819b007d29de2d5844494c70804522cd8d039528b60fe8cce94470f5c93f4a13a3ea0d0490d499b8ade364247cc341046523ae09880c900a9239600680010dbf20fc43686de91bb102c87e48a980aa014c20281fd076d228698284c8912b0aec083488b8f2623ca438c561028520be2c092e6903f184430e8488901f04cc20883871eda00da401c51d08051fce47c882e8fbf16043e8c00110da130a3e7c51d08011f2e1ac937b0c4e14f2236c46d06b51f0e1ab82b08f830cbc2ef409b837e070c04d47bf840645223d5d3eb0f291ea61cc83588f4b10146d7477d8e060dd422d477986820a7a3bac4451ffa3c1a3b8c61d0c4614323b3cddf191e043c59847619bca32440878b328eb74ad414f4751a2c211dc8af472f8e5e32640868b3a8e9b454c1a0914c8e630c9c0a2472f8226044457c471f89ae1c7c26d40e9850e03a238fc5c90a191c761d185108e2f122c2fa85f906350926124824306b11c5607b82fd05591c362c08d8086670ccc2ef429985f60a6237ac0f705591bc62e485d108851bb61ea80008dcf1df445446df880611c444584448d873b2c22246bd8ade0c6a35dc6970e9a1f6a35bc5b1008d1a6e12a8d068afb06ec2be467d87aa42720d5c5510355195e3a586f081af06ec06b462d85122a2a307c1b71d1118262e28dfe832301840c846059f1611020c2c38d0309180e1b687be8bc70f549e3436589560d922eac3d7000115e622c8e368313018c0c442258e8e1dd201ec3d70079088e11283c7044515560778e46862f171c18b423f81de08fa0a9c39d02a502661be80988a2f159480a44a387ae3eda240c3350c5911562af8ee288a712f45d7441981ee135a203c33516190eae1ce8f988127175404943a985963bec1568337000e2b521c3c41107c50d9625683f286c3140418cc4d70557001c1fa429981de0ab2142c4eb1b0109d62928400847f0bfc15641eb8b9a116a0e9c2930c9a3fa20d2c017048e0762027c285073e013a0d1c1e102e704fc17794170f4d054e38285f70a21054630c83bb02e502261e483cd0ca607c411340478112011c0d1815102a606fc4a992808347011c04481a3029e06920d5c0fd028213dc43887a8834b25e494041a3837e068a08ec281095204720d1c95d2501047608e860f264203720c7c6570c2d05760ef81bf079a0eec052825f04d62e5208ec19b03464fcc09f40d78aae0c841c3404f83d609aa023c1bf008e25a494040478112011c06b811d067a013a08ec1c30112011c0a68a45037e1d2c3a3867d19ce197c3308cc5013e01c476340d783860224023814d148a0a0433e82750ae23222027c089008e05341b08aef036a06fc1e18621009e1804301854b0aa2155c2aa8cdb19aa06ac65f86bb11ba047416087310dde410c34c845a809f0224023814d15de06fc027831506420c6465481ab19361af408e80d708322c0c3869043062e23fc47a87a102ba17a466d86c30bc6101c33e415d83860224023814d148a06d444b84a90e6619f435585e281af0f0c310869b0e22116a027c1c30112011c0a68a4506c22bbc31381b5037e18ac9b883b3280e1bb465f80d7009e057416e8b030b8a05f42e08c290282335432f802d07ce19f42148639053105ee32c861682bb02940448047029a186431584810922332a027c1b5008e0d849b880d705822404373876f038602240a68a450c3206fc1dd804f01b617fc037807118ee30a433284190e3a1bbc2888e1881af070c0448047029a29141b081bf094612a4614867d0cbe198c20c8c7700de3b02027c6e705ba1dbc0c080da808f07045a9815d0356155c3a4804f02f6070c54a8cb1011206d40238e55050212a40d281a1033a) (q (ReplayFast.packedGroup 6 0x109c318864b0cce1c8442486190c56122c73888ad06760f341e4821f07860eec0e08c93024a0c1416b8e5904b633fe0e181c1164a29ac0178cfe9927189c30c83c9077615041858aa71afe3eaa553c19b10732a9c65147e38c4e18ac7444087838606fc00c809d00be018475b87570ae6002406a84050c4e18641e4862b079a070421080530916088431a81f10b06185c5f286670e421f8c84b8feb1ece3f0412d8ec1010d1f8e36b86350c3218ac24585730fc620e4456c47f1d8241ea41cc635107210c4844908d04b61b446dc48399072499c44e47e38c3218ac2458f5f1eb63dbc7a18f6b1d821b442928e928eaf070c0df800d192508a63ab8e9f079a0f0c1258627038606fc31581c10fc60274004805f115a08a42118054845315cc3138619079218ac1e682290852393c24587891e963b747af8f671eb6083423b8d2a909321247a548ad879a0f0c1258e9f038606fc3f1809d00be018475b8757046e0f2475e8ebf0c6605442b7821f115a1c2419b8e431d824a6c21a4ec188ee11ec7ad48ad8e4222b275ec1c3037e027400481c100aa194c0294e43a0f63d7c30c862b0916189c2128ef9081a15cc3c447e38eae0f341e1824b00da08dc313862b000a000c0088ebd1c861f8c21283a720f51f8e1e683c3049600440028ebd1d7e15bc11b87570006390c0368003000a189c30c81c30c561094244801d017e10347ad825b08f61f8c1184ebf879a0f0c1258619079222a4318863302a22f4410f8707115b19844564e439dd63be47708ebf1d8207343ee87d92532499c72184349d83186415982bd056e3c1477782af066e08cc3fe9299086a15bc454863117a13afe0e1847108f602fc76e4ebd879a0f0c12580110eae01b4313862b0852393c00e4ebb9fc21f7271ec4cb008d1fbe71e80548eaf3a7c1e683c3049608dc8328757001a018402f8fdb1eae1fbc0238e2f066e08cc3fb926b1d761604833831b0a1e1f5482f4ebb846e08cc3fe92991eb23d5a3f7d0650ade2bbc82f4757838606fc04e800320ca0f643f78757008d1fbe832856f07b2070c82f8aef24c63d5c42787ef017d3ade30c86210b6622a275ac0530436108a758c3db07b2425274fce91046e111c1e183cd049611ac8328e4587b2000493f88530ffa3912614c35118513a2631984269ce30f5c1ec907a95a30f545684e6588fe100a731c6190c5612422c6c58d01b139867918f151e320d043d14e5b806a283a72cc69b1dd9395e76e8f3f1ece0e1c7b1467d888e19f23c4c1c30f1122b631383c90c5618c421288ac9cab189c30c86a109ae1afc2a04097848e025a63fc3c907860f341dd8f3f1f0a3e8c7bb8f7b04a60d1c0cd8c7e9153011c3138619078618ac1dd88a89ca7497c8154e4f9fca3c04206908491530d4c1ab80f303210ede23f840d076d1e2664083b714ce02b451d43b783861e2204bc0971152111c22f83b69c9b18640e1862b004e391e24480be9c8b10cc721c2331c7f15bc71dc337008d38de7058f429c5f189c30c83c30c560eec023819106a122a611b84470b1a08cc19b88e3008d228e24480c290933b747a782551112227a26fc25508ee228a1dbc3d5046e401c1db84df0046007c81388491ebd137e0e181c111510ede80383b709bd38b61a88046876f3be483d840d076e083470cc633212d20b60e181c1004222a20b3c6270c3206fc1e183bb038200a42aa835102ce3a1441689f889bf3be4803902709be103483d46dda8361b72691c01f1a45381e2b381429ba7374c0ed4e0383e20ab26ffcddb0289379e18d86f10ab617e42a04de580ce031a6efc32d0de9376e2b0856709ad374e00382ac9ba30a440754dcfa2da11dc8b54db5839e1a9a6d7c55b0ba60d6a6d0c06100c616ca6cec37b08b5366e012812a9ae31a841684cd9854633625f2c021024917661fc841682c70a34125415f82c6057c007408f811e1762407c4bd1ae11ea607a84d687130de41c442f9864e4f5217ac39103610bce19187a884cf0d0413388f885870f6c93f4215a37a006c9178215242e0b0c92184e9002644441ea800110660f8c206923a842b001c85182ad05e60be412281d7003648bc0099111237a001c0fe8219042a491417a880f0532479a17ac4dd09de13a492392430d4a1c5476f84d685871bd416c82c317ca075a161c01322221bd446982f523ce46f416c801b245e0f546cd82c32492215c292923a9b370e646cd42f587320b6414c82f5242e2f940eb8d9ba14609125f2c01b245e0f540fe8d848ecf03dc42b92b905b21d045f282ac8e5f1cbc3b345c98b9217dc1ad4d978c66185a6cac0290249349e00d81da8de303dc26c42f78de2349a161c2c305ee1bd211fc0f71db614e417f823f1f7640a40944d8d8c663c4a666c8ab199936062388df8921b143c44645db8bb6065a3b9c773121917662ec81969ae30a540734d6d8016135c0018ce69ad71a9c3508569065e160a6b0c66b0cce0dfc2e9845a9ab7140426b46c38d86110a693c55b0ee9012e207804a9a4b17242ad85f306b5339e67383f49a0f12e43334ce99ffa4e342224ce787ee3d7426c4ce387ea0fcc2ad8f7087c34ee41f0481b84be4b5416c881b0561025604a8f7c99ab0f6400041ab8b8206aa667c3db2745195e0de865699970f5c025462d897218b2307c7450c1d180e3a386029607) (ReplayFast.packedGroup 6 0xcdc3e48fb91df2427c7c8907b0a4a1d9a29fcd7f03a2021c7a081c50c32070c1e1862b0776070429f800d00ca017c1a884890b0a18cc3f18709018619940fb81ef1a36365436b833b15463d3478a8fb3114e112c7dc4aa383821c1c5a18afb02262d82383c7071c12043c65047078222043465e453f9afe39340e841859afe07440c28c2900ca39320c2c1d1077a18640df8621030a16bc0328d0e830b07441de8d7f0aaa021c3778f410c4e18640e1862b0c420eec24485850c661f8c3838bd10186199428581f703de346c19d8f3106761864313853f030a3bd47728f011de2393c8164185838606fc0e09009114e2d6c551802f16be2bec5728b6316c213040c24aa3953a10b45514b5b9a5610b469848a7838607046948b5b005e2a6a1dec619037e188463e8e590b5a03cc1d4c06502d907466bf80b30aaa07441d48f431f723ed47de847914f237b21d4c087016635fc2aa81d10c4e18642a0862b091639c47a081bf077a393c1d48ef91dba3bf477084791e6630b407e885a8753393c1d48f91107a3cfa1d4ce4f026649fc95c87fd25c63ccc42b8f6f1ec60b6445383a91ed5393e28e8525215d0ef677a8f5b211a3e3484081330a3e3cca0e8c6271afe02cc2aa86190a820c6c2b781d103f331ec83d41d18166189c6bf85550c32150418d8e710ade07440fc8525213e3dbc23c929e83f335fc05985551e862bbc7dc41d18166189c6bf85550c32150418d856f03a23d0c4468fb883a30ef404380b30c4e18846bf85550c32150420c8e710c56122c0e88dd303f2143270acef902663e426d9c6190c56122c0e183cd077609a44568db283f3021c18d856f1afe3d0411b81f90fc623bc68d8337088e380c3e48f5e9c071864315848b115a3ccc70a810d19910ef604380b30c4e18846bf85550c32150420c8e710c56122c0e88dd30a1a3d0411b81c31c0615cc3f181fb1a360b6422383bd115a393c71b85251b67332455b80a71b6538de71b8fb89c9f382c84f4e0381ee35fc04381cf1c05374e07b8d7f010e2da41658e0283a315547a086270c560f341dd801b03a207542128dd305b209a4319833b0f123d6c1decf431ede14940b3433b9dfe393c82f41679e863db476e40b3810e35fc7a08619078618ac1dd81c101660ef4014816701e2390c245800f1b2a049c1a8801b0a1e011c19d856f0c6607dc7c58c7b9f2e3d6a19dce7118f641ea0b3cd7f1dae06fc19d8c2902d6059c0b643bd8ae60ef263dce690eb10ef631386190a8218ac24580871afe3d0411b8633084e23546c48789115a3bfc68d8c7b088e0ef4705909698f70eec1e483071dde3b9463d8f089b13189c30c85410c56122c1dd83c9060e3d7c7a18f531ede3b0463d48d58c3218ac24583bb07920c1c8208f5b211a3ed445682e504b63622059c0871afe3d040e283c907860f341dd80b30ae618cc46a8f4d1e8632741de8fb491ab021c6bf85730c663d0446a8f5f150b3be484b83bd20f523561ec80090382003409386270c3214ec00481c1001a049c2878d7f1b2a0b6404385730c662a140028f410c4e1864315848b084e3dc47cc88d51f153e667a080090c66070400681270a1e3e2c0e0800d1b2a0f241e182d103e2349a7c5c6270c56109c77f87891ece40b47ab4f718c4e18ac2138f5b0f12393c82f83f50a0242247438f8c9cd33d049358a871c333b74200840f0c663d9a543cf410faa100477c840f1c312a16059800d001208dc0e090451f5e3d4c093850f150a093411887f724d61f548204a859ea6021c6bf8f411dde18cc8269041077b189c30c862b081e122c21387888167021c6bf8f410c4e18641e4862b0776042c18380b3208a3bbc7a990550c66413424585412082109c20784790a4a39a2059c0871afe3d04059908d1eb6042c6bf86d705ca021c6bf8f41016608dc0e18ef5077a0cdc1a18341008e42447ef85a900c24204794851f150d02ce08586270c32070c315848b0a823dc45428479213e0b9429280b2950b189c08586190a82070c0e08839154e31ec7848ff300c23ce40658a0d021a2a127b8c3d71dba3dbc17285251edb215c79f4f5d89123d2613280c29e6f0b8417490549e633ee483d87cf21293c2e23c8f4e9e0f0bfc0924eff9c9e41ac2078ef08bfb0f240e183cd038207f411385fd01093bee1a785a9008d3bde0e390269aff08dc6bf4ee984a606626bfcd7f1ce2226a773d25525a935fe0e186190c5612241e683bb04ca030c7388d7e9dc73b0421a4edf8d363d3a76bcc7d1c863962767c0471d9715bc6674dd5849a3752762c0ed02d92be60e0926b24a6100c0f4850f15f13afe3ac825303860704935925325aa079416c81fd02523afc2878ef9080200d40198a009d7f070c0e0801300b6014c202802108023ee4088811315ed3af60df8bdf014e2e7a75bc40519953a4e0108054992703c419d4c7d8c320f0c31083bb192529966c48a65015231f272cc619078618841dd83530b5a011a614c619078618841dd8c289aff35fc7a74e43837e0f0c1dd80f51d0a3cda6dccf4f1ea63d1c5c48f4299270d5c2d980468d270f241e183cd07763f2464e86931f89212630c86210b5e0d3c2d6433b8c320f0c31083bb01de03b46144087846e070c0df83c3079a092c74f87570452006406a809d0012018402f8eb7010e1f8c2b986270c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c1fa833b0f12395c7ab46b78d6e0b3c14b862707920f0c3108815000e03b4748850b05a221a427582bb1a6220ec7ed48698c42189c28580071f1220ee1fb84591851205605181c1024a0b64093850f07ae1b123d6c21510e51b16667927f0ade20345a980468d6f028c16782ed0d6e18d431386190c560f341dd81c10d8a049c01280210c6212447b5826b084e3c1485a840f0f111b1605182cf05da1adc31a86270c56070431886cb0d8a42d40928be5004a398c2138f05081e1e3235bc6270c42001c748850b20de0fd41fb8405088e116484d838788ee360a176c2cf01460a5c31386190c42070429d840902520b6475e80ed0a160bb423886b71d221eb485f906f0a360fd420283fd10764aac97182a11c7e0e1a3d6c6b70c42189c28586190f5a0a8442883371f12011c1af83f68f5b0a5c1e183bb101a4ba46c883868d6f0a5c1e183c905a21884313850b215634a47c942ed859e189c05181c10c3214ec09482d905da42ac7c988510bab288c40642ed852e028c0e086270c3214ec0948ebd01da003416c82cf0d6e11142b7838705da175235bc2970382189c30c853b0252324c75e45d5838606fc15085d5101a020c9748e91070e419a176c86d0f260a741a082ed1fdd17561e483c3079a0eec150880d0f0e4ba41c38fe714ea4b847c943878992131c28d90bf09d63e7a167c2970c4e18640e082cf01da2c4c16780ed037e0f341c3800902d605b42ea87030b5618c40438f128bab0b3c076829718ed0e1e0e082cf01da20c2180c065034d0b3e0518387059e070435b81290a1e1eb409285d50d7e18d4003800d03860c04029805503fa100440a883f20564c6c6db81e5159e3d8a40ac40110d620ec1f392ab25c61a9426482b30ade38ec14f43018c62001c313862b0602109c43483f48bab001c20283f50602137426285d510d91eb60e086b70252143c167838701460f5c31386190c56000c0148025004218c424884270d8a0fd43c684dd102a1eb242dc47f1db91e3631583cd0c2e0f2411383bb04d61e247a78edd1ece1e341048d330ce234d235bc2cf0d8e0a5c35b83c307761c8496d48279dba103c7b342cf870e0a5c05186270c32070c31583cd038214ec4138409025200a475e800d0c6607c416781f70eaa185c05e87e307ea137457287ad11ca3c2476e851b08fe216a472c3d7081e42e47b3851b11ca20f45424ae58c56186424886270a761e247b18f6f0a361e3473c86711cfd0e1e14b86b70c4e18640e0838715ca2c4e75e8b2295cb189c30c83c90c560f341dd863108462b94014802500420cec1138617092209ac3c48f4f1dba3d9c1048d3319f619d46954ae583820a5c35b838710633bfc0924387852e0e1c3198631104f189c30c83c90776070429d830502510e1e31086270a120f241c38583196d0e1e00581c3000e070431586270846015419d86210a120f240df83cd0c6a3a441138f8920d63bc480f820917662c4c07e8d2c86030f5c57240a3852e0e1c07686b721023a440058007001a209c1ed86270792070c31583bb03823f7c82f883102520b64051830503e218cc029842700020fd495c886d09ba4aac2638e3f0541028e0e08fdf106204a430c81c30c5618841e683bb060218c430b8ee120f616bc2448581017e3d6c1358ec1014520c63138619038618ac1e6850f0a7618c430b8ee120f6122405f8ec110613b8639092dc82bb408c30c81c3037e18ac1e683bb1eb61244135825f02ba287c0548bde870f4204313861903823e347708129024a2c8c5f2850f00063bd41ed86270c560004318886d084e4214262838709ba0fd482f4ee1a1020f6c14b81c105b23af418090231dc23bfe36581269dc300946248f5a9d7b189c30c83c90776070429d83050052049a6e9c56f02d935fe7c482b72001266e7ed858120c9209e7c68d7f1ba6420484480ed037e13ac413800902d605b419b899a904f07040928827024d35fe14b90811afe3fbc27583db07860eec1a880471c1315bc9734d7fa10235fc6e9c2bb211136462b78e2c9aff0a5c1e183c905a21884313850b1a6213ac8444d31837e2fcc64b814f029a3642694c2bb197928860e181bf019605e45104cbd9fce0a5c0df83c3077607041a883411666378c07e8bec98ef1adc0df83c3077639641a98bf580d205aa35bc6190d6d2cf65fa80fd16792d8e0e181c100a601540fe840501092d6e0fe805a95cb002c006863503860f341dd902b15ca2fbc7b14ae584be11fc57c875882ef3d8c840902b0c32070c31583cd07760704135849108fe29ac592803102ed2a8e29c908c94b73c2429c8efc914f001c0028619037e1884023816b0b5d1d9e1ea83d920c91b5e0e08f068a7f070c10a80cb0f8908560e182150a7e1b5c03a8a37015a295236bc1c3037e287c0568a188a7f06fc03980a900e22e4a10ac1d100e23af20e8c1c3037e296c03a8a26830b0f241e183cd07763b64794840d1e4d021e6bf86351afe070c0df81d1004e061429f8c7d00ca03d405e80bf02d605b41268471066e15bc02e81bf03a214fc63e8065030a03d40b6856f02d60cdc6bf8027038602f412680872726075476b909f18ee085229fc1851afe07440438f41046e189c30c81c30c5614fc2aa80f71ce239342a0800508320c6c26e856f1ba612243f1871f01860fcc0fb844711de) (ReplayFast.packedGroup 6 0x19b415984dd0e261c8474e905082a3028c1f18fff18520f0c1dd83510c560f3422c881907961c84384866702a2185a326c573014e2f021f1c0a31e460f0c1dd8351079a071412581c501463f5c31381c3037e18ac0e08f8702f2287456e83e31dde00c401788091756194c21343e38c4e18641e481c3079a0704010801500a6295c32982210c6a07c459141d787860eec1a880a31fae15bc30c83c90c42070407890410cfa3c8c47b80870b6641140eb8aef1ea6009409381250a1e14e41828e4d07c61e320ebd0451e460f240df83c30c56188481f846f08962f24219823b10963ffc945866d11b219ac390904d0c9a0b440eb48f7814641047eb85a520b20d1c1eb8fd70ade20c67c38815a5c21edc931467d814641042b7867d1ffe005c40a80a3207e20c4043809700c62f6a418c01701464104078856f0382026c004806300be049c822890d1ea520260df8d6718e205345e3467d80da028c82080f10c4e18ac4048eef0cfa006481f83a7884a0e9a33ec1c50ade205481f840d0cfa070c0df809f013a018c1144815838606fc0418087208a026c577805f1ea52026051904101e207040108011024e295c28783e3880a2392059c3c307761694023835115ca390a051c0b3014603c40e083e30052365416c880905b220547ef82971c8601a40e3907a902b052c14b81c307860eec1a083510542011c406856f24fe2a5c48f80a704d9202614b81c3037e0f0c1dd8f5b0d6e3f7c1a88341008e0a842b7880d10121e1c9338815200623e411b823b1e52017c04f845f1c99205647b8f2925c23e3235bc0651c850f8e35b80250166408c1f18815106223467ad90230c32070c31583cd077609ac248825f14c920c605980a30d6e00947ad902307c603c425f81231eca424426d84e7068a0a84403925325a91ade05180f1052e0f241dd81c10d6e049a40ace710166408c1f188311f1a211c15982b7010e077480143e38166028c0e082d905c62a8c09442ed9e16409a059c3c90c56189c17680a3196e108c0598a57102a00a419d83d7052e0eec0e08a750a1e04a416c83051db6137493f80010fd220cc1f1901f20d623447784a758c56189c1768cb7084602cc52b833b11c92056315862705da028c65b84230166295c19d80f11029295e0e181c11d2520560e08a75024d200603381f784ca069a059c0a301e2070c0e08005000620c409280b303ee069a059c1c1014603c4001812505b22d4c204850f05da32dc1eb80b30b4e205419d8800902b0f5c40a401d91260072059c0a3038203c4001812505b22d4c204850f196e15bc17683d701660cec0098d29108e35fc15b840b201502ce051862b081214e431382ed196e108c14b8621003a01b423780b31127070c0df8a57182e2a6c0378d6e8bab17544498f5e902b004c40a4d2990e63cfa65ec087013d32de05182ed01e20a5c1e483bb038218cc3188305025204945f2850f004a32da5a9c29707860eec0238b5306a132de4728ded10b611fc2068f5696a70bb405180f1052e18641e481c3037e18ac1dd81c102da01a403280050012122c09381250a1e14e41828b1300aa18cc2b98f8a9627189c0e1862b03823ad421242ed814603c414b83c903860eec0e082ed00422f9400a8053024e14e40f8830495cb0f0c1dd8da290e722347c845d5915a0ff2176c0a301e20bb414b83c90776070443985d5099604a40938029060a2b3e313862b150b18c421345d585da189c051862b084e03c414b83c907860eec0e0804706a20d4c7218b5500121752439c29701463b6c176840507920eec4398305038204a453ac50f11cb0f5c40048738c4e18ac74482ec90773cac7c8909b1586401a2eac1250a7218cc18242ed814603c414b83c903860eec0e082ed000a0024093812500aa143c29c83050baa1e341eb8001107e38623c6c00507860eec03283511c7a0fd22eac0a301e20f5c17681c10012049c09282d90baa11e400283f50996011c19b850f05424c5440345d5852e1b1c28085d500d23e44743909a8d8f00141fa45d587860eec2658e2c85db0a5c1e183bb03820bb42ea883110761b1c094878d1c5921a6287883c8f1b03141fa46c790760bb42ea80a301e20a5c1e483bb03820c1429c84db024e15bc0128021079a0eec13586190c56122c31886c70f1a209c7cb8a8490770bb42ea8831014603c40e0883b0a7204a46ad8127004221a2435c45907e521a614b83c307920b4416c83d7079a18c411381db102b4ad440a483b85da175441880a3052e0f241dd81c1060a04a441d84cb07e920ee1e183bb1c5920c605180f1052e0f241dd81c10006102435bc1250a720c122eac0a301e207040148d95024e003c16c850f00361adc2ea8815853a0a8419b80470b4a205415b8fa3068a3dea40ac3c907860f341dd9017068a3f4235bc3d71c9a000493f883f101a0a7435b8815056e1f5480348158faa3e4235bcf3f056e3d2a176c0a3052e390a167c40f205d028e35b8297059e42ac31383c90786188428582d11f260aec65e82cf0d6e42ac7c982bb01460f5c0df80ed05da00240b5875b866e1d6a176c2ed01da070441845fd83860704010801317ca049c02982d90a1e08742fe41df879206fc1e681c103be080410f812c8d6f1adc010802500520bb416780030c4e18ac31083cd077618c4731826b084e)) (q (ReplayFast.packedGroup 6 0x98c0e08a01079200d4318822714950cee03d81c10c4e1864077803b05b22c8c5f280851cca0f5c93740859eb623943188826807701ec2aa80bb01de070401d82ff17ca0ac419b808516b23d3a042c6270c562a141e683bb04c602141f9843704b603b60e18a64810b398c04240a18c4e070c0df862b010602841f18425086e3d5c042c7890c620cea01dc3cd077601ec2aa8263017603bc3138619038606fc31581c1164602140318083013a003c01d83e3086e048c80f8f571de2109479982530f1200c45374085879a0eec03d855504c615bc04280ed02d3333c7b140ed817601ec07786270c32070407689f9046e002401084411bf2111c748905f1e4a3bc41eb882481db0704313861900f603bc59180bb0aaa15bc238843d001e00ec09180ed1dd2070c0b440eda0564c4c81140858382189c30c807b01de2c8c1e683bb0aaa098c05d81c3037e02147a78f2101da10dc21e800f0076048c77680cb047f28ac52f8075156103b607785550386066421d800f0076048c776823f019608bc55b40858382189c30c807b01de2c8c1e683bb0aaa098c05d856f010a003c21d843d01da3d8c2648bd910c903b60cc80ed1e5906660e181bf042a1f140cc8d5d00de2f720ccc0a70156330a042c3cd077601ec2aa82630042048c0e181991eb63c3476e823f010a297c115823b152635f47a54085838211d458f8031005e021223ac1bf045608ec0378f4b1afa303a11fc1c3037e2f8c537806f1abd06660e181bf04a62f8c6438a6f1abe02a403781991e5102ee03d80ef0aaa15bc30c81bf0c420f341dd81c1010e02ec2d785ad1d62212468793af114e0024032806105b2049c131850f047e124c26e84750a7d0cf62b7833c88eb13742b787d108ea3d8a29fc3cd0776098c8158f4f1e42130c433884f0679124e2b7849320563c84414844708960fdc80f4493879a0eec131856f08ea3d8c7868829088e112c1fb8f5688eb15bc96a87e925324ba4219843508e208542648f2c867b10cc21a8471042908fe84a90271ebe03b63b492d4817701ec0778555038202ec83d902701da009409381250a1e132c16c8157000a2d8c77c88e5080a10341fa906481db01ec2aa80bb20f6409c04380ef0c560f341dd81c10e2e098c7af825301da143c11f812505b211fc0cc423f80f603bc04380bb0c561c5c1e683bb0aaa098c8138f5f04a603b4265850f20f615bc0e181bf03820024001802101363be479588730196280450f80fd14d903b67af907b0386070420481270012008404d8ef91e56032c23f8a6a817703b403d81c101de02ec012812505b239c42b781c3047e030c1269284847f39c49924157804a070c0d38dd5017d03b605d8025010e01ec0778555204603b4790805f1d324ca404d8eed074e407a076c07b0aaa408c05d8e71079a0eec13285551da203bc01280a50216070c0da80bd00ca3e0c0768fd2817701ec04385550ade18ac1e683bb0e2e098c05d815715de408a0abc56f038606fc129815702f610cc2238215013e3ca20bdc84d10a6494c99192d526620b6419b88ee82af15bc23c843515f2213205dc0bb1ce2021c03d80ef0ade042c0da8f5b1d923d1c0ab8f0d01da3cfa0abc1c3037e027c0a8c447252503b62b781790002498c95c88530f6e1d04219843525c2055c226844908ea0cdc19e81b3055e4fbc15986e9258e154408140bb80f6021c1e683bb0aaa098c05d8e7101de1d6493580ed05b201ec2aa8bd91e9d03b67ad81c1025204945f2850f0996000c068cedd080220dc20283f51ead02ee30c83bb047e3bec249862b0e2e03bc2aa856f0c4e0f240e181bf0c420704076816b066e0544204812926d600ec16c817b0baa11e421a805d109a094c068926b206e3bb479086ad086214fc05d840508de0d8429145d5a0460c06773933082f7070c446902302d33ca477a8253019629ba0a8c1bf0c560704287888d20464cc412987f70ffa494c0f4929905b210cc0928be5088e085400180a11e5103b6315871701de15bc31081c1000a00240308169024e0abc28784cb056603b4237815114ae1e240c2853f111a3bd20a8c56f0c4e070c31581c1080a10942118053043a07f44568435109a212c93592b70baa072c80140ed87ee15bc223843310a639c4000407b8ade028c0e0815101da1fcc822807b0d6e390c7a980090f1a049a03dc0a302a203b43f9867d207e41141ec80870ade01ec949801b03b218ac1e684471a3605ec335407b82a203b43f98e59014619f481f9045010e15bc7ff807b0032229c79183370e0608ec64d87c880f7028c7ff8627038606fc310936b1e4608ec03d844707ee19b4390850a80f715bc05181c30866212c42992b1264601ec118824d060215bc2198853264608c47a98e7b015631cc2908c748fe7169c2d58c768cfb028c0a880ed0ade0704822867d001201940938f530f1b143c051888d208119f6310862b03ae0f742378087037e05ac6278ed683af15bc0e181bf07860eec030816b1c860d4c82485ab1f0e021c82284e9013e111c3f941518ade028c0e181bf03ae412461483db02a2018c041903f07c610242878f8709d21f421d3c6270c560e9a1f1c1c3037e025e04d809701390546051815107973a4481f415181463c8c0eb90490c3218842d88c290ade054411b823b1ffe006c22c81dd1032) (q (ReplayFast.packedGroup 6 0x30c23883cd0792087c042869b1ff502160238337047602140508ef907b24a92050c1c3037e07041008f45143a00bc56e4085808e0cdc0e181bf19ea31645d58a4900e2053c3dc8fe2809f007401d8047066e09841ec804f1e9608ec952404f879a0074027833b0776098c130807b010e00ec0238337010a3fec1679002810b070c0df823b04661ff43c080851dda094c52a8c6d178201c473d4085847618640e1862b019602144218a37015a028219dc04f04c201ec00e80870076011c19b80a30c32070c31585551ffe3bbc11d80cb046629843fe8781108610b4050c48f03a1013e13080a1003a01ec0438c93014618641e481c30c560f340e0802117ca00540938a5700a6122c2878421009e08842aa8f530f5a4102130c0a1003a01ec04380a303860f341dd90451ebe401c2aa823b04c6409c12980851b923be484b80150842295a050c06d003a01ec043803b008e0cdc0e1862b0c420f341dd846f0142155413182610676066423884930806409c77c8429200d100e22584028927070c80f8ef1200210a612980848807070c2018ffb1dd6094c0658a68880708ec3dc433b879a0f2410f86210c5601b423780871dba3d2c7a78f5f1eae08ec100844b19e509861e683bb0142155413186210c5601ec036846f003a021c649803b008e0cdc0e181bf04c23d2c7af8f5704763044225882d14b2357472487b9000a05b4672426180f602841e683bb0aaa098c310862b00da11bc0438619091e0662050c6210c5601ec036846f003a021c649803b008e028c0e181bf07860eec1a89045207e3ffc7a9816d273a112c11d8005105a3bba00ec07b010e324c01d80470146189c0e181bf078618ac31083bb014200742aa8f4106a241147178eef207e3c8c0b6806508de112c0028f53182a032c214904d08222a6a00ec07b010e324c01d80470386070400e802117ca004c029821d1afa098200ec07b01421d9c04386270c3218ac31083cd07760cec212801d0006009404d8263091611bc24981850332100a249c8930f123c3200ec0a10c56189c0df807b192600ec19d816d084a0f0c02383bb06a2021c30c81c30c420f340e081250546003c00b846f003a06141328489017a066476f433b80f6021c649803b008e0704002800903e235f409242198baa3d6a050c07b010e324c01d8047037e070400d81d903ba028410c906d03e20a8c0928009004a05b404d833b02bb057423acfdf087b3e340bc8f288677006c03d808703b2028410c906d03e2070464981dd0076011c1518125004a39c4201833706763be41678eec8807236c7a7433b879a0eec03d80870036076405082190382324c0ee803b008e41b40f882a3024a00941318009013606fc0b686190c56122c738833706763afc813433b838606fc23c82cf1e423d140658a26859f11e4129933115f21fda0f8c07b192600ec02380a30c32070c1e1862b079a0eec1a890451c5e406c777880b1e46122c8208f5304c611e412980cb14d5028603d8087003607740ec8c930076011c0e080a1024a0a8c0f8826181460f241e6901b044e17f482040a187920f3401492ec80f700ec30c862b00f6028400484910889028603d803b0142398c21f41a799f6292c0188b0a82ef408c1678eec8177342c69f80ad18d10286050803b01de1b5c0e08127008e02ec1dd83c300d205dc1ab41238386048c0d38253149602a462d41a7838633fc52880a718c105de31386190c4214ec378817708b214320bbc61917a1048e1008209201502ee01d844500f6398a050c03b008e06fc1e183bb06a22b94762407b8076011c0e181bf07860f341dd8067034e09942aa8ec504c100ee0e183cd077601ec2aa80bb100202ec03d80ef0aaa0f0c1dd803b097e169c2d2835705620b6419d840301420024001812302ed028603d8555017600ec25f85a501de169c1dd83c306ae0ac416c833b080602841eb856f087a1cec7b9834708ea3b745b180111e7e2054786447587ae070c0df8f3f102a2394786840d01063d5a21ec03b00f603bc2018555017612fc2d285a707760f0c1ab82b105b20cec1eb8c488807028403d803b0aaa02ec25f85a501de169c1dd83c306ae0ac416c833b1e9e3f4c81d834707ae100c92e8e508807070c2018a39015a37b2201c0ab1bd9028603d8555017600ec25f85a501de169c1dd83c306ae0ac416c833b11a615bc0e0850f0812106409384dd001205dc050433b89ce3d6c84883470ba905de20c84dd07ae169c1dd83c30b4a0d5c15882d911a60acc25f856f038606fc624873b1ee60d1c79f87b31e1a020c1f18f568143070c0df8fd320760d1c0508f2101060f8c80f40a185661ecc7c1403b80f615540e0803b0a1e04a417f80a1205640dc28d90228143070403d80ef0076143c093802102520bfc16c8555014205dc7b7851b1eb505de0e0850f02520b6496a82c30fd102867b18efd04a605da01dc07b01de189c30c803b0006102436b853a810b032c11d8a54807701ec2aa80ef0c4e18640e0803b05b22c8c5f280a120560f6c93790231cca0212050c07b0382189c30c80ef00760b645918be502521aac2b780a114b63bd4450885b0805028603d855501760704313861901de00ec16c8b2317ca04941e683bb04c600240508085038618ac19d8f2904a6032c21e8a8514cd10f60e183cd0776) (ReplayFast.packedGroup 6 0x7408e8fbd1eee035c15d82bd1f5e3ea446986f51a4e006c0ee8101066e0b640fe82371e2a0c047d2813903c70f5c7da413982f2007493f92ff016e1fa495880770196029c7a681e31f55035e04484dd003a3ddc0df80d71f5e04e478a83011f4a4b1c0bc874112b64ae2180c01d1e2a04747de88d3066e3ddc1808fa90036077404385a700d24042180cac304760c3209cc01d02023ea400e81bf0386020c7dc83d924ee08dc235809e81af029404484dd003a04747de8f771d9a18640e181bf0c56070409c8fb507ae0c0478a808302023ee42458fa908f249dc64a8b3714f62fc497f884706d209e41c6872701ae1a52180c01d25fe49fc978880d258e0a7c1808fa4827300747bb811d1f7a070c09c8f150196288448d8fa524fe203414f8301866e011c2d483431f9904e600e8f77005a022426e811d1f7a070c0df80831f720f6497f884724fe4bc495b8727101a225414f813902760cdc1c28047099604047d48de10d2a0724106802f0dba1ac453f4101803206fc0e18083010e0772044c01d023a3ef47bb808902023ebc21482bb1e860c0420484931dca139c00e81c3037e020c2d38f1514423e92273c01d1f6a3d0c30c81bf0c5607047dc848b08f22cdc07e8bf0892700747bb811d1f7a02240808faf05760c042148f43108e0b6497f872708121a2431383c90786188444c8fb50bbe124c389845b0dfe1a4c2d286cd10d23ee2080c689037e234c37a84190de2115421684930d1e04043488c54892706fc0e08b3f0d162cf2216c3c30c421c0c22d44298112007408e8fbd1eee07047d782bb06020b1c21480fd08062cca214c1bf17da100e00e8faf0d6e0d047d24301837e07044ad80fd12750b1e00e84028113007408e8fbd06023d0c16389bb01123ebc3ad8c97037e2fcc00e8de3029a3e9407a812d80ca05aa044c01d1eee06fc16381c11672325c1808219023a3ef434488d30dea10643788f6108aa37ec6fb85f1072a0c842ab81b30f9a0d8c09f802d005e00c409680891bd50b1e00e811d1f7a3ddc34481bf0c42070415d82bd1f5e3ea446986f508321bc422a82c7085203ec5bc868d16f510a661c868d18750b1e38182c6860300747bb811d1f7a0c047dc83d90812103e2b78f968813007402386f108070cdc56a8fae8603007408e8fbd1eee070c0df80831e2a0c040bc8fa501ea0ea62d3806902d90c0600e8f7704323ed408e8fbd037e2e845f980a9057637b47d7850f0831047600e8f770d12189c0df862107b612fc275850b023a08647da830100024bfc41f886d256e131c2b783a917422fcc05482bd08623ea42028636875300740df81c301063c547da817900de3e949c780691f52111431b833b88e23ada180c01d1f6a029430c81bf0c5607047dc848b08f22db461580fb1be10b3e043936a8433070c0df81c114fa28a407d8a0e823b18843448627097e142c00e8f7709d60f6c0df8f4304323ebc08e82cf1f4a03cc0328e0902d90b3e00e84bf0792070c0df83c3079a0eec18080831e2a3ed43e582cf02f230cc3188a7886030f6c00e882f1f710b3e1e683bb079200741e18c9d1dca189c0df862b03823ed4213840f183637ac07d8b5e823b007410c8faf1e8618843448627097e142c7bb84eb0792070c1e183cd0776070444c8015003e1f2c02a840504c23e9408e80670e1a3ee208ec01f0eaa07f400e8fb507921a2431385df005a3b340e187bd017a11c41268f1b023a0af47a687771f5504760e181bf03822fcc64b8a7d167237cc6fb8df502fa17ac2a583210239098607993908433007410c8f76845b020c0434219857613ac1ed92e507b6131c2b7875b008d07de00e8fdb1eae1e8c7d94157803a0f241e181c105ae0ab47d790511ffe3e1c15e872e814711c46f640a1803a3f247d582e31f5d021600e8a791c9e3ef203dc01d1f4a14947f940538c4e188469390770c6d013e1eb93408077070c0df801101390076051803b00f6324c027801d1c5e3c8a00ec07b192600ec0238337038215540298009024a0b64042805f003a409c1808f5e803b01ec042805300be324c0e08009024e143c2aa801d1e9e20f4811401d87b201ec042805300be00ec6498005008e0704004812505b2049c2878555003a0cdc10c8b63059e3d2c0508edc810b013c02985551e423ca41dd83c3079a0f24027801d1e3e01ec79583d90382324c004812505b2049c287800516c6028476c40538aaa013c03d8087192600ec023833700a61b5c001802501363c347948f21059e3caa029c555009e01ec0438c930076011c19b805301363ca47908f2b059e49ec786405380f606fc649803b02da15540278047066e189c30c81c100061024092850f0a760b64378805318fa189c30c862100322f4428640539e523c8479582cf02ae3c32027c07b192600ec02381c307860f341dd804f03e20d442aa81f7078600ec02383bb00f6324c02781f106a2155404281c1004a00741e481c3079a001452b80530ca608820f8c1bf075102160e0807b1926013c012812505b200ec0238337010a09340f892571dd907c603d8ef7010a093400e81c100f6324c0278025024a0b6401d8047066e07c480383d924d107c611d8201148e08b2042c1c100f6324c0278025024a0074043803b008e070c05e800500ca07c41518084814308046c240858386)))) (q (q (ReplayFast.packedGroup 6 0x18c04e80830021026e00e81bf0466036419b816b1f49022607a8100809700740258f4304b600740258f4301363c547da801d0792070c1e183cd077607041eb847f1446000493187e9107e4d3421880af080a032c772805b03fa07947d580230436015464e80151f9e3eca042c0cb1231012e00e81c3009602247dc8067004e02f405f8471049a078c000927f11621ff433d8235046219fc19b8237196a011a025c01d01123ee47da8067009600740448fb900ce070c1e683bb00062fba025c1c30382012c00f87bd06760152025c1e324fe1fa400e8fab00ee3f140e18ee5009611c4061824d009e07a40fe81c904122da47e086310141012e00e80771f8a332c6f6804b080a10342878fc11f6618c41b08084813700740448fb900da06fc0e1808300c600441164089811200742158087038606fc131827b01364dac02f8fa51e8611ec9d58853264600747a18619037e18ac247825b19062f7c0a6823484f701b400e8019002300447da4263810e18643158573091209860e1805f017e000c04d41c788e233ba044ce45003a3c54044842b010e0f6403b8fc5038618ac310823b1f521c84334866d08de0cfc2b881d301863d0c23d8262811310ac043801d00ee3f140df83c3077631f4471804711520d4c78a80f302da0014044842b18fa238c1e183bb008e0d4c079801d03e238da044c23b19323ea203bc01d00ee3c54344808904c208b403181c71f7109861e483c304f508b600e81c3037e0f8c04d822d1f6501de00e80771e86078c04482b30d120f241e182d105ae3ddc1308285039e03cc0f884090ade4b9c7de4285803a189c30c84dd09d613bc7de8fb301ee106400d86370a82348c5674261803a3ddc344806d0c4e070c0df862b0c423ee41308fb30a1a11bc277844b155e309c03780871ae9098600e8fb904c23e9434483c901120f0c16881e305660a142b785811f7a1bc426e81ce850b098434483c901120f0c16b801d1f72078c1598284867f006c04381d8861b18640e1862b058e07bc45142c78c32070c31583cd07763d72142c00110a6073c6cf843284c31a241e4808907860b5c00d801d1eee0b4403b8f4303c60a1413081d9004e1d640fe8fab24a636aa04bc01d089611047dc4077812e0224344801d0792070c0df83c305ae3ddc03b84dd09d613bc7de8fb3061a20647d2844702f2244439f807880ef1a240448077012e02941598627038618841e683bb058e0c342858a41015a09a4536430d8d120f0c04483c905a203dc03b801d020211ec7dc42c7803a3ddc0e181bf061901de04b808905661a2400e86270792070c0df83c30c4201dc26e82d11eee142c1638efb061b3e940e7830182f22442163c089056601dc26e868907860f2416886210c4e142c07b801d1eee116c7da83d7039e0a140808fb9193622ba10cc1bf00d21fcc0b6407781121a241e483c305ae007410c8f77046e025c00e81c3037e0a147d2817912221cfc03b42858d120f0c04483c905a200740df80f3010e04040348fbd02da0f6c2758e0884c7007422c80011f72214c9d54219812e02940448689003a0f240e181bf0786098c10c8a2905a23ddc27584ef1f7a3ecc37885211031086600e80970386070414289ff04322972142c62b014a1864245801d012e022434483c9038606fc1e1807505a23ddc0bc8fa501e604040348fbd02da13ac2908aae84c7025c00e81c3037e07045138a0d156a086607e8f7682f701bc5ef4097803a032c77280a501120acc34486270c320f241e1862b0c420f341dd82d105ae3d047d5809709ba142c07b8fb507ae073c080808704c63ee4245817b08f208549d541cf803a0cfc7bb4101837e0ea204bc0970d120f2404483c305ae18dc202801d1f6a04047dc8479199504061e483c30d12022416b80d788b2206204bc01d01963b947bb81bf1f660f542778097000220cc1f2807100e62f3204bc01d1eee13bc1ea8689079202241e182d7038607040e787a500b50226344801d0c4e06fc31083cd0776022408080971e860a1406b8f15058e0714286821900e2032c5d08f4d014e098c5f04219803a189c3108f770a1a0862163c01d1f52007406b8f15050a040404486890c4e06fc3108f770a1a0af4598821881af022414282c7088e00747d981c3037e018c04f8f7701ae08dc7d48ebb271d0b1e223801d1f66070c0df8fb908963c5404f87571d0608a2142c101003a02247d983e51066007404486ed1f6504760df81c11bde309c07d8b6a812f00740448fb3012e2b447bb4097803a1a240448fb30202025c7bb86270c42143410c81bf07860eec223844b00e23ee45f980670576110c7d7856f050a3ef4204859d06ae234a080c01d01123ecc2778f76812f00740448fb3038606fc78a805f1f6a025c008c01d1e2a3ecc00883a71dc9035e00b83e2811300740e181bf01ae3d0c0448f150106006402f8101013a3a7c04d408980da007406b8f430112137408e8fbd1eee0c34163804711a615bc267812d1f4a100c3d9412d837e04b2163c01d1eee01b40f1849306020b1a249c01d00da0c347bb81e30112137419fc33f1f4910a600e81bf008e234c5f685a51f5e0d147e6440981ea169c0f8430d803a035c7a1811d1f7a3ddc1e183bb05760af47d78fa911a60c0400d81dd06ae021c2d284591de5078e00e81e281af) (ReplayFast.packedGroup 6 0x6fc310804705e205aa025c3c907860eec1a9804b012e0b4402781011d2206fc8378fdb1f120aec04d817917d90406027813918f9013e02586270c4214341e183c905a2025c0278c7707760d4c0238619037e05ac10c86b71b42077c7888f351e4a072479d4097a07e012c828804f07860eec1a980470c4e0f2431082d10a1a3e1c277811d012e08640eb904508963c8a04bc04b0c4e188428683c307920b447c3903f20a213bc08e905907760d4c7eb8101068e025a027c04b07860eec1a980470792001c3ab804f01ea134426782d1043e08a482890591e463f5c7c384ef068e025c72042298022070404d82290ec23e6c7bd8fa30572163440e8f7e8453011c2b780110382026c3b082bb056e3fbc79a900f25c21e1c410421f87860f2402782d107760d4c02384d101ea00440e0903f20de3e2404d82bb0ec1013e1e183bb06a6189c1e486210a0e0f2c1688e9120de41d48338f89068613ac02741c9868613bc027c2bb1bc5012e1e183bb06a6013c1e586210c4e1424025409d8c6a393c6f6404b808e15bc748907520ce0d0c1ed804a809f0f0c1dd8353008e15bc30c81bf0c42013c04e816b04321adc6d087670392077c81f821b2089077e0438767008e15bc0ef90752146086e225929283bf1d9c0e181bf0686077c7ab8f5f089635a45038a8e83bf0d0c0e7d27f0ffa1e3a0e4c3c307760d4c0238f2b081e3c3204ecc7d013a04e608081c3037e026c09c8f191fb6062e04f83d5254d04e60e181bf1d223c94031809f17b608dc6bf82668203070c0df903f20b23c8c7eb809f046e163204ec3c307760d4c023856f013a40fc82c8fd707aa0d1c418409d808e15bc04d809d1fee040438986fb11e2288c7ef4101802218ac1e6866d046e364c119866705ca1ff430b8a231989027604d80470ade027483a81010272302c37d413991e223cc3c3932302b208cc03a89cd24fd040611b80d90ffa3e243c392e0813b011c1ea8101046e163404e410187aa026c023856f0cda1c4c04e86fb1fc223c2050c0111e463c647868f2906822a2a027c00d07860eec1a98047099e03d43ab800b0ade00740e18077009e3c8c78c8f3b06822ebc73087fb1e1a41a411a404f801a3b5c220807707860eec1a9804709a203d400881bf038202847c390591fae05e41a3804e8143011c26780f5001600342b781c3013602745d787fb046a093405e8e62813b026c2b78ff7102a3e8a04dc34106863fda04bc1c3037e2a440388c0c80ef0f5c1ea905e809f2b8c5cc810f181d004600e80111d223eca025cbaf2571004600880070096111c00e80771f8a18641e186210776231402780f304360044003804b088e0fcc00680a1003a012c2238077012e3f12027c01d00ee3f1402584470022001c4628fbd07ee13741e183bb01f2013c263856f008e0d4c5818097810e327a027c01d00ee3f1402584470022001c4628fbd07b64b92008c01d00ee3f1404b80110096111c0e181bf010e027c78a8c9f009e08ec7d4881910260b2c2808e58809f007403b8fc50096111c04b8011010e3ee40e181bf013e3c5464f8fcd0c321884027800507ee14047de85ad0afe062a027c011003a01dc7e2804b088e025c0438fb9037e327c63e8fcd009e3d0c04d816d0ffa15bc94c8f58812f00740088fb90096111c0e181bf1f66112c78a809f048e08a2027c011003a01dc7e2804b088e18640e1862b010e327c63e83bd00ca14041fb80031c8d00460258447003a01dc7e283c90776013c04b81c90036346c16582ad00223d0c9f08d23159e0c2a008c01d0022013c04b809d1f7a072400d80771f8a0b2c0ee8237055a0b64157833716d207f40e281011eee13741ed8f15037e4ae409c92e31f4a131c0348dd28393077c00e80111e2a0f0c1e68fa90392073c125823b043d073e00e804b088e2c0c7d28097009e00440808f7709ba02747de83db1e2a3bcc2b7881504ee073a10fc1c3037e28745c9801d0c9a3d0a0e4c04f013a007430c83c30c420eec7e681c9043716c40f1c357008d072600e8011009e02747de810109ba3c540df806902da15bc263823b0391077e027801d002204047bb84dd013a3ef478a804b088e06fc03a81791f4a01a4581816d1f9a15bc26381c9a73e026a080c01d1e2a012c22381c307860f340e0881907ee0fbc00a8f77020201c403a824b13fe03f452e4101803a3ea478a83c9037e0f0c1e687e304963eac10f823b03922eaa050c4050096111c00e844108e2332c7da409d803a01dc7e2804b088e189c30c850111760fdc1f78015159e150204bc04f003a004478a804b088e01dc7e283c907860eec7d780970a0202242ce8f7710323e941aa8fa9059a05e415b8428812f00740278fbd07b64ae4971804b088e025c26e84c70ade011c5728442812f00747d7804b088e0f241e1881907ee0fbc7d480151eee0b3477287e3056e077c7d5404f803a013c0338f43001200140088f1500963ecc22383c3079a15cc04b81990496071404e8f4d16260edc7da409d803a3ecc1ea88db1f55025e02780671cc5013e00e8fb3013a3d0c00e8fb500223c540258447012e11c41ea801d03860704000883f08621014205840d1f823b94319801f00b63eac05e81fd049a013a04ec01d00223c5402584471f66025c30c862b014a1242008c04b088e00740e181bf00da)) (q (ReplayFast.packedGroup 6 0x11bc832808704c211ec7ab403b9fb6026c03b8471009615bc222806300ce00ec792409b80ee000441f809b20ce0044401905e813718843158013013611bc044804b0ade011c1e183bb20be37b4287831b06a1026e009809b08be419204dc013088e22ba025c09b1e4a02dc7ab80130096021c130847120ca111c66a8853085d012e04d8f25016e3d5c02f804b20ce417c0c4818b0166111418d84711c61062e0c4809b11523c920c4c0b71eae01dc025906701123f6c04d8f250b4a062493f9075049a1ff472840b78096419c00880a5031602247ed819b016d062e00984470ece4a4c832409b8136417a05bc0b703ee0cdc0eb85a5008d02de025906701120f0c1dd897f0b4a075c1ab8978813702dc02590670c4218ac009806d08de0f5c044927f0ffa026c07b85a51eca011c287833703ee019c0518444816f1884315801300da11bc1eb804b20ce02240eb818b03ed026e025906701123f6c00981c307860eec81f83510166026c023907503ee10dc14d8e5080970044667851d20bd00ee1318f56802700440258e9100262c0c7ed821b046e067c7ab80b71e4a018c5ed803b1e0611048008ef120ce11c416183db0fba1e1441a8253042d02de0088e910096004c5818fdb033e3d5c0cd82390ade011c19b821f1f12419c0bc83db016d08e60088e910096004c5818fdb033e3d5c0cd823907b625fc2d2906684733a440cf8f570096004c58182631fb5067e74880130096067c008421b9d22012c0098b031fb6004413b819b1eae067e033808d1de63c0c82f84710ade3cf4833418583e20a140a6c07100c301d44ff4013802618643108061030a16bc07b856f1d22070c0df804b04f63d5c043809f1e4a00447ed8277033a067c83287671da6077c000927f066e0ce40a688530ffa0ac41428433086a043c224844d08e2030c64f824d046208e4039857d14561154518418580263a44025827b1eae021c83280610ece189c310821b133606148334285838606fc0e081f115ba01cc4fd421b8436011a13dce9100c23f6c008819b010e09da131c26302a909de74881c3037e027c0cc8f2480c3012c0098e9120ca1d9c0df8d0f069e01840328087008e3c947ab800110a615cc19e4013810e004a131c1791f11055600892b90e860552009ce9104523c940098263009609dc64f906e84ef3a4481f86270c421a2413b8f890a1a0aec5e142778d12418a131ce9100960f241e1823b2002327c70240139d2208a4792903f0096189c1e483c30c42021c00990011f120b346bf8c9f0a1a3192009ce91207e012c00883c903860f0c0e080131de23e2409981f1193e41bc16882bb163601cc5014229838606fc65e421f8096186431585a5056906c692f82550eb20cdc4084199833206c20f8c1bf038207c4573421b866e077a0f8c1c303822c740378a0a838f00447c88f5f02f205560cd81551c7e04e20ccc1c3037e06645ce806f147906660e181bf00ea01cc50c41858de2327c286409786ae025a046c06716a1012e0c2808d009606643b38c7d20ca03cc0e38f5703e215bc0efc1c3000249a4429824d086a11c406141cf8a3e333a0e3c1990ece02340e741b1838606fc6398b9300e228da0ccc185011a00441e183bb03163d5c0cc83db20ce02241ab8fdb033625e20ccc185011a062c0e78f56831701dc0c5802724be407a0c5c01120be019c0e183cd077602fc05e8471049a099411a87f724d600f431a9072830b023402581c3030a06640438c7d03be06c47af8065038e02f4126818a838f189c315801f20f610941148ef8836331f404383d508964a940d881c7043106c622580f302960f540e18471036207c4061856f049a4c7410f41b1a4d23b2400881c3036a070411c823d1e7e086c0378a0b036228f210dc011036a06fc0e08b9d15ce06c61c885ef036204d44474219838606fc5568d7300de30920ccc08d0316093410c818507aa023402583c30776086c0cc8263012e0d5c034844084c70f0c1dd84bf01120d5c023856f0e76205479f4199a54e0662116d08101123f7a114c40d1125086e7318219830a023431381c30c56019c0c5824d018602f42388027003e109412a90231dda10344498431046e33720c5c3d524d106161ea808d0096077c0c58f0d030a49a403381c3049a02f401382551e41061679481c318fa3cac079806503e215bc934824d018602f4238801f086a06142a4418b838606fc0c541df811a0f540e7408d809600443138619038618840e08337008e025c07b88d311de0b6410c8005001236840ef8089025a1d9c114822d011a3c741658f110e3e3cd428784ef0002215c41987ef1db102360258337008e025c46988ef0c32188410c8da101ee077c044812d0ade08a411680870ece086c3b38337012e234c15988ef01ee189c0e181bf2146401c1658f910e3e426c7528ad109de000404688c90de61a5a116c0870ece0b6407b80110c4e0f3479290011eae41941658f890e3e143c000885710a63bc419e8f41073d08a60258337008e025c07b821903be02240968767011218643108da10ade08a47958f811e1908a607b823b0fd9087e225843284330cdc0df804b012e03dc0b581df9d22075e7ed834720e9072639589848273066c555411d9fa60d1c81d4101a5aa3d1a04bc0470c3206fc31085b10b5a03cc5fa404f8c32) (q (ReplayFast.packedGroup 6 0xec06280871ce2007400892b90e821d6493592630f6e49fc3f4809709ba070c0e081010a4a09d401e80ed080a0bb40e382e917aa1f545ad81668203004c7cf8ab9258e404c159881281db00440e183cd077600f42388f48818b0f24313803b012e004c05b85010a46007426e8e71002206fc1dd81c1211a3ca404d84752112021c06280ed0616408c1748ae081db00ec8468f8d20f6007473886270c3215040e181bf1c9a001400684db0ade03b484286d117a628c40398dc681db305455c9002818b00ec8468627003a18642a08011079206fc1dd81c1172e310c60186d117360c2a05bc09709ba39c401d8011016e42348408fdf20f6147c3ef40b78076004472786190c4216bc02383371ce249fc3ac92b90ffa49ac97180b7098a070c6f684710faa3d8c061824d046902de2629094812f00ec313801d0c32150404b84d3008e0cdc00881c3037e02dc84690811fbe41ec794851f0b0220ac5658071187d02de0088e710076393c3ac926b016e03147f990af213e16040ef40c58022004c0e18401007a101423883f5000a000c05f40b7807600447278e71016e3d1c7b187eb1ebd02de01d8627003a18642a08db28143004472788e481373f7c23a81551eb5025e01d8627003a18642a0862100264e0c00580970c56001c1fa84270eaa0f242c18087001a16bc20c83cd0142204c1108e4d03de026a050c3c907860b443908d7081370eec00e803b07920c1c31386190a82067c6c488d4812f00ec313801d0c32150431085af083215bc73880110c5649fc93187e9109e18cc244811b1e6e046201dc0a1012e00ec05b8e7100260f241e1862b079a18c4062861701361bc418d85010a1e021c07682d7003618d40ec811903fa0b1c93f80010fd2214c0f2866b04a6111c7af8cf91eb5026e009803b0142025c05b8e7101ee040431a800110a649fc3f486310c4e0f246ad85df01360b642b780c50237070c1e683bb04ca030c08c81e904a63b8c7af411983860f341dd8265018606247a741018142025c01d80b700260f241e1850f099603b408082d70c6e206420284470ade39c4000885311ca085a080c4cb01ee007472a86cb0e0623ba076c0a1012e00ec06280b71ce203dc00881c3079a0eec37a871505b2099493f80c30fd23b7c08c81010311031605b86190c56122205bc6190c561694029843f1de61242029c459002500ee01d8fe700a63f7c008851d1bda11c423f808d1e8d014e01d8fe700223f8c7ef851d009711dc6f6403b8c32188401d804b1d6216bc02383370c6a394a025c03b00220f341dd908107ae18d481582651ca6046c19b80ed1ec500ee00980c50c620f6c31381c30c560f341dd804b0ade18d413280530186019c21b80bd00764ae4001842725c622941f84053814203140258635079a0eec13280110ade004c31881bf0386020c3138619079218ac24880b7084e089c029815d0a3a1f3c6f68177104e048c42d405380a6004a05bc3db25724b8c0098011002a057428e87cf110a130a025c631008e0cdc31a83db0026004492f90230f9e2a2c20281771e9e005402580b6818b004430c81c30c5618841e683bb0b5e011c19b863504ca122406180c51ebe2a2c83d40c587b6004402383370b021e8c00e83c907860f341dd87cb1d823d6c28e8e8e812f02841e183bb012e0f0c1dd81e3014203dc1e183bb018a0bf43e140c5818a0eec30c8013014218842d981bf0386020c1e1835711de0b6408e818b1c1a11d20c5c011037e07040c583d712623bd40998f8c8317028407b81b0823b0eec1e1835700220f240df83cd03823c847c28eed1e8a04740998ae2818b004c05086190c4216cc0df81c3010603dc1e183bb002a348c1ab88ef05b205741eb927f25721fa43a18d99002606fc0e186190c4216cc041856f1fa63c847a2811d02b102860fb80c5077618d41e183cd01420d4413280ed8436011a050c1af0c56186424883d7002606fc0e18083079a0eec135801d07860d44059818b014203b40aa817918fd07de062801d07920eec31a83030022189c30c83c30c560f341a8804704ca07dc29e821b03161244076847f154d086e00981c30186019c01d80bd086e000c56783f283ef18d4008904120462e247ef41af803a0f241dd8303002241040d788d0831700746dc40ed879a0eec132801d07920c0c0088f471fa63f5c12a82e101d9031661486350026062c06283f707ea111c20283c307760d44023856f1ce2000441f885303ee143c2008217886641ea0fbc01d07920eec1818619038618ac1e682650912030c0cf8db8818b0f0c1dd8351008e18d430c81c30c560f341328489018603120c5c3bb0c6a004c1e6801904ca062c1e183bb06a2011c2b78e710142498c3db81f7038e3f8a0fbce710002214c77140c5803a004c738927f101a0f241dd830300221404062819f1e9e3cfc7a98a951ed5075e00384cf07ed067e45686190c56123c00881c11072380c089810f1689062e30c81c30c56228a0c4c011204e3f4c23d819b04b6320a05bcd23058d026e30c83bb05621b3438285108097070c0e0800700160152009ce91002500ee0e1801f0179004e025856f008e06fc1e183bb013611c401d801300d229dc03bcd6502d9004e00986270c32070c0df862b0c4211bc0438191000e4daa01dc09b08e2004c31586210076) (ReplayFast.packedGroup 6 0x314044808709163cac7888479198631d404b8a3f173e498c13c83690b6e4d340c680b115fa1db412b81350765031604f8f290106004400e86270c3218ac796853d0a3a02cc2458f2b08f23322059cf2900221474765809c813f020c01d80130c3218ac04f8069092237e2051c3d70022043c1fd409f8c3218ac043848b115a027a030c0110332018408781c3037e08fa030c1c3038207c40308284813b00ec0348b0300ed026e1ed927f101a1ff476481bf007615bc0b78337029606d47af80870afe15dc0cc8f7324d208cc1a7827107220bd411e8f5327de0b6c14f83110541020e01d80650106393401d8065038606fc04d816d0016413c05e407f807601940e1800b017e11c403f80108137020c2b7803d0136027400f833707ae028c0ef8f2a8147026c19b8087038607040c28011007a0f5c0ef8e14813f06fc10c81d100e601c45e5409d8076020c0328619038618ac723409b8076019430c81c3037e18ac0b5800b1c8d020e01d8065002600440e181bf079a0eec2048b0316a211c403b856f007a0f5c041816b000e002c00080bd07e620fc13284050c6a393c1fe4083802200ec0328b0300ee15bc01e83d716a211c420483370106009c04d851d1ca5026e6f6803c8107004401e803b00ca2d44238840903860f341dd80bd013a099203bc03b037e0f0c1dd807702dd00f6059803b0026070c0df800124c621b493380c501364104079803d010601a4794816b066e131c11984dd0476035c801409b81660004051403d807a41ec00880c50a32144c059800110a6026c76a803b0296070c0df81c1042e021c21a8447013e125c79482850c1201c44ff40c5807a02cc95c87410002214c04d850f0076052c0e181bf03824204116907b1f1a10cc22380a32082106404384dd013e04140a68f28816700ec0a583db045a39c2051c03d10da3e3405988530a1e031406880ed210213ac84480fb000e028c223821681f7004c7c680b301f60acc15b9003010e204a07dc0b31ce249fc406907b00760a7c19b812d18f503b63d4803a81a300f47c680b31ce24ae43a0809b0a1e00ec0098895098e422484080f51ab503167c680b31ce24ae43a0809b0026137444a84c72112140484040b38076052c11684c7007a004401d814b045a147c84683db1f1a02cc5a080b78c6a408a059c03b029608b427590890026137415982b70d4e400c40986651031028e00983f7118a13742639080813700ec00981c3037e026c050c08300320b3a04dc03d0022043c01d814b00260f0c1e68f29013608b41ed800110da02841258459114a2062050c01308b2066204dc011007a043c043907b1ce205440cc40979e561f4c21a8f2a807b00ec0a5803d199e08b201ec03d007606fc0fc80651d0a333c840403d8c32070c0df862b007a39c483d848b1eb600044298433088e021c04f8f290ae6085201ec03b007a03d409683371ce2077c83d403d8c320074313853d0c3218842d6804707860eec1a981c116fe004466d810d1c4e06fc61f81c31596011c01d86270c3218ac15482a3032237f404380fb1af201bc788403b807a00ec63e407b972e300a01dc03d0076004c0e181bf07860eec041807b218a3fcc8468f3907ae498c3db8f9f06ae011c1a38c6e80f7004c0df81c30106025c03d803b0c4e007430c8541002206fc0e084751262254c087896680f7004c0df81c30106025c931926700f6026c033803d0076189c00e86190a82004c3108459202222ec2d8407b807a025c848807b00260f0c310845b08b219b411b80d8812f00440098525012d01ee01d8fdf00f6004c04bcded11ca11c4202808d88b237e400283f2807b023401d8fdf00f600441eb8013007a189c00e86190a8202cc7f380a12572000420292e31f3a1b7c26e86c6811b00f401d8627003a18642a08011012e02cc05b90af211a1474051808c816f00ec313801d0c32150401e80970166019c0088013016e393c06840b78076189c00e86190a8200f404b80b300ce0044840851f2102004c667856f202102ce7b280f70165025e00981bf038600f40418011016e066c062809701da040421e8952820300f400981bf0386020c0628097013603b600880130a4a03466c08dec812f004c0df81c3007a020c01d8096818b004c0df81c3007a020c01d80c5012f42341eb8096818b00ec313801d0c32150401e800d1eca004c0df81c30106031484083db0135031601d8627003a18642a08011016e066c0e185251bda08bc2b98c86816f004401e803b0c4e007430c85411eb63dbc1eb85250eb24ae40008ded11ca49ac9718471080a012c7b184c509ba1b7c0048005002214940e181c100aa0342025cf650b4a0034222403d802600f42358228807b00ec008803d1fe63f7c7f185250095025e79c8f6f1f3e05e40aa403d9ce2007400980b7018a4ae43a0875924fe20343ee83c90c4e00ec04b850109ba18642a083c3079a0eec043803d020203b4726800d09b6046416b811b060e234c2168d8c82370044473815682333934002830d03b1040679c8101217d03b693580110a4a03b408c8f3f1e1a2ae47348f4a8233004429287d5150e20ea076c0110a4a426c3ea8f6a807b39c400980b7002203143ac926b24fe1fa404b85010076046401e90bf206603b44488f6a823300ec0088f211e7222440768f0c807b))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc5ba8c330e8e0dac18e83930429083e1978cbf1fe20e741b7804f0d0a1ae42c1861317a106fe1978e7d1af62e0c0df8a85270e01340168c45041e2b321d3c5c10b7e31121cfccb10c2d0de61d58c8e85930a8c1b7935a85371bd418d8419053618c428b42c5858a0b24027436791162aea1adc5a5087d0d664d5892b096e07921a9c45926fa21aa1a4c78f04b633343fb412d81b20d1c096433f865a241210ec1a508d6035412381c10cd500ee10e84210075005e00b82cc867b36dc92a889c8003003400280008677080410691a486732d3c0898b08861b4614186918c860716f41814335894e1baa193c10f0222329218fcb7d16ea1acc5a34311980230cc3598c3c861b146c8c4430b9d2246ca183c1bd037228a2181c49f07be113a17bc7350b060f1c30b415585ee0554208840d24190bf6139802f17f10bde87c92070412480217ac3d707aa48120abd0e302ae436a179c5e70bd23502178c56d066a160a177ccf7071e0e2c68642ed85da396c54f42ed806600bc5af42db8cee351c0f08e2485a319dc56442cf9a422c440188a4c827b03f409e42cb8bd234e2163c3950e6502561bc8094856b4b1c34b878b11910aa62b285171aa20ab214dc8ef02a61b32142c50109b109e60098067014212146fc420f84f2083a13dc4ad097602fa13bc485088109d686790cd17124352135c79111ad09a631185c2827b0c54088813c84cb1c6c9db84f281630dbc05842638dd221ec29442618bea12ac0294257891a17dc2fd84d483bb17e4080409b873207740ed83250135094e14e8805165d09266ff85670e62377a122c46b054905d626c84d70b1e14c4029416d82ea05b41b98f7c847f01a42d380c4847b0ca4360864f0d4508e644e847f0b0d08ce34f8d570bea117c00c886b06ca0fdc2b1937700a508be15188de80c747dc031912c845b08b42058902845b220c8fd42299fda191a113c411041a0f8210fd239043714e48f142198b4a13620c6c5e90319085e1b7839906cd08561608901062d083e070806f1cd9063e149818e83f30c4c0f082ee809306ec2e080fd009107de36d80330c7e2a620f9c38d0bde06ca0f8c3b5078209a20f2c28701cd040e15d829f100a040a0f1c4fd116d077e33390050cd502061fb808107dd07466a583af076205067e3814082ff0db40bf41c78bda126444b41c38372171c6d2831683830a4c32c8f74837f195435141b58dca014a0d8c10d062a04fa0d7c1b7093a02a40d4c5ef030d067e19a856d26a906662e884b300a5064625b803c831b1acc399418b8316063458a8113161d0636086810f1a2d062e6318af5022231720c4c74b041d06161c7873282f7096c8b7417786de0e6c027416f89f2014a02ec47704aa0172068c50101a105ae17282e1220505a68cb82092339059e2598d0682bb080c87f840b2201055e10190dc82ab43ec46e90f882a3080486c414d9d2246c209bd1cf23aa146c8e9412d8ffa1e1c0ac41238066037a08ec127025e00462b3801082370d1c3f240018a02000426b411986de013a000c00119cd04060008ce281f700046d740f380020bda076c00119d1035e000877481a300046b640c580021b0a05bc0010b9102ce0008d248163000417940af800211b2051c001049102860008502813f0004122409d80023f5204dc0011ea1025e00086048073000401c408980020f4a043c0010691020e00083be80ff00040d4407780020c7a030c0012719014e000835a809f00041ac4047800a110201ec0910a0900ee00d81d91a4e346c1fa86630cba18c42b2869d065e148a00ec24105260762009c0670af100461938148800300ec00981bf0386028401d801100d2000483d803b002201a403280011ebe18ac0418619037e0f341dd83d724c6122c9a68269115a096c44d817b015d000601d801100ca0f64000885300c2111c76093aa802300f400880470a3a018402983d70002214c0418447007606fc027833700ee343c00e9045086620f42b7807f1ea5007600e86190c4e12fc29e80110a3a0f5c93f87fd038606fc0e086c5172e290c0378232809f00f400880470a3a3b3a023c06100a600f41eb800110a6111c01d8087066e011c027856f0b5210cc84a408780c2111c01e805307ae0004429803b037e01dc7428cf9212901de0308053007a0f5c0008853088e01dc2b7843307ae49a430c862b09122d4412d8f5e807b00ec0df803d0ade05b407980f502de0cdc00880531d6249fc406904115762cec05b908c80a7014c030408380c2004c04184591e55020e0438f2d07b60184223803b01063ca400880871e5a0f6c0308447007606fc28e8001107a214c78684330ade01fe03f816c810f0184223803b037e022407a8f2b07b2021c470816c810f00ec0448f2b07b20184223808380ca3c34000885308f64eaa030c03b0106025c7868f5b07ae018404481f31ebd01867ad83d70022007431386191ec614f428e800110a6018404e856f02d101860df80871ebe026c030843300e601c45e740978106004404f8f290162025c796851d016620f479540979e520f5c763803b002218640e181bf0c560704044848b1e563c4423c809724fe00042b787fd10a605bc9d5833724d208cc0538a0d144e028c09b8369093e1f1a058c09f1e520f5c76380830076052c0088619038606d40df862b0382) (ReplayFast.packedGroup 6 0xde40c5807b067245043df913e8673085419c831d035505a60618169037e085419c83c901fa0f0c1e64169818601ec1db83cb00bb1d446e781792242017488f41578186016c0ab8169079206fc03d83b7876e2dbc65c8afc876f0edc07e8e8a8793085419c80fd173e289c0538bde82d3030c0b483c9037e085419c80fd079b2e540548a1e8793030c03d83c90797085407e833887931d446e7817922363724891416981860f0c0df816903150f0e10a8339015a02ac07e8a1882d3030c03d816905b604cc10a916302f2448a16dd10f21ee2a2c86b4169818605a419d82db040603f410a90d08677434c23f910082d3030c099820d041208548b3415786f2062c0ab833b02d10ec639086a107621ae438443bf8a8a0a221d8c01704821c843508667189a0ddc19786bf07610ef62a681c287630ec41a782cc877716fc38c42898e8e16fc14443b1802e090c1dc87210d420dc420c83350d7232fa1d5c61b0c4611ba1cfc70f0e1217dc2d7861d0b96199c0b3c28f0c2d04660b38118866b172c2d7861508dd0a561bb824701460d2c16642898dd6094438c41f7837a151c19a413d8a8a04f20dac6110b962f420c7c3a3007105f6189814583c207da09cc721051e021c027870f0e121ce439b85990272188c3418582827306d430b41238b9617cc02941198ad2108a070ccbf1fe21ce408c40178e4219a43508649002d034e7489168802f327c0be8cbf0b9615bc62687210e120dbc19b81230cd212d4350832f0d121bbc00b858304c2014c35586350c2e063c36086bf0bba168c2d0826f05120a5406181451e1e0a9c7aa83b300ee038409c81bf042a0ce40dd84e109ca03f40c287470e3223d447d88ff0f420d8c44b80d314320b1c51940d381a6127409f831d17690ce61688339198e029c6d84339815202ac64242d1956a0b4453642158f7628344fe80ad140106fe8ac915100ba455a09cc21509c2139403d80fd037e2e145c18b6f14221d1409c41bf86721d140df81130c1e281424e8b44837f27f45838afd027312740e1407b80f62b84089811115b1038606183db0dde0de410a80e100f614748ca81392289038619785830d5612d437785c101c2181c2a2854d0aa206fc58f8a1100de180a070c0530bba0e7c1ee80e0842b08541938aff02262d1a1cfc18b084611bc02d83ab00da055c301833b1fb2337a1bcd181230a01748c3414582fa32fc00b8721028a1c22162c5bf09ee4edc38c41859862315c33b8be881c303841d385c10b7e2e9c0898c0681c313dc437887910ee1e843ce88ff0e320b141bc839f01c2315c0c28c06873f2b5c0c28a8886f3358c0898c78858b35ec56680e11889005e39086a10dc6157c2b4856d0a86184c64f817d197e172c2b78709066e048c25f83db0cd2111c62682b30d121bbc00b82a31e1e0d3c1a58f5506be16bc162812908be116421d826f05260a2414a805b06f2089c3fc91c5102a44a2113d17f2316460c11390d886f3016c1d5807b042a0e9c18381cf05ef43948d991c3044e467a00bc7210d4215a464f817d197e3134384836f065e0bdc00b8379072718dc1664379993e172c3908669096a0e4a17bc56906de19a419783f5073e0b32107c3a7060d05f664f87210cd212d43508c4d02fa172c2fb80530dca1b8c1bc41b1a1e247348f5822723c105f664f87210cd212d41978ff106de0e74027868502fa1ae45e8417d8c260bda0bdcc890c2d048e39086690d421924091870f0e121ae41bc4123989a0dbc19b87210d4219a432481230a1e327c25a867f0d9e0cbc377820f0ade172c3828f550362106415182a7069e0d2c027829305120a541d9812906be030c1d8817b231247a48e3915b0f1e096c3fb87fd0e7a22ac3c38643204219e40ad81590a8e1264359817d0c1d05ee287818b076a044c088858315ee18d40bd43b18a1e10642b787210d42313419786ef07622b841da80530b0617742d0863506d60edc19c8b47140a2d145a68745093a15140e143b781fa0c9a1dac5430ad20eaa1afc5cb0bea0d7a1d9cd111f76101a1d8c419018604a48ad918904b62c846c580fd17ad06c664f8c4d0e421a84334820f06de192419782cd028a3e541cf418d831a1e9c0d88af30cee2b7a0c6c5eb0f424fbc0c681b3015a2faa1d5c3ab0226044457e8afb15b20ea458343ab95c20eac2f5810f06722d0c5a28b4d0e8a0ebe24c81c28757328c6508cad0753179c24c874703850e7e2e584b50c2e0a4c0d2839388de16ac1cf4145993e172c626836f0e421a843348649096a014c2d1839e8247327c3908669096a1a84626832f041e15bc2e5812304c2022402985a30bee17cc2d0870906de3d5432485830c6a185c0c786c104de0a2414a839f01860cdc37782a700ee051410a836b072603f46238be30cee30b21c9cb2916922c540bdc1e102f50dae8d191b700ba46ea091cc4d0e421a84334820f0e421a84371855f0ad215b43728543193e172c33484b50d121bbc1bc87091eaa048c30b4307837203f45b08b8517062dbc3a28719038e23fa091c26f05260a2414a8215074e048c73e8d7b170635345668c45063a00d4037836901fa4b32091c7470e3223ec47e89010ec61dbc279812315da2f3c5dc8be303760dac18e82c10726311a091c0fd16c22c7c5088b1500de129c09142159d4e0c1c7548d771a86)) (q (ReplayFast.packedGroup 6 0x1c843508c4d065e01242c186131789020e39086a1189a0cbc02485830c46186c6b58bbb0cce005c3848cbf02ca0a54041843706be0d842374083989a1c84350832f002e199c0248bbb0b06186c3098709197e35ac0b2829502ae15bc19b854305e2111c15986890dde020c07c83b904de0904141828b051a0dc402d8419054616bc09480c325ba10ec0aa8227028a05dc0c2818d036603f410a915b0ff245520d9c2ed21da218c875418d831a34543598d46831b0bcc07e81a50d662c3a0c2c311036206141778bb514362ec45c88adb006206320d8cbfd0d66308a0c2c63f174a30bc62881b70bde12641df4177a062472440a912a828b05dc1078aed17722f8c5158c031882307418e814482ef016c6a182ed1ce63a8c31f90ee82ab150c1da807b031605541d3830702ed05560aa831e82ef333c8cd91bf041a438207cc083189a1c84350832f002e199c0248bbb0b061c2465f8d6b02ca0a540ab856f066e0bc422383770d9e0acc377804f01620d2c094824b072607541d5804b087603e40078177076a01ec0d5818503621324432886710da23343db86b518260ba40d986ed25c246a20d9d11d004e44ba0d8d13302f246b20c2c18523e106ae1728ca8830b2cd48c887ff23d905de0bb880d053e18bc8eb417785863f848ee4083989a1c84350832f002e199c0248bbb0b06186c3098709197e35ac0b2815705e2111c1bb82370566020c0bb804f01620d2c09491cb04ce47620bbc2b307720904145828d06e2016c20c82a30b5e04a496e81b082cb32fc3908709189a005c1bb86a1065e16ac1a780870726090c1d5415782ca0f3a041c7210e1232fc08586a1189a0cbc02485830c26188c30d8d6b17760bc43338447002e0ddc0ab83b904860904141828b051a336402d807b010616ac1a7839308dd020e06182b306e210642d792dd01060bda0abc7210e12042c3118c4d002e0ddc350832f009e021c058834b00f60e4c14a824b0756055c0ea804b007a039c07c8d2282af1c843848c4d0d420cbc0bb80c3010e0c2c041c3cb224a05e48b240498e42199c2238c4d002e0ddc350832f0c6a1b8c1d88157009e1cdc3848cbf066e0d340588177069615bc2e58261079e4f2402485af010602bc0298edb072612dc25186bf080e016c0b483b306f208543d18707045a464a024cc4d0e421a8419780170c6a199c37183b102ae4f241bb804f0e6e1c241a683cf197e172c130817701620e0c35586890dde17742f98049017606241108119035615140c281b90b8207e40d98cf11bba3b0c056874b093606a20d9c7450e66242448587650f32225c2968473093606cc67541f99c363a846dd87330ee607e208cc545077623d43d093ef282e21ec3998281023206dc08981b3051214b40fc84731b7904663a38ba919da046466842818e8e387460481191c6908861bb832f009e0e0c3448407021608841dd88f50f424fbc3998e9719c2373405681b28443372c75c86771d2905f6140817c81b70eec30188fd185a2f8c5158ba3183a1dbc0568273094e036a0c4c377065e013c1c181ab04420c4c1638733187a37147578ead06da07e43ae81b903110b1e483890904a21d740fc8be1062e370a110ce251b1619dc70941ab8216101a05dc1a3034a1ccc483890b04a21e641dd8d4d1a3a31a405d8d3f022607ca0d2cd4f1ab235046aa8bbf0a8a1d1c08cc49b0385012662687210d42005c1bb832f0cce1b8c1d88157009e1cdc65f8709069a17cc2ee86150c6a4f241e785cb04c205dc05883830d561a2437781190092068c09e87331a9e2c646ac8d411aaa152c0dd81aa827b241c484825106c60eec6a68185162e04f468e41a39a8e340433b8d3680931aac37781a5037601240168035005e2a140c88aa1153a2aa4552833905a1012618e8049044204fc3d387a10e6632bc0d18c8c8443152c2a88cd280930c740248221058e24241b1813f0a9615447454221863a3a5c6de8e1d0a96068a024c31d0442012405681b30f9a0d8c3ae813f03f2152c2a88e1e80932fac6ee8dc51bb21d1c2a8849b00910886163867712120d8c09f854b0aa236fa0d2c1a515be2ba433b8af2834b0edc0d28b270cee2df20d2c1b90b82069419382210a8a2e1433b8b28876f2dcc592867316e10c9e24d8b8d0cee2caa110c2890c1e2e3a0d2c3b71601046662687210d42005c1bb832f0cce1b8c1d88157009e1cdc65f8709069a17cc2ee861502ee0f3c2e58261016218d434486ef00f606e408c803d012200b480c846f03160f740ae81a5064e08841dbcb07160a2bf419cc49b077d0c9e5c08b290cea2dba110c1130a8a2d145a68b4b0357126c14441a5968e2dd40898afe82bb0c740d5832702ab334c0868e1e8233005c62683770e421a84197804f0e120d341e780b100f632fc2e5826102ee0cdc34480c3076e085408c8db5034a07540c5846f07ea0f74213802d06710466125822108d6062c08c805b0e0e055401a815d05b50ede62687210d420cbc3848177002e0ddc027834d079e32fc2b780b1088e0ece0618129066e08dc14a81690f92451a1d8c45708ba014c2d08735197d055e00b8283051a0a2c120824307721c8435086e30c6a199c11b8c4d0d120ec41ee846708c2014c39a8709197e0cdc2b785a304c2048c1e7837101860a8c15380770766055c213802d02d2) (q (ReplayFast.packedGroup 6 0x193c3288083088e08dc34486ef01c209bc121824101da11bc1ee83f51132000c00380951a2204bc0de815111f601ec3b185c7044a070c0d082ed04020b1427a91990a9a1f3a0d0d0df1c16432a076ccbf0e52134c39086670d42012437286e1036a02ec626832f002e00e40d780c303221d1c19b8633015e193c3288083046e1a2437792dd14ee03b41e780050012003402b812f1a2206f4480815100f606e41b68225037e070c0ff8201058240d486582e7034209741cb92b8838746845459140837f44fc17a889a82a346040a8917e837b16e41dd817f186906ce0dc874703860efc2a38e74835f12dc146803d0122039c44c824708dd064662687210d420cbc00b803900921b8431980af0c9e199c37281b5017619440418191034d063613f81a50d0222f43cd818c834f39bc70d8dbb157a05f474d419180921c84350864f0cce1b9437081b501761944041863903223a045698eb31d56375c2a68499006609f405585d9074a03720c8c7210d420124370864f0cce1b940da80bb0ca2020c31c8191034b19d4539419184fe04dc45e879b0936063633a8dc31b9636b42a280330bb1051638785f70e1104de24d8680817712ac1308061197d020e39086a100921b9437086390cce313400b832f0d121bbc041864f036a04dc3848cbf0072055c09185f3092a12dc2a0810b017504de31c86ef031e17ec35480530a82342424a84b702160f3c05dc0bb0bfe04dc45a82510e3234fc2f78c68826f04dc2f78a510c5234ea09bcc670f5e316a05dc0bb176a34ac5288d3b1a6e34fc2e3854d0cad02ee09b80bb034904de0a28d00817703e41dd828911ea15349f78c5f19f63f0c527408380921c84350864f0e421a8402486e50dc2199c626832f0c6602bc0da808308ae04dc02985a1088a0024006812f080d020e3908c4d0d420cbc33380170d121bbc0418495096e02ec0c780f9032234e46318d2f1a8635342f7818c832306442f385eb18c106460c883bf1a7e06966a986751a1506466808d37028b19d46a240f9836e06f451a40bb8106125407c80490e423134350832f0dc218cc0578667002e1a2437787090072055c177819105e602ec0a28747034a1acc5d88d13077a34520d2c1a51a8d064669c8d4f0ce235220c6c54d0511020e024808301f21c8433386e1036a3134350832f0dca005c02985f70e120a5423741459ab21acc68e40838e423134350832f00921b8431980af0cce005c44c8191010503e602487210cce1b840da8c4d0d420cbc31980af002e32fc7f88bd1073a185407080a3051a11bc44c80839a22062c04140af845e237c1cc8304810704dc02486330e421b8433380170d42313419786ef025202bc3848cbf066e15bc0ab81450072020c06181be8107029407c808280730e6c01c40f98d1203e20a2c0170e42199c0578709197e055c2b78337025204dc02486330d4231341978d0909ae0a54006800b017e0de40908168815f04a402d8137009218cc39086a10dca199c00b8c4d065e1a24377818f0186051420c8d0909a60f3c2b785f7015e063410a8a530a9606cc10781a71f2e09548e8418d8e9a06fa0a2cc4d0e421a841978017031e030c0948137009218cc3708667088e08dc34486ef0106026407c915909be455a09bc0490c661c8435086e50dc2199c2238c4d002e0ddc19782b30d121bbc96e845708ba012c53b8053079e168465f8ff101c211140c7873904820a34004800d00ce0d44093822f0316020c07c913d229e456c8aa84e90bc503e610a8a530a960c340d980fd04be3402041d151026e294a024c7210cce313400b83770d420cbc34486ef0092160c1788bbb1ad6188c30985430106063c07c818d0726051422f804b14ee0f3c13381af2032016c0d98bd10b0a1c1406183a10252062c10782cf034e096c3a6420fa1ce43240bc90d8835f0f3c0fe805b035e083c0dd80350502088416182a30bce126414481d115a50a8e61782a31d3507460dd85e7051231446eb85c101fa02ac0e842c398823acc151c76b15660c5a110cac5186e3aac7518e8d094e1d1c1104281806a18fc7489108841f07f402d8155094e083c5758b7716f62dd45b6874b0443179c0e1420f894e06f41108b8b1702083c5b842218066129c13e81bd0e9618fc36d9115222643dc88488bd09c601143cd889701ba105c2bd847d261106be1e781af02aa2d7c5b38b6116ca2d740de822084cf0a3401e80e7048f007c6f241af83760f3c11381411cea2a7c7398e671cee369c65d874b0b8e06ba0a0c5c101fa05045528e791d0239ac6d48cc10e8e06be1c8810f035d05063a5814114ce2a7451d849b072202b455081bb0bce043c0c3414184fe0c740178c8109520502113ca25183e306460e8c210442306a0c6cc4d0e421a8419780830092160c3098bc503190886254820f8bce0efa0c6c7210cce005c6268f0f0d4201245dd832f0106160c309861b06ee1c3c0c6845f1912092a0fccb6701fa39da0d9cbb51766286c5db8bb9177a179c24c81bd0511063620c85af045e4eba0c2c0fd15822ad45638a9f0bce0eba0bbca2f01fa2b120b2c31701fa3aaa0aaca1113f6283450483a9142d03e639080491ad631343508bbb065e160c333801701f21c3c21b814508320e7c46f93ae828b313400b83770e421a8419783930756091c16640f98106) (ReplayFast.packedGroup 6 0x21bc43a93ef18d6036c6758e3303e602a4569406b8a9a05ac740405d8b8206e4036836d062e0c4c13288f50c0215349f78a8319423f0c6c3402b8e423134350832f00921b8431980af0cce06d4372802f028a014c22b870f1e2e125438486d90706005c05d818f035e193c32880830c721bbc015803986ee0cbc16684071a220754967402b81861a2402d81290056017401c81bb063a01ac03681a702fa06440a0818d006a2b4c0e88eb280db1d1c1b6831711fa240463582c101b609cc13e8a7080d701ec0514039842a00e4022405d812a057c1e74039807209f401988fd077605fc5754045834e2e2c33a8b2c807305545088545141d00be3908c4d0d420cbc02486e10c6602bc32786670dca06d405d80170ca2020c31c83770d121bbc01c81af00da0264035802f073a1c142c2809f009e1774806826f054e01dc203805b01be011410a805d18d600cc06d8a1480bb23f444381bd170e05f45788b07170616d4260814f0b1500ce3b78c6b01ba036c0198b64808b037c06181bb00ba03b402281a7037a23f463580db05463a32022c33b008a036c07081e10231011645e88b5008a094406e82fd037a02a464540ed82ee036c45a8251037a06940d340df8c1a182c30380ed02aa061402e80df145103b625384a9093a39aa017c06b189a1c84350832f002e01b414a86670132012437286e1036a02ec01c81af066e18cc057864f0ca2020c31c8689197e15bc010802f092a014c2d185a1025205a206fc60d01fa089c252849905450176176803501fa089a017c099065e00e41bb86ef01da09fc06d80df117e22d468f8251042a0c7402e82cd038a084c1768035005e0eec554405da75e0d2c377832f00720264076827f01be08542b78295066e027c8068297054e047c30a85a108de01741ee807b0266057208fc05308ae4e0a076c0ed04fa09cc0bb8a008043101c688802100ae001c03b40ed81c203b408cc11917cd03b618981e101da30bc33b8c5281db03b447d83c504220bb407e8b8117162dc42f381b281c32d2c71080fd180901ae62687210d420cbc00b806d052a199c04c837700921b9437081b5017600e40d783370c6602bc3278651010618e434486ef01c232fc2b781230be6125422b853b0a823424268810b00d6027c027900d04de0a5c02e41199b8203f459540ed82ca05fc5c540df8e9603b406d81b9117a22d4128817f034e05f40fc819101fa17040e38b8e80bb030c05181b9010e03f42e0811f034e01740a882150e9604dc68888b3117a22fc0169417008a055c08c831303720bac0f082c114e6060c06f41579c1e38e42a681c6823f06e43a3836d062e23f44808c6b01b6047c16083131c6a385c6c7411f823238d41ca8caa82330e2c1c6838f191901ae0858039066e0ddc377834b059a030c0ea806b001e047c0518119010f05f418b88f511fa4fbc63580db010d046606180fd042a01741db40e18bf62f12036c0490e421b8403680e1197e17ec5e840e180da1c843508c4d065e005c33380490dca1b840da80bb007206bc31980af0c9e194404186390d121bbc09185f30e0a055c24a853b0a8212fc08580e10232069c0c4817c832315442a68b6682fb39dc7558e23158e05f46e1418983721a242e0815104fe04dc45e887709e615340b5c6751b5905466758e8115a6375c7618391015215343a281a88233042c2e3831711ea23ec47e93ef0ec631ac06d808709e618042a68aa51b523f0c66040879d1a335c71080871589038608580e081db1a0445e88b5008a094408c83bb01da069a08cca2905da0372076c67118ad038634480a3814603840d38c510cea2fa2070c3bb186e30ac33a8be0814723d447e93ef18d6028c06dc27f0d01028e6178c05174a28bc043c0a903e501b639086a1189a0cbc00b866700921b9437081b5017600e40d783370c6602bc32786510c721a24377819100da125430a846108ae11945e884a30e0a055c05180db06220eec47e8c6b01c2021c137868118a630143598c4081c315bc2d79383000e002c0788057033e01ec1bc40db8e42199c35080490dca1b840da80bb189a0cbc00b8039035e01b422b80c30c2a2f442b781910e8e0cdc32786330ca2020c22382370d121bbc0dc836d062e0894480814b0b5e4e0c20c8007001603c48068057013e0de40d083830386081c10282c081471c8433386a100921b9437081b5017631341978017035e030c5e88633015e193c3288083088e08dc34480db234e028c112814b0b5e4e0c25f8419000e002c5fb91af2296209402b816b1895028e06180a322f648e412f847b17bd028e06180a322fa11dc1c38a27185e2ffc0be8bde81b7180c898913b224a028e12f847f17bd01b639086a1189a0cbc00b866700921b9437081b5017600e40d781910c6602bc327865101061a2437780530bba03842fb85a102ae03b444c805b08de01b40518243070605440c4811901b50546301874706220eec2df80db11fa09440d88c6b0db607dc51740ed802e1c8433380e102ae012437081b50d421b9402985a10b4602242b780bb189a0cbc01c81af0186064419b8633015e193c3288083088e08dc34482951a220cd4094863702a201ec0d0836b0c060f6c0e788252295038639086670d42012437286e1036a02ec626832f002e00e40d780530186064419b8633015e)))) (q (q (ReplayFast.packedGroup 6 0xde02a86cf07aa0f5c1ec9223128201b44a283ef07ee20642de8405002a482488580931286125c227885d117a025491a820d0c8e1b9c01b40958c72196c32a893501b6252a049c81f00fd01b64a080550d9e0f641eb907920fa0f54911804f09fa01b44a1807f0bf204541f980d500a60404498407781260e04337406d892e0f641ea83db0a1e137427e84cb129216dc2f0844f10aa1d4c3a786eb0b12052c0a4810512621e5c0c9806d0ab101561ec83d720f241f41ea922307b6253402a923700ee13f42658949012a25042db80df022a250c2f08497089e21543a785890293053c499411587aa0f5c1ec9223009e01fc2fc80d500a644dc2588071121d037e4a084cb129213f426e804f020a24c43cb82bf01be250c03f85f907e60354029810181260e04257866e81bf16dc1ec83d507b60f5c28785e1092e113c42a875310be1d3c37584830b121b4c10f819b022902564a6805500ee132c4a484dd07b20f5c91b83d5244641e483e850f07da11841f3810103ba24fc2ee85350bf648e429b89430aa6254436891e309321abc2098117108a1e7c38592f10b76041203bc3d907ae48dc1ea9223128a1a2c347894f127601dc2eb846b1b3a44dc1c08d09126205e48fb407786f60fdc40c800705a60b5c378832300ee0ac202ac3d507ae0f6491180d1002e1404350872500aa0fbc45b81d7128217cc2d98823009244dc1c0890f00e224c202ac3d507ae0f64911804f08d6118489b8381024624c414281791619013e1ec83d507b60f5c31185430aba157c2ad856100aa0fd406a863707de005422c9137221646d491985330a62478c91c8133128a24fc04a86a10cbe19941c0894b126e24c4027806f126a37444874095929a0f641eb83db246648dc368868b0d1e48d44a7893b0cbe0dec169865d01be0b5a02ac6130c360f541ed83d70946489402a80390ade169404a80a507ae0f5491683db244a14c4915853323b6418482e85610ab615742a1850f19221cac4f489ed13ba254424c898507b20f5c2f7810d090605c442f88cf0dd223b42df86f8812b0f5c1ea84a307b64894309861b00aa00e42d2922d012a47cc298922b0a66476c8ba819b1922072202ac0950946184c02a83d707aa128c1ed92250ab616749168531245614cc8ed85610aba150c1ec8c910e5627844f689dd12a2127c18185bd10b21d7c3b18415026613c204ac3d507ae0f6c9128095094501561ea83d707b648942998531245610dc6f3921908be47cc02a9229029232cc908414987ae0f541ed92250a6248ac2af861b07ae0f548f99135032646c43198179244e1b444b6405587ae0f548f983db244a14cc8ed853124560b942ad855f17a248b464886a5068a1cac4e4821713a900e634f83d507ae111421f80050012019c034811f08ae116401c855d0ac201540c98149226a47cc8ba91b101960c020a4c3d507ae441200bc501002d051600d809a8283119c27e8591116d04f602980890a6e136a09cc67f0cd504de158836f0559028e2cd80a2823f117422b80528233284c1a3834323d903e6033845906a640441fb937704f2142a077c561024503b6222861e8123024434340e5865a0522070c5e707f2151c13140df864a0cac37a40dd85660af4352923e81a7002c00387810f0601e44758104819b0d1c1a440bb90f6149a057c2e314c5028e2c78052813f08340e5409d862a05ca04ccf2f1025025607a823e810f140445b401d80360072041c5cb04c101ee2b1819880ef17343be405d81de00a417d812a805f002c003800d018e02fc02e802f1a0501b620280d480d712ec072405d8016003413d8d04809f129431f86db1c22104a024c55d0976014a022c25522d500e6029856101ce0394148809c806700ac90f80cd240500be25b83f2805700ac15b82b9237100ae40b91988043022426d40178e421a8400b802b051e00843248fe88043313400b802b051e1c84350832f06ee013c02280b1005e008425e86490c2d00be00b87210d4200ac14786551ee900863908c4d002e0ddc350832f00560a3c0278033005e01240618045073a32fc1c18663046e1a2437786170072187424a86230d5618d49e480f90d7e0a547aa8021031604a40d1813d00ba01ac03687330cee0b2a036cd4f1ab20bcc1df406b99fa2eb40388a4a80bb446419e912680931c8435086490055011639087090e6e192401cc6170c46160a019c3a307361c22017c0c303fa005c015866307de31341bb87210d420cbc147804f027208dc34486490c2e187431185830c6a1cdc35f8709197e0cdc1a5856f052a3d541668021025200cc01784a302d20de401c83b3228e445c2259142807307f402d82150f461c1c01c822d21e500be09481fd00b6075406183ef046e0d6c0228215005e012410480350472473a024d03511b643a2017c215005e0f2c3838039029a102c0ae404581a6082413a4033818607f402d812900660b6c01c821522e645c45c49162807300d43834033a1de45748ef91e5081a08e2017cf5500f500ae62680170e421a8419786890dde199c02486390dc21b940da80bb0ca2020c319864f015e00bc3878709028a063c36c8053035e0e0c24a84571e2e00ac3548541097e342408583cf0146021c0dc805d01fa00e410a804500da0c5c1d6831311fa00cc502405d8b8201740d3806b09e6) (q (ReplayFast.packedGroup 6 0x24a44f180a912f9025604a8341068e488204ad1ef068647fa043c095087215e4043409b8a02134a04ac087090e10dc238800907aa0f6c1eb922522ea0c6c90c84db01e203d48ed8a8123e5021e21c843700120f541ed83d708b2489422f845d023e021c062409387aa0f5c8d8922b245a44d48f9819302f20d1402a8f8f12b9021e1ea83d7226a0f6c912831b243203d48d8819323e605e44b384d307aa0f5c1ed9225236203d48f9817901e2476c22384dd00f6159c27d8931245204cc0888851220a034c406408192962544339893880df02ec42040598556135202ac96712e21ab44b6404f8966108a024c0390cba489a023c98512e2053c4f94039807227d44ed863f132500e601c89890c76264201cc6410c7a2762015c3d707b247dc8da9137032605e44a94017802e01bc038899c802f258403989568013013c1ec83d507b60f5c00492252466116401b853b046644e401591f900d240446fc859700a601fc01d8017007e12bc258910d0a1645e496e80cb0c621a644968921125e18ec91e402b80120f5c1ed83d5244a0f649198459006e08cc89c804f0a7600ac0468441087e001403383f726ee45e40598635009200ec090825b010a4432015c00907aa0f5c1ed922507b248cc22c8037005600140338365092100ae00483d707b60f5491283d92466116401b8233227246dc0bc814b2022025c2b7920b047604b49208595032600aa01bc5f30bf210fa015c04f001214ec1eb83db24160f6491983d5244a11643188635247a4854101895503a6088c96e8015007603ec1fb400987aa0f5c004802b006e115c01f803922e9010e4e6891f00e2257201fc06704ed00e61ea800900560f5c01b8ff923e600fc8ed8039066e0d1c1a0922d243216943888fb10fe100e6004802b07aa0f5c29c922b006e3fe48f984570c2a1874021803908e20334916859d17a21dc2021c3d7001200ac1ea856f0b4a48b43c787fb07a21cac37e403f87aa002401583d7006e3fe48f984570c2a1874027810b033615040218979007e00e41ad856f09a20b5460986350f6a1d0c90892530ff6206a01fc47104b600fa021c3d507ae0cdc1a38341245a48642d286c90e2100de004802b009e0f541eb80a30d3e00dc22e811f01ae17e42fd85370efe003403391db23e645d40cd897f130a010c02383370dee1c44916404787ae0f548f9819b226a25e469e895302f246c2021c3d50de2086416a811912f100de004804f0146110c21f80670bf21242015c04f08b200ac051843f0bf2078c029402b88b2187430a8017099603cc01c800500fe21aa00bc3ef07ee12b40234009809e0f641ea83d72446002400b849508c200ec88582f900560fbc1fb8819095a106c25d8051000a000c00c9209246a02fc89b820d22ee032c48a402b87ae0f64885813120f241f41ea922309ba132c2808e072052409491b91b51a22042c37a830f0662087c90e8d27112a0aec90487410f0626fc4d8898712ea270c4db87db118e0b7c10585e50da616dc9c78e010d2d005e00483d507ae0f64911804f0a1e005c26684fd0a02014c29a92390a6e092470380552439005e00481ed07ae0f648da83d52446013c00b80811032226490481432216039408585370dea18cc10f8093243a484c01580ae802f00241ea83d707b2488c027850f08ce03bc02986f10a6a48e429b921d0086101c438832d0d4a0152004c3d707b246d4004803707aa0f5c1ec922300b2034400b85012476024c230803b010e442c2688133043e478c04a8ea5024902561eb83d907aa488c23083f70032187439589ed01fe03f44e2838912e1024e1eb83d907aa488c00b923b0a02013c029846908ce1c9489b8081010e1b8426885cf0b2648e412b91f70e5605e44b84059801200dc1ea83d707b2488c027923700b2024c029814108ce48ec04083f71032226400180072412442c15e8133043e478c04a82d91d4a298c90982fb0e560b4c4e2409587b20f5c1ea92231132442c099812523c5024e1ea83d707b2488c230803b07de20648858405083648240999235041a0af404f821f0da208a202cc3d907ae48dc004803707aa488c02784dd09fa132c029849508c200ec88581330276087c10d805908361a0c68d92090c6619ac33382bd242608dc38986bb113d01661ec83d7246e41e483e804f07aa48d4368851513e2277c2db844f0ea61bac2f289828077118420e930e801300dc1ea83d707b2488c027850f0c22185429a85f30bf648e429b91e3012613342809237236a04cc8858055243a002408682e9130a484c35786330552260a004c3d507ae0f649118015236a1374004923505521b443ca89c711961c9c34a82b3057a0abc04d920880130f541eb83d9244600548da8421054a0914319803b226e484c90482bd148a07f402d80590012007c0b6917703ca47dc0c9825f02f2256202ac3d707b246d491b91e307aa488c14b82e50576015491a863300760c2416989b081270f541eb83d924461bc490e82e5236a04cc8858899246a015491b801709b206ac07a808107ae0f6491d921d23ee0d148da83d5244611ac89b838105aa01b60bc895c80ab1eac428403787ae0f648da83d507ae0f64911804f0a1e0154367803708ce118402981230a6a48e429b91e300da0ba41729213243a1bc407b8633055101b608b826b0d69) (ReplayFast.packedGroup 6 0xf641ed83d72465000600783d907b60f5c919800f0022012c016800108d60f641eb921d0a0248dc8da82bb09ba478c89b804d07b20f5c01782e1009f18d4909402f85760f641eb802e809b0f5c1ec91e3243a48e4172802f84a60a74885880d007a1e0c96391f68003002402583190012012c0008421005d010604484d280030f6400783d70096002402092371ab603d48fb809b0b9646d40688001096600b48f1846b226e064c027817912ce254c05f810f009a24c2020c00f07b20f5c02583e90966004490e8009008211ac233804f083e4e4c02fc3d907ae47dc89b8689246a46d40c98179057625944ad87c112da1a2c368834112de48e44ae8d9d0e020b24366404f89ae003468240418016135a017c4d708d600ba016c0410c2a00b2020c04b001203c402784610081013e2e585d109a90106078805309f2135a016c011009600241ec800f07ae03c46ad9237243a00943088613027a049c097923b02620b6401688e9049a392a016c3d907ae4874032805f23ee44dc04a91b502f2040a008c00f07b20f541eb92230022118407b84ed00120122008c04f0082033c93e801f00120044016404f88c2017c027800f07b20f5c004831b083215bc27c808923ee44dc8da923b02f20d1c0618159049a1d0c3fd8234809f003c22383d907ae032425b804b009e019402f8009063610642b784f9011247dc89b91b5247605e41a38159256601e2027c4b701ee13b40258041019e49f400f800900220124016404b801e128a024c31b0832167c0b7404187da002420c403d802a38aa016c3d9001e0f5c88591e323ee128c07b84ed236a11ac0999137032605e4498400f8012021c05d800f007a0c6c20c802d018612dc05185650012021c05d803d0636166c20c807b005a116400780c3096e03dc02580490082348c6ab8dd080830a4425b808b008203aa025c08701760024007803d063610ec01680c3018e007c6ab845280930f541eb8048805b11641ea83d722ea00b401e8009010e02ec3bf831b0b36106403d80f707b60f5c02589e312f6275c2f581b70722029c2a38925096e0244051899f1bb61594138894313ce043c3a483210a522204160835d06d2023c4b1404b805a021c05780ad0cea26046ab880e805b00f4004808701760c6c2cd841900f603dc007845907aa0f6c1eb89a7135225cc4d185eb0a8e126402580a9123212dc0518ddb0aca24e44d7810f064214a4440887f0f62211409f8413005a18ec1ff89ac80970f541eb9174807b003c04380090176012c3bf845907aa00f408c82d5009d02be05680ab1225015633b867513ed013e1ea83d712f226844e780ad22e900f600780870186019c0078087001202ec025877f08b20f541eb84b711d2031c001801f004e47cc91691052432476c01e9211068a0b84150880724a6079c0fe820103b24812007c087001202ec025877f08b20f541eb804f23e648b40578067018a12dc68180b50116033c90c834501a601544e889790226003c07891da818b02bc033845907ae0f5404380090176012c916877f23e6031406b80df05b209341ea83d71ca21fdc92981e901b5037e07b88ef026e4d4a06bc3d507ae48b48f99219068a015416c80d724220b848ed80f11b35035e1ea83d7243247cc916834500aa0b6401382d513a224f408891db01e204aa062c0c5015e019c0528459010e002405d804b07aa0f5c916877f23e6013c1ec80112432034c1a289cf13a2179c24e848310c21d9402a80d701b72a3490840d787b60f5c17182e10a5d004607b84192052004415640d380961dfc16a40c588b2021c00480bb00960f541eb922d0efe47cc06982d50176002406280f70636376c2cd811e81a70d1c48f40c5810e11640578067001224a448783d507ae02fc4898025021e476a057c459010e002405d804b07aa0f5c916877f23e6013c1269175019603142598625084a10642b59219068a02bc06b8913121e066c06991db258a2474078812703ea484206bc009010e013c065845907aa0f5c8ba80bb0efe031431280af23e6012c916841924320d1425984250ad6033402a80d387aa0f5c16c81110252476a062c04f01960312066c9330152250a065c4b701d103160438d570012021c22c83d507ae45d4057804f220a02ec025922d0efe47cc830905d049a0f6c89a80cb124224944898499033603842ba818106b224440f8901c8127003426d4055849a09b2027c02d009e115c02a406f87b60f5c2f3852680ab116404380090176012c1ea83d7245a1dfc8f9906120ba117c22e80930c26150c38e80550832134c90c856f068a01bc16a89ce80df01bc16a89ca80df0f541eb8499082a2104422887b00de27bc4f589d10e5a0e6c1aa870b06e60dd41d3406f87b60f5c2f385290a4e1cac1b340558a860f541eb913523e60f6c2b291b1032605e44b1896712be01542f3849900de1052049c459010e002405d804b07aa0f5c916877f23e6418482e811f0146177418d809505aa272c4e789d313a2151c24c84150aea2302027c24d010e002405d845908be117404984d301da158c033804f0c660482049c459010e002405d804b07aa0f5c916877f23e612cc2cd80a300f615a420c9219068a0314078809323b618d49ca9210818b0f541eb8419243205d404940bb87aa0f6c22c83d7244902ce27c80a2815f))) (q (ReplayFast.packedGroup 6 0x12b425883f301aa0fbc48d913700ee01c44ad402987b20f5c01f8009004a00ec009841904aa484c0148e0720520a62014c3d907ae095490980090026106426e831b007e009401d910b0032482400088bb246e46d415e8003049a01748f18133165e02043a081530fb624f411581cc804f0f641eb803f0012009401d910b003248240008013117648dc8da82bd0006270416984192052252c09991e300ba00aa012c01907b20f5c9048001007e004c45d9237236a0af4001802513820b4c18d841909fa13e402980b70bea01544f2402580320f641eb9209000200fc00988bb246e46d415e86750ce600944dc89e905a60c6c20c84f9016d009600c83d907ae4824000803f002622ec91b91b5057a329c24489c50bea0c6c16940198026000c01f800107b20f5c00d8d1b103213f42b18019236a087489b825504b6484c8bb8027272647dc0c9817912d619d4339896312e212b40304019807e000440c801300362314001802d1ac1004e1eb83db07b248cc001803f25ba00641ec83db07ae48cc001803f000219ac1bf825b22f2019c0098097046603e4905824b002a0ee4145910d0c6618d491e8585041a26443398994802f0dfc0f54007802e248c4888075122d000e003800300330f6c1eb80248007001c0148005000600fc00a801908a60114023804107d6000401b807f1171011e12683d907ae011a022c03f0052005400c845300060014003824d07b20f5c0228047a426097c05e9176808b00fc01480150032114c0018005000e00041ed83d707de01042578044808309341eb80c10081011680880b3004900a601f800107e6001c1ec83d7005200ae12a92128053000401f83f70972001c1eb8045005600a2022c0670083096c022402b8af200fa014c563007e0f6c1eb805309fa009612a9214800f002401f800107b60f5c0128029000a006400a801b08a618cc2218441095e3fa42fa816707820f1c3368fdd0b9a014c00383ef0166028489c91b724160b5c91f82bd04762662003c01b0032001c00083db07ae0fac26b91392416005c0204029804a00fc00083db07ae21ac25c83f70ac618cc01581670cda174c029801304b645e2012c047007e00041ec83db07ae48cc45d92370052346c012920907e6093401f83d907ae000c00a81fb221618cc31a92351aa248e410686d1132500a6000803f008e0f641ed83d7246622ec45c84b907b20f5c1269237007e46d401481fb0c6618d411e92350c2e48e41e083c7003a1b4416b9209057a270a014c3d907ae46d40138023005245dc0a3910b07fe478c7038133128602ac4874047807e00041ec83db07ae011c91988bb07b20f5c91b803f0002070468d920903fa46d46f087d70e7a012c0fe867f07b20f5c34192350c8a18d491c404b8526365a023c03f03a60704046403f87aa0f5c251804700960954908800907aa0f5c1ed9225005a48b403380010c66065431a803f0886185c8f9922b02f60ee41e083470e560d5c4ea4047808e128c1ea83db07ae48940168255245a484439586352455011e023804b87aa0f5c12d9174808f128c00083d507b60f5c0528067008e00fc220844320ba418491280a3090e15bc2d3802d04b2093c2a1848d23e648b44f089f7068e128437e89d511e223cc16a8787264603dc004815b02b203646ed89ef0bd617141b4807512a20b740c3813502c1011e1ea83d704aa18d49084041924e0f6c1eb91b70c3615a42b580dd121e246c07e8389122100f60008009117500de2c781e2805f001c1f9402d80020024781800d1ec900ae27e80a300a6110c01b8092804b0f641ed83d7246613e400083ee801f000400488b88003003c1ec83db07ae48cc004800101ea136c004800101ea135c000859f0096118401e4001801e0f641eb8009009600bc00091b5004a48dc04d85cb0a4200aa012c00f07b20f5c004804b004a0f9c20c921d23ee00b491d834505760a7c4068787008215bc26940418096003c1ec83d725c20132016c04b004a0f9c0178009001e0f6400083d722ee010426b8269083e15ac078910b23c604cc016402580120f6400783d723ee00048bb804b06c2011c18d805909b603c48f1819b07ae0f648f19237236a487415d91f712fa25d455f833f126600941a080b112f101362359136808f00bc00085210b96012c015c46b001e0f641eb91b523ee00048bb9137032600ac0bc8963015202b448881e512b100be1ec800f07ae012c2319137096e12ac30e91f7000245dc8da819302f2258c48880a9005500b6000894312660334056890f019624e2012c111021e25da00fc0cd121d00061ec83d5001e0f5c911802d000212ac00783d907ae00bc02384dd07da0f9c27c850103ba020c8da92370636487415d8025003e18cc909804d23c603c426d404d85c22144403880d24a61e0c0f38a2d112900961ec83d7236a1374885802523c6050c0998253128e044c499402581e2009408e4047801e00b400084ab091217e42fa84d2807b17440b7402f800212ac004802d005e0f9c20c800f07b20f5c244881f243a184c2fa8427013600f491b846b00bd00be00084ab001200b400783d907b60f5c1b0831909ba174427c808300c246d491b831b243a0aec2359137005e03c407a91e3009a47dc0c9802b0d5605e402382b5033a06b44b4402f8012136c016c00f0023) (q (ReplayFast.packedGroup 6 0x34280923709ba002c91c8001002210140018237001248d4368887d11861cf409c86428013000c11b80110002192c33540038012003c1ec83d7000a000c11887f5256e073410e920880130044004800f07b20f5c0028007001a140491b91b509fa13740059239000644dc009823704621ff43fa87fb0f061c9c95592c710fa47dc91a8b55083648ec0248bfb2439004e00283d907ae001c00691b50a0248dc89b80131586482400880010cd6070472e40138012003c1ec83d7000a001c00691b509ba000c00087dd0fb21e0c93392c7046247dc11b823b16aa0264904401187b20f5c0028007001a140491b91b50006000468d80d5241244dc11d88891585003e1ec83d7000a001c0068501246e46d415982bb057a487490480f70dea0514157400d801e001a005c009000e001400083d907ae22ec91b91b5001603c407b91e3243a013c00182e103d24b0c428400b8016000400388bb000a0f641eb84db09ae13f427c8053004202dc2cf923b23ee18c431a921300220a6c366921d0902003409491e2802300141ec83d7000e135c27c84db001618d490984fd00a6167c8fb80212476000c16c8d18801b000c03e400b800e002c26b86310021002e31183d907ae00148da800700020034005802f01e212b425d841d23c6050c05f910b0266007c8bb401189ba188c24a8001000e22ec00283d907ae48d400884ad083a442c00980150bbe145c1948d27055a4824019820d130d00561ec83d7000a000400391b5117648dc355907d20f2000c31a92130412397c4c58993131e26343f487e10daa179c0378783256e21ec6f086e9241217140848d268027101400283d907ae48d48da9237000607f402886352426397c3f487e70ef64aac7b491e302520b6417f88512439004600283d907ae48d426e86230002001c8da88bb246e000c68d9209057a004400981fd1bc21f5c9298de9009d004e00283d907ae000468d9209000600e425e80130262041c3cb874124a61f6c6f4809f2426442c00a802300ad004e00283d907ae016c885820d122a26240188934802300141ec83d7246a137491b86ab0d9e0ccc2ef84810a2e0ca434a82ad127626f44da89871362232490e854b006a080c0888793053e0e1404e40078022001600983d507ae0f6c912801725ba00140038283046e0064001800104621fdc455801d0036092c3168d1a803b004c1ea83d707b6489400b92dd0cfe000c0338b571bf1006e0f88004802f004c1eb83db002e1c843918007000a00641ea92250002401400d881906a6142a00bc00700260f541eb83db244a005c8fc80050032000c0009241200a0d1c00d88191f42153c0ed81ef2429005e000801307aa0f5c1ed92250032001c00280690cc2025c0ef400780260f5c1ed80192272005c0038381000219b2003c001000d005e002801900260f541eb83db244a0a1c00b806703ca00ec071401780260f6c1eb8005003202e41ea8df92449001600983d707b6006489c83d5244a000c00089a5002e0a94002801d132e01cc48c84530cd500161ed83d700260f549128001002e0a9488680192272000c002806707e645e40358084803b004c1ea83d707b648940008017054a000c4d280192272007448c807112b20df47ee9010803b14142588df8802f000400189a500260f5c1ed801922720f54912801725ba19ac00e8441070225640388919051a12c428280e7002a03e200ec02500260f541eb83db244a000400b866b25ba0dfc00189a5003244e403485db02c60072012c01307aa0f5c1ed92250002005c33592dd06fe000c4d280192272346c40c80970482174c034806708a2065c00ec91900e2256200bc01307aa0f5c1ed92250002000c4d280192272005c68d8819012e00740338451123201c40398959132e0df47bc401780260f5c1ed80192272482c11d801307b60f5c1ea9225002e000c0b389968033004c1ea83d707b608cc912401387ae0f54009802d245a000471491f3068e009c4e6800913a20094914801909ba000c72887fb07a24aac3fa87270ffa1e1c3c1906120ba0f6c8d88779243203dc18d88d30e3e15bc15985430ac6046c0ad81590df61a5408389cb0bd2171c356810f093e14aa013c00307ae0f54009802d245a000471491f300120b5418d856f004a006472887fd0f0e1fdc455834723624b8489a8d5708e2000c0008d610cfe19ea012c02d000238a4009801907aa0f5c916800323e639443fd83d10ffa1e1c1a3800909fe13ec8d88027226a009497086bd05a9009e000869f1aae15bc05186fb095e1c4c333402587aa0f5c8d891f3226a064c036401987aa0f5c916800323e639443fd83470012106490c801909a615bc5d7401987aa0f5c91680031ca21fec9558419243248a43bc91b0802700047148009005a0f5c45d801905aa0254009881905a600cc4d94013805a000471480090032004c1eb809505aa22ec1ec84fd1ac2005c05990110d3e10fc4e98193017225e4021895d029e018a00cc8bb08320c6c0598d61002f12bc25c808c8027000c1eb82d5012a2682001c001007e000c0098019005a009c002802525ba404400b866a804f004c00c802d000600fc00088c51ac200fc00083f6804b004c01e803e803300641ec83d72412004c001803f0002002445d91b5246e0af401280270cea00a416989b9136e) (ReplayFast.packedGroup 0 0x94083d707aa0f640029223001e0f641eb8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41371 : (runProg 6 (evenMask 217) (s41371,get4 s41371 0) p41371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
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
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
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
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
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
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h55 h57 h74 h79 h85 h99 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s41371 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3531,Z6362,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z992,Z4737,Z7491,Z992⟩,⟨(R (R Z1789 u3 3) u51 51),Z5131,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z5652,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z281,Z3724,(R Z6574 u99 99),Z281⟩,⟨(R u32 Z1221 32),Z4833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1997 55),(R Z5225 u79 79),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R Z2866 u54 54),Z5784,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z478,Z3879,(R Z6809 u99 99),Z478⟩,⟨Z1406,(R Z4931 u79 79),Z1406,Z1406⟩,⟨Z2170,Z5333,Z2170,Z2170⟩,⟨Z3135,Z6006,Z3135,Z3135⟩⟩,⟨⟨Z680,(R Z4239 u79 79),(R Z7175 u74 74),Z680⟩,⟨(R u96 Z1561 96),Z5043,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z5511,Z2313,Z2313⟩,⟨Z3375,(R Z6180 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z6412,(R u65 Z116 65)⟩,⟨Z1037,Z4755,(R Z7704 u99 99),Z1037⟩,⟨Z1860,Z5155,Z1860,Z1860⟩,⟨(R u112 Z2480 112),Z5689,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z298,Z3771,Z6624,Z298⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4862,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),(R Z5248 u79 79),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2993 u114 114) u121 121),Z5837,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z548,Z4011,Z6893,Z548⟩,⟨(R u32 Z1432 32),Z4967,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2207,Z5363,Z2207,Z2207⟩,⟨(R u118 Z3189 118),Z6050,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z738,Z4379,(R (R Z7218 u74 74) u99 99),Z738⟩,⟨(R u96 Z1605 96),(R Z5066 u79 79),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z5540,Z2335,Z2335⟩,⟨Z3424,(R Z6228 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z179,Z3652,(R Z6498 u99 99),Z179⟩,⟨(R u118 Z1134 118),(R Z4777 u79 79),(R Z7781 u99 99),(R u118 Z1134 118)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5179,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2648,Z5718,Z2648,Z2648⟩⟩,⟨⟨Z349,Z3842,Z6704,Z349⟩,⟨Z1333,Z4883,Z1333,Z1333⟩,⟨Z2084,(R Z5273 u79 79),Z2084,Z2084⟩,⟨(R u115 Z3034 115),Z5870,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z591,Z4087,(R Z7040 u74 74),Z591⟩,⟨(R u21 Z1483 21),Z4991,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2240 u99 99),Z5396,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3262 u119 119),(R Z6104 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4455,(R Z7276 u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5088,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z5568,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,Z6270,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3683,(R Z6535 u99 99),(R u65 Z225 65)⟩,⟨Z1191,Z4808,Z1191,Z1191⟩,⟨(R u118 Z1962 118),(R Z5200 u79 79),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2775 118),Z5749,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z380,Z3862,(R Z6757 u74 74),Z380⟩,⟨Z1374,Z4909,Z1374,Z1374⟩,⟨Z2140,(R Z5302 u79 79),Z2140,Z2140⟩,⟨Z3080,(R Z5962 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z652,Z4155,Z7074,Z652⟩,⟨(R u32 Z1522 32),Z5015,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z5436,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,Z6140,Z3324,Z3324⟩⟩,⟨⟨Z941,Z4619,Z7360,Z941⟩,⟨(R (R Z1735 u2 2) u50 50),Z5108,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2403 48),Z5597,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3498,(R Z6316 u99 99),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,Z6372,(R u65 Z24 65)⟩,⟨Z999,Z4741,(R Z7531 u99 99),Z999⟩,⟨Z1820,Z5137,Z1820,Z1820⟩,⟨(R u48 Z2466 48),Z5666,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z285,Z3739,(R Z6590 u99 99),Z285⟩,⟨(R u96 Z1236 96),Z4847,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5230 u79 79),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2946,Z5816,Z2946,Z2946⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3883,Z6842,(R (R Z484 u2 2) u9 9)⟩,⟨Z1410,(R Z4936 u79 79),Z1410,Z1410⟩,⟨(R Z2184 u74 74),Z5337,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6022,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z693,Z4275,(R Z7181 u74 74),Z693⟩,⟨(R u32 Z1575 32),Z5050,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2317,Z5524,Z2317,Z2317⟩,⟨Z3392,(R Z6194 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z6420,(R u65 Z128 65)⟩,⟨Z1041,Z4761,(R Z7738 u99 99),Z1041⟩,⟨Z1870,Z5160,Z1870,Z1870⟩,⟨(R u112 Z2484 112),Z5694,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3800,Z6632,Z309⟩,⟨Z1292,Z4866,Z1292,Z1292⟩,⟨(R u48 Z2050 48),(R Z5253 u79 79),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2998 u114 114),Z5842,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z561 u79 79),Z4027,Z6922,(R Z561 u79 79)⟩,⟨(R u96 Z1446 96),Z4973,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2211,Z5373,Z2211,Z2211⟩,⟨Z3211,(R Z6066 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z742,Z4399,(R Z7238 u74 74),Z742⟩,⟨(R u32 Z1632 32),(R Z5072 u79 79),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2340,Z5547,Z2340,Z2340⟩,⟨Z3433,Z6238,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z183,Z3660,Z6506,Z183⟩,⟨(R u118 Z1141 118),Z4784,Z7817,(R u118 Z1141 118)⟩,⟨Z1928,Z5183,Z1928,Z1928⟩,⟨(R u115 Z2659 115),Z5730,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z353,Z3849,Z6715,Z353⟩,⟨Z1340,Z4888,Z1340,Z1340⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z5286 u79 79),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3044,Z5883,Z3044,Z3044⟩⟩,⟨⟨(R Z617 u74 74),Z4103,(R Z7047 u74 74),(R Z617 u74 74)⟩,⟨Z1502,Z4996,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z5404,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6112,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4511,Z7301,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5093,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z5574,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z6286,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,Z6544,(R u65 Z238 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4817,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1968,(R Z5206 u79 79),Z1968,Z1968⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5762,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z404,Z3867,Z6766,Z404⟩,⟨Z1380,Z4913,Z1380,Z1380⟩,⟨Z2145,(R Z5306 u79 79),Z2145,Z2145⟩,⟨Z3101,Z5970,Z3101,Z3101⟩⟩,⟨⟨Z664,Z4171,Z7097,Z664⟩,⟨(R u32 Z1533 32),Z5020,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z5455,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,Z6148,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4647,Z7377,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1751,Z5113,Z1751,Z1751⟩,⟨(R u48 Z2407 48),Z5607,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3505,Z6324,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3564,Z6392,(R u65 Z62 65)⟩,⟨Z1014,Z4745,(R Z7588 u99 99),Z1014⟩,⟨Z1834,Z5143,Z1834,Z1834⟩,⟨(R u112 Z2472 112),Z5671,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z289,Z3759,(R Z6598 u99 99),Z289⟩,⟨(R u96 Z1244 96),Z4852,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z5236 u79 79),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2965,Z5824,Z2965,Z2965⟩⟩,⟨⟨Z522,Z3979,Z6862,Z522⟩,⟨(R u32 Z1414 32),Z4941,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2191,Z5345,Z2191,Z2191⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z6034 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z706,Z4299,(R Z7191 u74 74),Z706⟩,⟨(R u32 Z1580 32),(R Z5057 u79 79),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z5529,Z2327,Z2327⟩,⟨Z3397,(R Z6202 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3639,Z6428,Z159⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4765,Z7748,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5170,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z5702,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3825,Z6648,(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1306 u81 81) u121 121),Z4870,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),(R Z5263 u79 79),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3009,Z5857,Z3009,Z3009⟩⟩,⟨⟨Z565,Z4051,Z6969,Z565⟩,⟨(R u96 Z1456 96),Z4979,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,Z5377,Z2218,Z2218⟩,⟨(R u55 Z3228 55),Z6078,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z748,Z4423,(R (R Z7248 u74 74) u99 99),Z748⟩,⟨(R u32 Z1640 32),Z5076,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2344,Z5559,Z2344,Z2344⟩,⟨Z3439,Z6252,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3668,Z6522,Z187⟩,⟨(R u55 Z1155 55),Z4791,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1946,Z5188,Z1946,Z1946⟩,⟨(R u115 Z2663 115),Z5740,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z359,Z3854,Z6734,Z359⟩,⟨(R Z1356 u74 74),Z4897,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2122,(R Z5291 u79 79),Z2122,Z2122⟩,⟨Z3054,Z5903,Z3054,Z3054⟩⟩,⟨⟨Z628,Z4119,Z7055,Z628⟩,⟨(R Z1513 u85 85),Z5002,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2255 48),Z5412,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6120,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z921,Z4531,Z7324,Z921⟩,⟨(R u96 Z1657 96),Z5097,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),Z5579,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z6294,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z262,Z3708,Z6560,Z262⟩,⟨(R u32 Z1203 32),Z4822,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,(R Z5212 u79 79),Z1977,Z1977⟩,⟨(R u55 Z2795 55),Z5767,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u65 Z447 65),Z3871,Z6777,(R u65 Z447 65)⟩,⟨Z1386,Z4919,Z1386,Z1386⟩,⟨Z2158,(R Z5312 u79 79),Z2158,Z2158⟩,⟨Z3108,Z5990,Z3108,Z3108⟩⟩,⟨⟨(R Z668 u79 79),Z4187,Z7101,(R Z668 u79 79)⟩,⟨(R u96 Z1547 96),Z5032,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,Z5468,Z2301,Z2301⟩,⟨Z3337,Z6164,Z3337,Z3337⟩⟩,⟨⟨(R u115 Z971 115),Z4699,Z7437,(R u115 Z971 115)⟩,⟨(R Z1760 u97 97),Z5119,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2411 48),Z5625,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3514,Z6340,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3610,Z6400,(R u65 Z68 65)⟩,⟨Z1019,(R Z4751 u79 79),(R Z7688 u99 99),Z1019⟩,⟨Z1844,Z5149,Z1844,Z1844⟩,⟨(R u112 Z2476 112),Z5684,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z293,Z3763,Z6608,Z293⟩,⟨Z1255,Z4858,Z1255,Z1255⟩,⟨(R u48 Z2035 48),(R Z5241 u79 79),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,Z5832,Z2984,Z2984⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3995,Z6885,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z4951,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,Z5359,Z2202,Z2202⟩,⟨(R Z3179 u54 54),Z6042,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4319,(R (R Z7206 u74 74) u99 99),(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),(R Z5062 u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2331,Z5536,Z2331,Z2331⟩,⟨Z3417,(R Z6212 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z173,Z3645,Z6444,Z173⟩,⟨(R u21 Z1098 21),(R Z4773 u79 79),(R Z7774 u99 99),(R u21 Z1098 21)⟩,⟨Z1901,Z5175,Z1901,Z1901⟩,⟨Z2628,Z5707,Z2628,Z2628⟩⟩,⟨⟨Z336,Z3829,Z6666,Z336⟩,⟨Z1316,Z4878,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R Z5269 u79 79),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u115 Z3030 115),Z5862,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z579,Z4067,(R Z7002 u99 99),Z579⟩,⟨(R u21 Z1474 21),Z4984,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2231,Z5391,Z2231,Z2231⟩,⟨Z3253,Z6094,Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4439,(R (R Z7262 u74 74) u99 99),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5082,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z5563,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,Z6262,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z191,Z3674,Z6530,Z191⟩,⟨(R u55 (R u21 Z1163 21) 55),Z4804,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u118 Z1956 118),(R Z5193 u79 79),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2673,Z5745,Z2673,Z2673⟩⟩,⟨⟨Z375,Z3858,(R Z6748 u74 74),Z375⟩,⟨Z1360,(R Z4904 u79 79),Z1360,Z1360⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z5297 u79 79),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3074,Z5954,Z3074,Z3074⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4135,Z7060,(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1517 u85 85),Z5011,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2266,Z5417,Z2266,Z2266⟩,⟨Z3319,Z6132,Z3319,Z3319⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4575,Z7351,(R (R Z932 u81 81) u114 114)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2389 112),Z5583,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3491,Z6308,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3715,(R Z6569 u99 99),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z4828,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,(R Z5220 u79 79),Z1990,Z1990⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z5775,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨(R Z455 u74 74),Z3875,Z6796,(R Z455 u74 74)⟩,⟨Z1397,(R Z4924 u79 79),Z1397,Z1397⟩,⟨Z2164,Z5329,Z2164,Z2164⟩,⟨(R (R Z3126 u53 53) u57 57),Z5998,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z676,(R Z4211 u79 79),(R Z7138 u99 99),Z676⟩,⟨(R u96 Z1557 96),Z5039,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2307,Z5494,Z2307,Z2307⟩,⟨Z3352,(R Z6172 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u115 Z982 115),Z4731,(R Z7454 u99 99),(R u115 Z982 115)⟩,⟨Z1770,Z5126,Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z5636,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3521,Z6348,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R Z6366 u99 99),(R u65 Z19 65)⟩,⟨Z993,Z4738,(R Z7513 u99 99),Z993⟩,⟨(R (R Z1791 u3 3) u51 51),Z5132,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z5658,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z282,Z3726,(R Z6576 u99 99),Z282⟩,⟨(R u96 Z1229 96),Z4839,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1999,(R Z5227 u79 79),Z1999,Z1999⟩,⟨(R u118 Z2878 118),Z5785,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3880,Z6816,(R (R Z480 u2 2) u9 9)⟩,⟨Z1407,(R Z4932 u79 79),Z1407,Z1407⟩,⟨Z2176,Z5334,Z2176,Z2176⟩,⟨Z3141,Z6008,Z3141,Z3141⟩⟩,⟨⟨Z688,(R Z4243 u79 79),(R Z7178 u74 74),Z688⟩,⟨Z1572,Z5045,Z1572,Z1572⟩,⟨Z2314,Z5513,Z2314,Z2314⟩,⟨Z3378,(R Z6182 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R Z6414 u99 99),(R u65 Z117 65)⟩,⟨Z1038,Z4757,(R Z7733 u99 99),Z1038⟩,⟨(R Z1865 u99 99),Z5156,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2481 112),Z5691,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z299,Z3773,Z6626,Z299⟩,⟨Z1281,Z4863,Z1281,Z1281⟩,⟨(R u48 Z2045 48),(R Z5250 u79 79),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z5839,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z558,Z4015,Z6895,Z558⟩,⟨(R u96 Z1440 96),Z4969,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,Z5367,Z2208,Z2208⟩,⟨(R u118 Z3192 118),Z6058,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z739,Z4383,(R Z7220 u74 74),Z739⟩,⟨(R u96 Z1607 96),(R Z5067 u79 79),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,Z5541,Z2337,Z2337⟩,⟨Z3427,(R Z6230 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z180,Z3654,(R Z6500 u99 99),Z180⟩,⟨(R u118 Z1137 118),(R Z4778 u79 79),Z7802,(R u118 Z1137 118)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5180,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),Z5720,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z350 u79 79),Z3843,Z6708,(R Z350 u79 79)⟩,⟨Z1335,Z4884,Z1335,Z1335⟩,⟨(R Z2105 u9 9),(R Z5277 u79 79),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3035,Z5871,Z3035,Z3035⟩⟩,⟨⟨(R Z613 u74 74),Z4091,(R Z7043 u74 74),(R Z613 u74 74)⟩,⟨(R u21 Z1484 21),Z4992,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2242,Z5397,Z2242,Z2242⟩,⟨Z3264,Z6106,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4459,(R Z7281 u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5089,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z5570,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3455,Z6272,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3697,(R Z6536 u99 99),(R u65 Z227 65)⟩,⟨(R Z1195 u85 85),Z4812,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1963,(R Z5202 u79 79),Z1963,Z1963⟩,⟨(R u118 Z2776 118),Z5751,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z400,Z3863,(R Z6758 u74 74),Z400⟩,⟨Z1375,Z4910,Z1375,Z1375⟩,⟨Z2141,(R Z5303 u79 79),Z2141,Z2141⟩,⟨Z3081,(R Z5964 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z653,Z4159,Z7076,Z653⟩,⟨(R u32 Z1523 32),Z5016,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z5452,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,Z6142,Z3325,Z3325⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4627,(R Z7362 u99 99),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5109,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2404 48),Z5601,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3500,Z6318,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z6378,(R u65 Z25 65)⟩,⟨Z1001,Z4742,(R Z7532 u99 99),Z1001⟩,⟨Z1821,Z5139,Z1821,Z1821⟩,⟨(R u48 Z2468 48),Z5668,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z286,Z3741,(R Z6592 u99 99),Z286⟩,⟨(R u96 Z1238 96),Z4848,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2025 u99 99),(R Z5233 u79 79),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2958,Z5817,Z2958,Z2958⟩⟩,⟨⟨Z512,Z3885,(R Z6848 u99 99),Z512⟩,⟨Z1411,Z4938,Z1411,Z1411⟩,⟨(R Z2185 u74 74),Z5338,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3154 u121 121),Z6026,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z694,Z4279,(R Z7182 u74 74),Z694⟩,⟨(R u32 Z1577 32),Z5052,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2318,Z5525,Z2318,Z2318⟩,⟨Z3393,(R Z6196 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3632,Z6422,(R Z139 u99 99)⟩,⟨(R u21 Z1044 21),Z4762,(R Z7739 u99 99),(R u21 Z1044 21)⟩,⟨Z1871,Z5165,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z5697,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3820,Z6642,Z310⟩,⟨(R (R Z1302 u81 81) u121 121),Z4867,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2058 112),(R Z5254 u79 79),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z5848,Z2999,Z2999⟩⟩,⟨⟨Z562,Z4031,Z6926,Z562⟩,⟨(R u96 Z1450 96),Z4975,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,Z5374,Z2212,Z2212⟩,⟨(R u55 Z3222 55),Z6070,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z745,Z4403,(R (R Z7239 u74 74) u99 99),Z745⟩,⟨(R u32 Z1633 32),Z5073,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2341,Z5548,Z2341,Z2341⟩,⟨Z3434,Z6242,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3661,Z6508,Z184⟩,⟨(R Z1142 u85 85),Z4785,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1931,Z5184,Z1931,Z1931⟩,⟨(R u115 Z2660 115),Z5731,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z354,Z3850,(R Z6731 u74 74),Z354⟩,⟨Z1342,Z4889,Z1342,Z1342⟩,⟨Z2110,(R Z5287 u79 79),Z2110,Z2110⟩,⟨(R u115 Z3045 115),(R Z5887 u74 74),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z618,Z4107,(R Z7051 u74 74),Z618⟩,⟨Z1505,Z4998,Z1505,Z1505⟩,⟨(R u48 Z2249 48),Z5405,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6114,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4515,Z7305,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5094,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),Z5575,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,Z6288,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3704,Z6546,(R Z244 u85 85)⟩,⟨(R Z1199 u119 119),Z4818,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u118 Z1969 118),(R Z5207 u79 79),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5764,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z405,Z3868,Z6769,Z405⟩,⟨Z1381,Z4914,Z1381,Z1381⟩,⟨Z2146,(R Z5308 u79 79),Z2146,Z2146⟩,⟨Z3103,Z5974,Z3103,Z3103⟩⟩,⟨⟨(R Z665 u79 79),Z4175,(R Z7098 u99 99),(R Z665 u79 79)⟩,⟨(R u32 Z1534 32),Z5022,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z5459,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z6158,Z3331,Z3331⟩⟩,⟨⟨Z967,Z4651,Z7386,Z967⟩,⟨Z1753,Z5114,Z1753,Z1753⟩,⟨(R u48 Z2408 48),Z5610,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3506,Z6326,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3572,Z6394,(R u65 Z64 65)⟩,⟨Z1015,Z4746,(R Z7597 u99 99),Z1015⟩,⟨Z1839,Z5146,Z1839,Z1839⟩,⟨(R u112 Z2473 112),Z5680,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z290,Z3760,(R Z6600 u99 99),Z290⟩,⟨(R u96 Z1245 96),Z4853,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z5237 u79 79),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R (R Z2968 u50 50) u57 57),Z5825,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z531,(R Z3983 u79 79),Z6863,Z531⟩,⟨(R u32 Z1418 32),Z4942,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2193,Z5353,Z2193,Z2193⟩,⟨Z3158,(R Z6036 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z719 u74 74),Z4303,(R Z7192 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1581 32),(R Z5058 u79 79),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z5531,Z2328,Z2328⟩,⟨Z3399,(R Z6206 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3641,Z6438,Z160⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4767,(R Z7769 u99 99),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5172,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z5703,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z329,Z3826,Z6652,Z329⟩,⟨Z1307,Z4875,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z5264 u79 79),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z5858,Z3018,Z3018⟩⟩,⟨⟨Z567,(R Z4055 u79 79),Z6985,Z567⟩,⟨(R u96 Z1457 96),Z4980,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,Z5378,Z2219,Z2219⟩,⟨Z3234,Z6080,Z3234,Z3234⟩⟩,⟨⟨Z749,Z4427,(R Z7255 u74 74),Z749⟩,⟨(R u32 Z1642 32),Z5078,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2345,Z5560,Z2345,Z2345⟩,⟨Z3441,Z6254,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z188,Z3670,Z6524,Z188⟩,⟨(R u21 Z1160 21),Z4793,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1948 u54 54),Z5189,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u115 Z2664 115),Z5742,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z360,Z3855,Z6735,Z360⟩,⟨(R Z1357 u74 74),Z4899,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z5292 u79 79),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3055,Z5915,Z3055,Z3055⟩⟩,⟨⟨Z634,(R Z4123 u79 79),Z7057,Z634⟩,⟨(R Z1514 u85 85),Z5007,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2259 48),Z5413,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6126,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z923,Z4535,Z7325,Z923⟩,⟨(R u96 Z1658 96),Z5099,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),Z5580,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,Z6298,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z263,Z3710,Z6562,Z263⟩,⟨(R u32 Z1206 32),Z4824,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1984,(R Z5213 u79 79),Z1984,Z1984⟩,⟨(R u55 Z2796 55),Z5768,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u65 Z449 65),Z3872,Z6783,(R u65 Z449 65)⟩,⟨Z1388,Z4920,Z1388,Z1388⟩,⟨Z2159,Z5318,Z2159,Z2159⟩,⟨Z3109,Z5992,Z3109,Z3109⟩⟩,⟨⟨Z669,(R Z4199 u79 79),Z7122,Z669⟩,⟨(R u96 Z1548 96),Z5035,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2303,Z5473,Z2303,Z2303⟩,⟨Z3339,Z6166,Z3339,Z3339⟩⟩,⟨⟨(R u115 Z972 115),Z4707,(R Z7444 u99 99),(R u115 Z972 115)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5120,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z5632,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3515,Z6342,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3613,Z6406,(R u65 Z71 65)⟩,⟨Z1025,Z4752,Z7696,Z1025⟩,⟨Z1856,Z5150,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z5685,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z294,Z3764,Z6618,Z294⟩,⟨(R (R Z1275 u9 9) u17 17),Z4859,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),(R Z5242 u79 79),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,Z5833,Z2985,Z2985⟩⟩,⟨⟨Z541,Z3999,Z6887,Z541⟩,⟨(R u32 Z1426 32),Z4953,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z5360,Z2203,Z2203⟩,⟨Z3181,Z6044,Z3181,Z3181⟩⟩,⟨⟨Z735,Z4327,(R Z7208 u74 74),Z735⟩,⟨(R u96 Z1600 96),(R Z5063 u79 79),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,Z5537,Z2332,Z2332⟩,⟨Z3418,(R Z6222 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z174,Z3647,Z6446,Z174⟩,⟨(R u21 Z1101 21),(R Z4774 u79 79),(R Z7775 u99 99),(R u21 Z1101 21)⟩,⟨Z1906,Z5176,Z1906,Z1906⟩,⟨Z2645,Z5712,Z2645,Z2645⟩⟩,⟨⟨Z342,Z3830,Z6668,Z342⟩,⟨Z1317,Z4880,Z1317,Z1317⟩,⟨(R u112 Z2074 112),(R Z5270 u79 79),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,Z5865,Z3031,Z3031⟩⟩,⟨⟨Z580,Z4071,(R Z7007 u99 99),Z580⟩,⟨(R u21 Z1475 21),Z4985,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2236 u99 99),Z5393,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3258 u119 119),Z6098,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4443,(R Z7265 u74 74),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5083,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z5564,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,Z6264,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z192,Z3675,Z6532,Z192⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4805,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1957,(R Z5194 u79 79),Z1957,Z1957⟩,⟨Z2674,Z5746,Z2674,Z2674⟩⟩,⟨⟨Z377,Z3859,(R Z6750 u74 74),Z377⟩,⟨Z1362,Z4905,Z1362,Z1362⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z5298 u79 79),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3075,Z5956,Z3075,Z3075⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4139,Z7061,(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1518 u85 85),Z5012,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2269 112),Z5420,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R Z6134 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4579,(R Z7353 u99 99),(R (R Z933 u81 81) u114 114)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5105,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2390 112),Z5585,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3493,Z6310,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3716,(R Z6570 u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z4830,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1993 55),(R Z5221 u79 79),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5776,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z471,Z3876,(R Z6797 u99 99),Z471⟩,⟨Z1400,(R Z4927 u79 79),Z1400,Z1400⟩,⟨Z2165,Z5330,Z2165,Z2165⟩,⟨(R (R Z3130 u53 53) u57 57),Z6000,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z677,(R Z4223 u79 79),(R Z7143 u99 99),Z677⟩,⟨(R u96 Z1558 96),Z5040,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,Z5497,Z2308,Z2308⟩,⟨Z3357,(R Z6174 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u81 81),Z4733,(R Z7455 u99 99),(R Z983 u81 81)⟩,⟨(R Z1786 u51 51),Z5127,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2433 112),Z5637,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3522,Z6350,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z6368 u99 99),(R u65 Z20 65)⟩,⟨Z995,Z4739,(R Z7522 u99 99),Z995⟩,⟨Z1818,Z5134,Z1818,Z1818⟩,⟨(R u48 Z2462 48),Z5659,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z283,Z3733,(R Z6578 u99 99),Z283⟩,⟨(R u96 Z1232 96),Z4841,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2007,(R Z5228 u79 79),Z2007,Z2007⟩,⟨(R u118 Z2879 118),Z5787,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3881,(R Z6839 u99 99),(R (R Z481 u2 2) u9 9)⟩,⟨Z1408,(R Z4933 u79 79),Z1408,Z1408⟩,⟨Z2179,Z5335,Z2179,Z2179⟩,⟨Z3147,Z6018,Z3147,Z3147⟩⟩,⟨⟨Z689,(R Z4251 u79 79),(R (R Z7179 u74 74) u99 99),Z689⟩,⟨(R u32 Z1573 32),Z5046,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z5521,Z2315,Z2315⟩,⟨Z3385,(R Z6184 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R Z6416 u99 99),(R u65 Z125 65)⟩,⟨Z1039,Z4758,(R Z7734 u99 99),Z1039⟩,⟨(R Z1866 u99 99),Z5157,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2482 112),Z5692,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z300,Z3774,Z6628,Z300⟩,⟨Z1283,Z4864,Z1283,Z1283⟩,⟨(R u48 Z2047 48),(R Z5251 u79 79),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2996 u114 114) u121 121),Z5840,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z559 u79 79),Z4019,Z6899,(R Z559 u79 79)⟩,⟨(R u96 Z1444 96),Z4971,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z5368,Z2209,Z2209⟩,⟨(R u118 Z3201 118),Z6062,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z740,Z4387,(R Z7221 u74 74),Z740⟩,⟨(R u32 Z1628 32),(R Z5069 u79 79),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2338,Z5543,Z2338,Z2338⟩,⟨Z3430,Z6234,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z181,Z3656,Z6502,Z181⟩,⟨(R u118 Z1139 118),(R Z4779 u79 79),Z7807,(R u118 Z1139 118)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5181,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5727,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u79 79),Z3847,Z6710,(R Z351 u79 79)⟩,⟨Z1337,Z4885,Z1337,Z1337⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5280 u79 79),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u115 Z3042 115),Z5872,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4095,(R (R Z7044 u74 74) u99 99),(R Z614 u74 74)⟩,⟨Z1485,Z4994,Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z5399,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6108,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z4467,Z7297,Z883⟩,⟨(R u96 Z1651 96),Z5091,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z5571,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,Z6282,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3699,Z6538,(R u65 Z231 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4814,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u118 Z1966 118),(R Z5203 u79 79),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2780 118),Z5752,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z401,Z3864,(R Z6762 u74 74),Z401⟩,⟨Z1376,Z4911,Z1376,Z1376⟩,⟨Z2143,(R Z5304 u79 79),Z2143,Z2143⟩,⟨Z3092,Z5966,Z3092,Z3092⟩⟩,⟨⟨Z654,Z4163,Z7080,Z654⟩,⟨(R u32 Z1531 32),Z5017,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z5453,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z6144,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4635,(R Z7364 u99 99),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5110,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2405 48),Z5602,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3501,Z6320,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,Z6380,(R u65 Z28 65)⟩,⟨Z1005,Z4743,(R Z7533 u99 99),Z1005⟩,⟨Z1822,Z5141,Z1822,Z1822⟩,⟨(R u48 Z2469 48),Z5669,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z287,Z3756,(R Z6594 u99 99),Z287⟩,⟨(R u96 Z1241 96),Z4849,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z5234 u79 79),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2959,Z5819,Z2959,Z2959⟩⟩,⟨⟨Z518,Z3886,(R Z6849 u99 99),Z518⟩,⟨Z1412,Z4939,Z1412,Z1412⟩,⟨(R Z2188 u74 74),Z5339,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3155 u117 117),Z6030,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z695,Z4283,(R Z7186 u74 74),Z695⟩,⟨(R u32 Z1578 32),Z5053,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2319,Z5526,Z2319,Z2319⟩,⟨Z3394,(R (R Z6198 u74 74) u99 99),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z6424,Z141⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4763,(R Z7740 u99 99),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1873,Z5166,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z5700,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3821,Z6644,Z320⟩,⟨(R (R Z1304 u81 81) u121 121),Z4868,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2061 112),(R Z5256 u79 79),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3005,Z5849,Z3005,Z3005⟩⟩,⟨⟨(R Z563 u79 79),Z4035,(R Z6937 u99 99),(R Z563 u79 79)⟩,⟨(R u96 Z1451 96),Z4977,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2214,Z5375,Z2214,Z2214⟩,⟨(R u55 Z3225 55),Z6074,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z746,Z4407,(R Z7241 u74 74),Z746⟩,⟨(R u32 Z1636 32),Z5074,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,Z5549,Z2342,Z2342⟩,⟨Z3436,Z6244,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3663,Z6510,Z185⟩,⟨Z1148,Z4788,Z1148,Z1148⟩,⟨Z1933,Z5185,Z1933,Z1933⟩,⟨(R u115 Z2661 115),Z5733,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z356,Z3852,Z6732,Z356⟩,⟨(R Z1354 u74 74),Z4892,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2113,(R Z5288 u79 79),Z2113,Z2113⟩,⟨(R Z3048 u121 121),Z5891,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z621,Z4111,Z7053,Z621⟩,⟨Z1508,Z5000,Z1508,Z1508⟩,⟨(R u48 Z2253 48),Z5406,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6116,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4519,Z7318,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5095,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),Z5576,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,Z6290,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z247,Z3706,Z6548,Z247⟩,⟨(R (R Z1200 u85 85) u119 119),Z4819,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u118 Z1970 118),(R Z5208 u79 79),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5765,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u65 Z443 65),Z3869,Z6772,(R u65 Z443 65)⟩,⟨Z1382,Z4915,Z1382,Z1382⟩,⟨Z2154,(R Z5309 u79 79),Z2154,Z2154⟩,⟨Z3104,Z5978,Z3104,Z3104⟩⟩,⟨⟨(R Z666 u79 79),Z4179,Z7099,(R Z666 u79 79)⟩,⟨(R u32 Z1535 32),Z5029,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z5463,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z6160,Z3333,Z3333⟩⟩,⟨⟨Z968,Z4671,Z7434,Z968⟩,⟨Z1756,Z5116,Z1756,Z1756⟩,⟨(R u48 Z2409 48),Z5616,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3510,Z6328,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3575,Z6396,(R u65 Z65 65)⟩,⟨Z1017,Z4747,(R Z7598 u99 99),Z1017⟩,⟨Z1840,Z5147,Z1840,Z1840⟩,⟨(R u112 Z2474 112),Z5681,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z291,Z3761,Z6602,Z291⟩,⟨(R u96 Z1247 96),Z4854,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R Z5239 u79 79),Z2030,Z2030⟩,⟨(R (R Z2970 u50 50) u57 57),Z5826,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3987,Z6872,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z4946,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2200,Z5356,Z2200,Z2200⟩,⟨Z3164,Z6038,Z3164,Z3164⟩⟩,⟨⟨(R Z720 u74 74),Z4311,(R (R Z7193 u74 74) u99 99),(R Z720 u74 74)⟩,⟨(R u32 Z1582 32),(R Z5059 u79 79),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,Z5532,Z2329,Z2329⟩,⟨Z3412,(R Z6208 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3642,Z6440,Z161⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z4768 u79 79),(R Z7770 u99 99),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5173,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z5704,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z332,Z3827,Z6662,Z332⟩,⟨Z1314,Z4876,Z1314,Z1314⟩,⟨(R u112 Z2070 112),(R Z5266 u79 79),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z5859,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4059,(R Z6992 u99 99),Z568⟩,⟨(R u96 Z1458 96),Z4981,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,Z5381,Z2227,Z2227⟩,⟨Z3249,Z6090,Z3249,Z3249⟩⟩,⟨⟨Z777,Z4431,(R (R Z7257 u74 74) u99 99),Z777⟩,⟨(R u96 Z1643 96),Z5080,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z5561,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3443,(R Z6258 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z189,Z3671,Z6526,Z189⟩,⟨(R u55 (R u21 Z1161 21) 55),Z4799,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z1950 u54 54),Z5190,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2671,Z5743,Z2671,Z2671⟩⟩,⟨⟨Z366,Z3856,Z6737,Z366⟩,⟨(R Z1358 u74 74),Z4900,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2131 u97 97),(R Z5293 u79 79),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3066,(R Z5919 u99 99),Z3066,Z3066⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4127,Z7058,(R (R Z639 u5 5) u9 9)⟩,⟨Z1515,Z5008,Z1515,Z1515⟩,⟨(R u48 Z2260 48),Z5414,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,Z6128,Z3317,Z3317⟩⟩,⟨⟨Z926,Z4551,Z7330,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5101,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2387 112),Z5581,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,Z6300,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z267,Z3712,Z6566,Z267⟩,⟨(R u32 Z1209 32),Z4825,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,(R Z5214 u79 79),Z1988,Z1988⟩,⟨(R u55 Z2797 55),Z5770,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R Z6784 u99 99),(R u65 Z450 65)⟩,⟨Z1389,(R Z4921 u79 79),Z1389,Z1389⟩,⟨Z2161,Z5322,Z2161,Z2161⟩,⟨Z3115,(R Z5994 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R Z670 u79 79),(R Z4203 u79 79),(R Z7128 u99 99),(R Z670 u79 79)⟩,⟨(R u96 Z1549 96),Z5036,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,Z5474,Z2305,Z2305⟩,⟨Z3341,Z6168,Z3341,Z3341⟩⟩,⟨⟨Z979,Z4711,Z7452,Z979⟩,⟨(R (R Z1762 u97 97) u114 114),Z5124,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2429 112),Z5634,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3517,Z6344,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3614,Z6408,(R Z87 u74 74)⟩,⟨Z1031,Z4753,(R Z7697 u99 99),Z1031⟩,⟨Z1857,Z5151,Z1857,Z1857⟩,⟨(R u112 Z2478 112),Z5686,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z295,Z3767,Z6620,Z295⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4860,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z5246 u79 79),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,Z5834,Z2988,Z2988⟩⟩,⟨⟨Z542,Z4003,Z6890,Z542⟩,⟨(R u32 Z1430 32),Z4957,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z5361,Z2204,Z2204⟩,⟨(R Z3182 u54 54),Z6046,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z736,Z4335,(R Z7209 u74 74),Z736⟩,⟨(R u96 Z1602 96),(R Z5064 u79 79),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z5538,Z2333,Z2333⟩,⟨Z3420,(R Z6224 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z177,Z3649,Z6448,Z177⟩,⟨(R u21 Z1103 21),(R Z4775 u79 79),(R Z7776 u99 99),(R u21 Z1103 21)⟩,⟨Z1912,Z5177,Z1912,Z1912⟩,⟨Z2646,Z5713,Z2646,Z2646⟩⟩,⟨⟨(R Z347 u79 79),Z3831,Z6672,(R Z347 u79 79)⟩,⟨Z1327,Z4881,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z5271 u79 79),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,Z5867,Z3032,Z3032⟩⟩,⟨⟨Z588,Z4079,(R Z7037 u74 74),Z588⟩,⟨(R u21 Z1480 21),Z4988,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2237 u99 99),Z5394,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3260,Z6100,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4447,(R Z7271 u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5086,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z5565,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3451,Z6266,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z193,Z3677,(R Z6533 u99 99),Z193⟩,⟨(R u55 Z1166 55),Z4806,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u118 Z1958 118),(R Z5196 u79 79),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2680 u114 114),Z5747,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z378,Z3860,(R Z6751 u74 74),Z378⟩,⟨Z1371,Z4906,Z1371,Z1371⟩,⟨Z2136,(R Z5299 u79 79),Z2136,Z2136⟩,⟨Z3077,Z5958,Z3077,Z3077⟩⟩,⟨⟨Z650,Z4147,Z7062,Z650⟩,⟨Z1519,Z5013,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z5422,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R Z6136 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4587,Z7355,(R (R Z934 u81 81) u114 114)⟩,⟨Z1712,Z5106,Z1712,Z1712⟩,⟨Z2401,Z5586,Z2401,Z2401⟩,⟨Z3495,Z6312,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z276,Z3719,(R Z6571 u99 99),Z276⟩,⟨(R u32 Z1218 32),Z4831,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1995,(R Z5223 u79 79),Z1995,Z1995⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5777,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z472,Z3877,Z6800,Z472⟩,⟨Z1401,(R Z4929 u79 79),Z1401,Z1401⟩,⟨Z2167,Z5331,Z2167,Z2167⟩,⟨(R (R Z3131 u53 53) u57 57),Z6002,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z678,(R Z4231 u79 79),Z7150,Z678⟩,⟨(R u96 Z1559 96),Z5041,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2310,Z5505,Z2310,Z2310⟩,⟨Z3359,(R Z6176 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z989,(R Z4734 u79 79),(R Z7459 u99 99),Z989⟩,⟨(R Z1787 u3 3),Z5128,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2435 112),Z5638,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,Z6352,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z6370,(R u65 Z21 65)⟩,⟨Z997,Z4740,Z7525,Z997⟩,⟨Z1819,Z5136,Z1819,Z1819⟩,⟨(R u48 Z2465 48),Z5662,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z284,Z3738,(R Z6580 u99 99),Z284⟩,⟨(R u96 Z1235 96),Z4843,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,(R Z5229 u79 79),Z2018,Z2018⟩,⟨(R Z2891 u119 119),Z5788,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3882,Z6841,(R (R Z483 u2 2) u9 9)⟩,⟨Z1409,(R Z4935 u79 79),Z1409,Z1409⟩,⟨Z2183,Z5336,Z2183,Z2183⟩,⟨(R (R Z3152 u117 117) u121 121),Z6020,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z690,Z4263,(R Z7180 u74 74),Z690⟩,⟨(R u32 Z1574 32),Z5049,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,Z5522,Z2316,Z2316⟩,⟨Z3388,(R Z6190 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z6418,(R u65 Z126 65)⟩,⟨Z1040,Z4760,(R Z7735 u99 99),Z1040⟩,⟨(R Z1869 u99 99),Z5158,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u112 Z2483 112),Z5693,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3794,Z6630,Z308⟩,⟨Z1286,Z4865,Z1286,Z1286⟩,⟨(R u48 Z2048 48),(R Z5252 u79 79),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z5841,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z560 u79 79),Z4023,Z6919,(R Z560 u79 79)⟩,⟨(R u96 Z1445 96),Z4972,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2210,Z5372,Z2210,Z2210⟩,⟨Z3207,Z6064,Z3207,Z3207⟩⟩,⟨⟨Z741,Z4391,(R Z7225 u74 74),Z741⟩,⟨(R u32 Z1629 32),(R Z5071 u79 79),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,Z5544,Z2339,Z2339⟩,⟨Z3432,Z6236,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z182,Z3658,Z6504,Z182⟩,⟨(R u118 Z1140 118),(R Z4783 u79 79),Z7816,(R u118 Z1140 118)⟩,⟨Z1924,Z5182,Z1924,Z1924⟩,⟨(R (R Z2652 u50 50) u51 51),Z5728,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u79 79),Z3848,Z6712,(R Z352 u79 79)⟩,⟨Z1338,Z4887,Z1338,Z1338⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5285 u79 79),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u115 Z3043 115),Z5879,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z616,Z4099,(R Z7045 u74 74),Z616⟩,⟨(R u21 Z1486 21),Z4995,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2247 48),Z5402,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6110,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4503,Z7300,(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1652 96),Z5092,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z5573,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3458,Z6284,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3701,Z6542,(R u65 Z233 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4816,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u118 Z1967 118),(R Z5204 u79 79),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5761,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z403,Z3866,Z6764,Z403⟩,⟨Z1377,Z4912,Z1377,Z1377⟩,⟨Z2144,(R Z5305 u79 79),Z2144,Z2144⟩,⟨Z3099,Z5968,Z3099,Z3099⟩⟩,⟨⟨Z663,Z4167,Z7082,Z663⟩,⟨(R u32 Z1532 32),Z5019,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z5454,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,Z6146,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4639,Z7376,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5111,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z5603,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3503,Z6322,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3561,Z6390,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1008,Z4744,(R Z7536 u99 99),Z1008⟩,⟨Z1828,Z5142,Z1828,Z1828⟩,⟨(R u48 Z2471 48),Z5670,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z288,Z3758,(R Z6596 u99 99),Z288⟩,⟨(R u96 Z1242 96),Z4850,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2027 u119 119),(R Z5235 u79 79),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2962,Z5823,Z2962,Z2962⟩⟩,⟨⟨Z519,Z3975,(R Z6850 u99 99),Z519⟩,⟨Z1413,Z4940,Z1413,Z1413⟩,⟨Z2189,Z5342,Z2189,Z2189⟩,⟨(R (R Z3156 u117 117) u121 121),Z6032,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z697,Z4291,(R Z7188 u74 74),Z697⟩,⟨(R u32 Z1579 32),Z5056,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,Z5528,Z2326,Z2326⟩,⟨Z3395,(R (R Z6200 u74 74) u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z6426,Z158⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4764,Z7747,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1893 u5 5),Z5168,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5701,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3823,Z6646,(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1305 u81 81) u121 121),Z4869,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2064 112),(R Z5257 u79 79),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z5852,Z3006,Z3006⟩⟩,⟨⟨(R Z564 u79 79),Z4039,Z6960,(R Z564 u79 79)⟩,⟨(R u96 Z1452 96),Z4978,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2215,Z5376,Z2215,Z2215⟩,⟨(R u55 Z3226 55),Z6076,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z747,Z4411,(R Z7246 u74 74),Z747⟩,⟨(R u32 Z1638 32),Z5075,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2343,Z5550,Z2343,Z2343⟩,⟨Z3437,Z6250,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3665,Z6512,Z186⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4789,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R Z1945 u54 54),Z5186,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u115 Z2662 115),Z5739,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z357,Z3853,Z6733,Z357⟩,⟨Z1355,Z4896,Z1355,Z1355⟩,⟨Z2116,(R Z5289 u79 79),Z2116,Z2116⟩,⟨Z3052,Z5895,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4115,Z7054,Z622⟩,⟨Z1511,Z5001,Z1511,Z1511⟩,⟨(R u48 Z2254 48),Z5407,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6118,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z4523,(R Z7323 u99 99),Z920⟩,⟨(R u96 Z1656 96),Z5096,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2378 112),Z5577,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,Z6292,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z261,Z3707,Z6558,Z261⟩,⟨Z1201,Z4820,Z1201,Z1201⟩,⟨Z1972,(R Z5211 u79 79),Z1972,Z1972⟩,⟨(R u118 (R Z2786 u114 114) 118),Z5766,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3870,Z6773,(R u65 Z446 65)⟩,⟨Z1385,Z4916,Z1385,Z1385⟩,⟨Z2156,(R Z5311 u79 79),Z2156,Z2156⟩,⟨Z3105,Z5986,Z3105,Z3105⟩⟩,⟨⟨(R Z667 u79 79),Z4183,Z7100,(R Z667 u79 79)⟩,⟨(R u96 Z1546 96),Z5030,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z5464,Z2295,Z2295⟩,⟨Z3335,Z6162,Z3335,Z3335⟩⟩,⟨⟨(R u115 Z969 115),Z4691,(R Z7435 u99 99),(R u115 Z969 115)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5117,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2410 48),Z5618,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3512,Z6338,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3579,Z6398,(R u65 Z67 65)⟩,⟨Z1018,Z4749,Z7611,Z1018⟩,⟨Z1843,Z5148,Z1843,Z1843⟩,⟨(R u112 Z2475 112),Z5683,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z292,Z3762,Z6606,Z292⟩,⟨Z1254,Z4857,Z1254,Z1254⟩,⟨(R u48 Z2032 48),(R Z5240 u79 79),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z5827,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3991,(R Z6884 u74 74),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z4950,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,Z5357,Z2201,Z2201⟩,⟨Z3165,Z6040,Z3165,Z3165⟩⟩,⟨⟨Z721,Z4315,(R Z7202 u74 74),Z721⟩,⟨Z1598,(R Z5061 u79 79),Z1598,Z1598⟩,⟨Z2330,Z5534,Z2330,Z2330⟩,⟨Z3413,(R Z6210 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3644,Z6442,(R (R Z165 u2 2) u3 3)⟩,⟨Z1095,(R Z4769 u79 79),(R Z7773 u99 99),Z1095⟩,⟨Z1899,Z5174,Z1899,Z1899⟩,⟨(R (R u115 (R Z2626 u99 99) 115) u119 119),Z5706,(R (R u115 (R Z2626 u99 99) 115) u119 119),(R (R u115 (R Z2626 u99 99) 115) u119 119)⟩⟩,⟨⟨Z333,Z3828,Z6664,Z333⟩,⟨Z1315,Z4877,Z1315,Z1315⟩,⟨(R u112 Z2071 112),(R Z5267 u79 79),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z5861,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z569,Z4063,(R Z7001 u99 99),Z569⟩,⟨Z1466,Z4983,Z1466,Z1466⟩,⟨Z2228,Z5390,Z2228,Z2228⟩,⟨Z3250,Z6092,Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4435,(R (R Z7258 u74 74) u99 99),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5081,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z5562,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R Z6260 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z190,Z3672,Z6528,Z190⟩,⟨(R u21 Z1162 21),Z4803,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u118 Z1953 118),Z5192,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2672,Z5744,Z2672,Z2672⟩⟩,⟨⟨Z374,Z3857,Z6742,Z374⟩,⟨(R Z1359 u74 74),Z4903,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z5294 u79 79),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3073,Z5943,Z3073,Z3073⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4131,(R Z7059 u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1516 u85 85),Z5010,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),Z5416,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,Z6130,Z3318,Z3318⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4559,Z7343,(R (R Z931 u81 81) u114 114)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5103,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2388 112),Z5582,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3489,Z6306,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3713,Z6568,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z4827,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1989 55),(R Z5217 u79 79),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2807 55),Z5772,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,Z6787,(R u65 Z452 65)⟩,⟨Z1390,(R Z4923 u79 79),Z1390,Z1390⟩,⟨Z2162,Z5328,Z2162,Z2162⟩,⟨Z3121,(R Z5996 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z671,(R Z4207 u79 79),(R Z7137 u99 99),Z671⟩,⟨(R u96 Z1556 96),Z5038,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,Z5488,Z2306,Z2306⟩,⟨Z3351,(R Z6170 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u115 Z980 115),Z4719,(R Z7453 u99 99),(R u115 Z980 115)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5125,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2430 112),Z5635,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3519,Z6346,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3615,Z6410,(R u65 Z115 65)⟩,⟨Z1036,Z4754,(R Z7702 u99 99),Z1036⟩,⟨Z1859,Z5153,Z1859,Z1859⟩,⟨(R u112 Z2479 112),Z5687,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z297,Z3769,Z6622,Z297⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4861,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z5247 u79 79),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2991,Z5836,Z2991,Z2991⟩⟩,⟨⟨Z547,Z4007,(R Z6892 u99 99),Z547⟩,⟨(R u32 Z1431 32),Z4960,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z5362,Z2205,Z2205⟩,⟨(R Z3184 u54 54),Z6048,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z737,Z4339,(R Z7213 u74 74),Z737⟩,⟨(R u96 Z1603 96),(R Z5065 u79 79),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2334,Z5539,Z2334,Z2334⟩,⟨Z3422,(R Z6226 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z178,Z3651,Z6494,Z178⟩,⟨(R Z1121 u54 54),(R Z4776 u79 79),(R Z7779 u99 99),(R Z1121 u54 54)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5178,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2647,Z5716,Z2647,Z2647⟩⟩,⟨⟨(R Z348 u79 79),Z3832,Z6702,(R Z348 u79 79)⟩,⟨Z1328,Z4882,Z1328,Z1328⟩,⟨Z2083,(R Z5272 u79 79),Z2083,Z2083⟩,⟨(R u115 Z3033 115),Z5868,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z590,Z4083,(R Z7039 u74 74),Z590⟩,⟨(R u21 Z1481 21),Z4989,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2238,Z5395,Z2238,Z2238⟩,⟨(R Z3261 u119 119),(R Z6102 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4451,(R Z7272 u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5087,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z5566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,Z6268,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,(R Z6534 u99 99),(R u65 Z221 65)⟩,⟨(R u55 Z1167 55),Z4807,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u118 Z1960 118),(R Z5198 u79 79),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2774 118),Z5748,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z379,Z3861,(R Z6756 u74 74),Z379⟩,⟨Z1373,Z4907,Z1373,Z1373⟩,⟨Z2138,(R Z5301 u79 79),Z2138,Z2138⟩,⟨Z3078,Z5960,Z3078,Z3078⟩⟩,⟨⟨Z651,Z4151,(R Z7073 u99 99),Z651⟩,⟨(R u32 Z1520 32),Z5014,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z5425,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z6138,Z3322,Z3322⟩⟩,⟨⟨Z936,Z4611,Z7356,Z936⟩,⟨Z1723,Z5107,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z5592,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3496,(R Z6314 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z277,Z3721,(R Z6572 u99 99),Z277⟩,⟨(R u32 Z1219 32),Z4832,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u55 Z1996 55),(R Z5224 u79 79),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2840,Z5778,Z2840,Z2840⟩⟩,⟨⟨Z475,Z3878,Z6808,Z475⟩,⟨Z1402,(R Z4930 u79 79),Z1402,Z1402⟩,⟨Z2168,Z5332,Z2168,Z2168⟩,⟨Z3134,Z6004,Z3134,Z3134⟩⟩,⟨⟨Z679,(R Z4235 u79 79),(R Z7174 u74 74),Z679⟩,⟨(R u96 Z1560 96),Z5042,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z5508,Z2312,Z2312⟩,⟨Z3372,(R Z6178 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z991,Z4736,(R Z7460 u99 99),Z991⟩,⟨(R (R Z1788 u3 3) u51 51),Z5130,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),Z5649,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3525,Z6358,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41371 ok41371)
