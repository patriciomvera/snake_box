import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s20602 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7822230220953321111580) (lf 2113540) (lf 2113540)) (node (lf 1433647) (lf 108862456250410) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716114) (lf 8781559996377811468324) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3326217)) (node (node (lf 1216014782356914191) (lf 9371783753541599313964) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67623924883483) (lf 8781343808202534502408) (lf 67623924883483) (lf 67623924883483)) (lf 8389369941) (lf 3342663)) (node (node (lf 118208171532435) (lf 9372081013107238862932) (lf 118208171532435) (lf 118208171532435)) (node (lf 9445588753034933305504) (lf 7453178238191565750286) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846282987) (lf 3473789)) (node (node (lf 1302559) (lf 945844441963970574) (lf 1302559) (lf 1302559)) (node (lf 44535523106831) (lf 7305604289999667413014) (lf 44535523106831) (lf 44535523106831)) (lf 16712114361) (lf 7526974227183351070744))) (node (node (node (lf 9740205143287027277828) (lf 8855419025868775440412) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702701) (lf 945864784204152902) (lf 11879702701) (lf 11879702701)) (node (lf 972895731106496662) (lf 1126010965704917034) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211543)) (node (node (lf 26939175854093) (lf 7822239241346715402292) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094009373) (lf 7453376393276635529224) (lf 4094009373) (lf 4094009373)) (lf 8523604059) (lf 3342675)) (node (node (lf 972878685320454294) (lf 88519813005320) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13826064583) (lf 9002902898769591320590) (lf 13826064583) (lf 13826064583)) (lf 69826572574799) (lf 8043465042451602014224)) (node (node (lf 270367) (lf 141300532297748) (lf 270367) (lf 270367)) (node (lf 122609439694991) (lf 1125982378402332694) (lf 122609439694991) (lf 122609439694991)) (lf 9372081034554964132026) (lf 8855148807692109463576))) (node (node (node (lf 13624270987) (lf 7896017198347805163550) (lf 13624270987) (lf 13624270987)) (node (lf 103366442524836) (lf 1098993765584617505) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564368585) (lf 9003083075740035301450) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 115459056910483) (lf 8043744286519220420662) (lf 115459056910483) (lf 115459056910483)) (node (lf 8523341879) (lf 1071933684510261260) (lf 8523341879) (lf 8523341879)) (lf 761889) (lf 3211631)) (node (node (lf 102814874558611) (lf 725157614727577612) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564270217) (lf 738675003700232212) (lf 14564270217) (lf 14564270217)) (lf 13577380161132323012656) (lf 7600770206279531741200)) (node (node (lf 98967590600869) (lf 1071945232067444758) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027448525) (lf 9224110711864247484442) (lf 14027448525) (lf 14027448525)) (lf 115457138711704186097745982) (lf 7822347312344609701912))) (node (node (node (lf 112710479093899) (lf 8855419026968287068190) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825541145) (lf 7305550239107557474312) (lf 3825541145) (lf 3825541145)) (lf 122610245066955) (lf 3227955)) (node (node (lf 1237015) (lf 9372026955618059157562) (lf 1237015) (lf 1237015)) (node (lf 466977) (lf 891789696731267084) (lf 466977) (lf 466977)) (lf 1712289) (lf 3342711)) (node (node (lf 15944730714125) (lf 1071945231396356108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 130849266024468) (lf 1679437) (lf 1679437)) (lf 136905641074869) (lf 8043681215233716191248)) (node (node (lf 101716168319113) (lf 1125988427864424474) (lf 101716168319113) (lf 101716168319113)) (node (lf 133605361361107) (lf 9224317877447106904090) (lf 133605361361107) (lf 133605361361107)) (lf 3219847) (lf 9150296715071022415900)))) (node (node (node (node (lf 1409359877) (lf 7822257242551085383708) (lf 1409359877) (lf 1409359877)) (node (lf 11879702671) (lf 111061479538730) (lf 11879702671) (lf 11879702671)) (node (lf 47834326425623) (lf 9002956954059747770404) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 96216999387275) (lf 9372026947921477763116) (lf 96216999387275) (lf 96216999387275)) (node (lf 137451705696443) (lf 7305649318299359805448) (lf 137451705696443) (lf 137451705696443)) (lf 8389369885) (lf 3195211)) (node (node (lf 963857191877664914) (lf 9372063002007264231514) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1671368) (lf 7305649321597894688782) (lf 1671368) (lf 1671368)) (lf 16175161517) (lf 3441023)) (node (node (lf 52231030431771) (lf 1157562552718147598) (lf 52231030431771) (lf 52231030431771)) (node (lf 52232104534031) (lf 9224065673668950442006) (lf 52232104534031) (lf 52232104534031)) (lf 69827377979451) (lf 8855139800492854706200))) (node (node (node (lf 110511187435657) (lf 9372026939125384740892) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 1157559257941311558) (lf 11879686313) (lf 11879686313)) (node (lf 5973401673) (lf 1099009158747635754) (lf 5973401673) (lf 5973401673)) (lf 3408153)) (node (node (lf 82209907429036952849072136) (lf 8043618184630142189620) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107357) (lf 9002920909869565952008) (lf 12685107357) (lf 12685107357)) (lf 14967070935) (lf 3539285)) (node (node (lf 32437673631771) (lf 88519813185544) (lf 32437673631771) (lf 32437673631771)) (node (lf 48933166964745) (lf 8781596013080202592270) (lf 48933166964745) (lf 48933166964745)) (lf 1648386740367253582) (lf 6641530507245635469328)) (node (node (lf 1319071) (lf 130852689133588) (lf 1319071) (lf 1319071)) (node (lf 131406606491791) (lf 9002902903167637831702) (lf 131406606491791) (lf 131406606491791)) (lf 14020102025499227619420) (lf 7527046284777389129752))) (node (node (node (lf 24740957921293) (lf 8043618172535514284062) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036538020) (lf 1157559260625666158) (lf 134153036538020) (lf 134153036538020)) (node (lf 51133398278171) (lf 9224444009022999085138) (lf 51133398278171) (lf 51133398278171)) (lf 3506473)) (node (node (lf 29138736029701) (lf 8043681238323460374586) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819325087) (lf 7453160222693544607756) (lf 12819325087) (lf 12819325087)) (lf 1827037) (lf 3342703)) (node (node (lf 102815008776339) (lf 1157507577001721868) (lf 102815008776339) (lf 102815008776339)) (node (lf 181424653697099) (lf 1098962979258581012) (lf 181424653697099) (lf 181424653697099)) (lf 16443662547) (lf 9297870661063897497616)) (node (node (lf 12282355881) (lf 738678859909857306) (lf 12282355881) (lf 12282355881)) (node (lf 14027432081) (lf 1071941381091835930) (lf 14027432081) (lf 14027432081)) (lf 1153061708313116862) (lf 9372080980121890029592))) (node (node (node (lf 112711552868493) (lf 9372026940224896368670) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 74769609424904) (lf 12416639145) (lf 12416639145)) (lf 138003407790235) (lf 3350935)) (node (node (lf 47832447049751) (lf 9371927886321861476428) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564833) (lf 9002902897670079692812) (lf 1564833) (lf 1564833)) (lf 958501) (lf 3473785)) (node (node (lf 51129237069837) (lf 1125988426924900364) (lf 51129237069837) (lf 51129237069837)) (node (lf 1495245659191222284) (lf 945864778902454292) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1117027414004367540) (lf 8043735258429244735504)) (node (node (lf 163831125229611) (lf 909817289648668705) (lf 163831125229611) (lf 163831125229611)) (node (lf 1089988771796639890) (lf 891802890870800420) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3293443) (lf 8043537106642709839900)))) (node (node (node (node (lf 2483200005) (lf 9297996768450533867548) (lf 2483200005) (lf 2483200005)) (node (lf 16040452239) (lf 141303216980010) (lf 16040452239) (lf 16040452239)) (node (lf 119311441748119) (lf 909835981346619434) (lf 119311441748119) (lf 119311441748119)) (lf 3490065)) (node (node (lf 113811198697611) (lf 9297996778346138517550) (lf 113811198697611) (lf 113811198697611)) (node (lf 137451705688218) (lf 9002749773083725561864) (lf 137451705688218) (lf 137451705688218)) (lf 14832853149) (lf 3342667)) (node (node (lf 1253401) (lf 9372081032898448162936) (lf 1253401) (lf 1253401)) (node (lf 47834058006599) (lf 9002749776382260445198) (lf 47834058006599) (lf 47834058006599)) (lf 16174915757) (lf 6198790635077291409424)) (node (node (lf 87421577519247) (lf 90162369667092) (lf 87421577519247) (lf 87421577519247)) (node (lf 131405666967755) (lf 7748371183765775745046) (lf 131405666967755) (lf 131405666967755)) (lf 1702428837122097210) (lf 6420178589958019465240))) (node (node (node (lf 109961364504713) (lf 7527046288075924013086) (lf 109961364504713) (lf 109961364504713)) (node (lf 20535754804) (lf 945866977925742625) (lf 20535754804) (lf 20535754804)) (node (lf 5973385241) (lf 9224281872839343685702) (lf 5973385241) (lf 5973385241)) (lf 3244315)) (node (node (lf 97316510998665) (lf 9372080995515052818484) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992669) (lf 7748272099076415275020) (lf 12684992669) (lf 12684992669)) (lf 14967038159) (lf 3318163)) (node (node (lf 1270046982769180699) (lf 945830694041690120) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 14564270279) (lf 9224443971639603740686) (lf 14564270279) (lf 14564270279)) (lf 132507191861423) (lf 8043483056850111528976)) (node (node (lf 1351717) (lf 725164212468531222) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125265038) (lf 9003083047152732979222) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14020102025498824769596) (lf 6862999526919656341528))) (node (node (node (lf 9887652997286160605188) (lf 9371783745845017919518) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 450583) (lf 1157562559563251828) (lf 450583) (lf 450583)) (lf 67626341195803) (lf 3309867)) (node (node (lf 46731190509573) (lf 9298086856935755857978) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226783) (lf 7453178237092054122508) (lf 12819226783) (lf 12819226783)) (lf 1826977) (lf 3457393)) (node (node (lf 120409073868939) (lf 88520081621004) (lf 120409073868939) (lf 120409073868939)) (node (lf 113813212455051) (lf 909817289648668692) (lf 113813212455051) (lf 113813212455051)) (lf 68727597867093) (lf 7527055287578597376016)) (node (node (lf 1384489) (lf 909811792090505242) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 8781541976481743814682) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 6862900449926877265948))) (node (node (node (lf 918828891648401546) (lf 9372026945722454507560) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416524441) (lf 1071931485487005704) (lf 12416524441) (lf 12416524441)) (lf 9224371956933029609626) (lf 3473729)) (node (node (lf 1252047979033116695) (lf 9150548944137946316878) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548449) (lf 8781596011980690964492) (lf 1548449) (lf 1548449)) (lf 16644964552) (lf 3244411)) (node (node (lf 85837127663781805736230924) (lf 725164211931660302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758980237) (lf 945866977925742612) (lf 13758980237) (lf 13758980237)) (lf 8523817015) (lf 9372080975723843518480)) (node (node (lf 33538124898317) (lf 1071946878649925665) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 1098968476816850980) (lf 64327135158293) (lf 64327135158293)) (lf 3416479) (lf 8043555121041219354652)))) (node (node (node (node (lf 22541666230281) (lf 9371864809538799108124) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 141304022384682) (lf 7583703085) (lf 7583703085)) (node (lf 122609976533143) (lf 1126008766681628714) (lf 122609976533143) (lf 122609976533143)) (lf 3277077)) (node (node (lf 927837191354318991) (lf 9298086850338686091310) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107771) (lf 945830694041763848) (lf 8389107771) (lf 8389107771)) (lf 14832738461) (lf 3195219)) (node (node (lf 84628054252200188107210772) (lf 108862456733766) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 179226167279687) (lf 945833992576647182) (lf 179226167279687) (lf 179226167279687)) (lf 131957100478636) (lf 6862873421732043227152)) (node (node (lf 8191210140627843104918) (lf 10804871188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 122609439695047) (lf 909809593067323414) (lf 122609439695047) (lf 122609439695047)) (lf 140204578857147) (lf 7600770210677578252312))) (node (node (node (lf 9597722763) (lf 7822203200455068467230) (lf 9597722763) (lf 9597722763)) (node (lf 7852204085) (lf 1098989367538040865) (lf 7852204085) (lf 7852204085)) (node (lf 14564384981) (lf 9224444002425929318470) (lf 14564384981) (lf 14564384981)) (lf 3391773)) (node (node (lf 7674638256168252833928) (lf 9371864823832450269238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341791) (lf 738667307118788620) (lf 4228341791) (lf 4228341791)) (lf 17114587295) (lf 3473761)) (node (node (lf 87421711769747) (lf 1071945231127920648) (lf 87421711769747) (lf 87421711769747)) (node (lf 13490512009) (lf 891795194289242132) (lf 13490512009) (lf 13490512009)) (lf 1080995317913600174) (lf 6641539514444890226704)) (node (node (lf 3020201989) (lf 891801246972297238) (lf 3020201989) (lf 3020201989)) (node (lf 5436448785) (lf 7453223280784909303834) (lf 5436448785) (lf 5436448785)) (lf 16980549821) (lf 8043591147639215128600))) (node (node (node (lf 86321394720907) (lf 7896134291938117009438) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655861) (lf 6051162634893771505672) (lf 3825655861) (lf 3825655861)) (lf 67626072629275) (lf 3506477)) (node (node (lf 10182981046451145187332) (lf 8855419042361449857082) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516129) (lf 7453223273088327909388) (lf 516129) (lf 516129)) (lf 1810593) (lf 3211639)) (node (node (lf 8043618172539944263818) (lf 1157536164304470028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 981897982156300426) (lf 1125990074983677972) (lf 981897982156300426) (lf 981897982156300426)) (lf 68727329169461) (lf 7822257235954015617040)) (node (node (lf 1384613) (lf 1071945232335880218) (lf 1384613) (lf 1384613)) (node (lf 185823505596499) (lf 8781559990880253329434) (lf 185823505596499) (lf 185823505596499)) (lf 2105593) (lf 7822131141761518780444))) (node (node (node (lf 25840603766799) (lf 8855220876281263800364) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341803) (lf 693629112224530440) (lf 4228341803) (lf 4228341803)) (lf 6241869901) (lf 3211591)) (node (node (lf 100615985504407) (lf 9372026966613175435342) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105529) (lf 78068144308238) (lf 2105529) (lf 2105529)) (lf 136355549610152) (lf 3375485)) (node (node (lf 990879889489084556) (lf 891801246435426318) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1679501) (lf 1126015363751493652) (lf 1679501) (lf 1679501)) (lf 205616728162358) (lf 6420169582758764707864)) (node (node (lf 103915460010125) (lf 1157559255659610148) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804051) (lf 8781541981979301953572) (lf 14832804051) (lf 14832804051)) (lf 3547567) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 1204363) (lf 8043591149838238384156) (lf 1204363) (lf 1204363)) (node (lf 34637770743823) (lf 108860308766762) (lf 34637770743823) (lf 34637770743823)) (node (lf 1761367) (lf 9002920925262728740900) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 1216014783430656015) (lf 7600977387255553949740) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 138001394393243) (lf 9002704737087451774984) (lf 138001394393243) (lf 138001394393243)) (lf 6241820701) (lf 3457353)) (node (node (lf 118209782145171) (lf 9372026971011221946454) (lf 118209782145171) (lf 118209782145171)) (node (lf 14295867593) (lf 9002704740385986658318) (lf 14295867593) (lf 14295867593)) (lf 16040943819) (lf 3506557)) (node (node (lf 17044242358287) (lf 1157555955648282638) (lf 17044242358287) (lf 17044242358287)) (node (lf 61028197556295) (lf 7453178242589612261398) (lf 61028197556295) (lf 61028197556295)) (lf 1153058410180837560) (lf 7600761203478323494936))) (node (node (node (lf 9740205152083120300036) (lf 9150566931048665137180) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702697) (lf 1071965573770756166) (lf 11879702697) (lf 11879702697)) (node (lf 999917878962077846) (lf 1071972167417741354) (lf 999917878962077846) (lf 999917878962077846)) (lf 3277079)) (node (node (lf 26939175854089) (lf 7896026217641687826484) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107757) (lf 7748524298456525225992) (lf 8389107757) (lf 8389107757)) (lf 6376087583) (lf 3391829)) (node (node (lf 7969822190145161576584) (lf 141296371138568) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14362935495) (lf 9224263827654508593166) (lf 14362935495) (lf 14362935495)) (lf 69826572574767) (lf 9297843639466133225488)) (node (node (lf 270365) (lf 111055640731668) (lf 270365) (lf 270365)) (node (lf 131405532717199) (lf 7453376400973216923670) (lf 131405532717199) (lf 131405532717199)) (lf 9298289549712696230074) (lf 9150296712871999160344))) (node (node (node (lf 13624369291) (lf 8043591150937750011934) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925860) (lf 1098993768604794962) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368537) (lf 9224444004624952574026) (lf 14564368537) (lf 14564368537)) (lf 3309861)) (node (node (lf 15944596496389) (lf 9372026953419035902006) (lf 15944596496389) (lf 15944596496389)) (node (lf 4228243487) (lf 1125976880844013580) (lf 4228243487) (lf 4228243487)) (lf 729121) (lf 3244399)) (node (node (lf 120407060603027) (lf 88520081440780) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646729) (lf 84665214124052) (lf 1646729) (lf 1646729)) (lf 1657395039200477232) (lf 7822131135164449013776)) (node (node (lf 11544101029) (lf 1098966829831716886) (lf 11544101029) (lf 11544101029)) (node (lf 14027448521) (lf 891797393312661530) (lf 14027448521) (lf 14027448521)) (lf 140204578824383) (lf 7896134288639582126104))) (node (node (node (lf 112711552835723) (lf 9150566932148176764958) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 675614712372822024) (lf 8120639529) (lf 8120639529)) (lf 138003407855819) (lf 3277107)) (node (node (lf 30238650343447) (lf 9372026963314640552008) (lf 30238650343447) (lf 30238650343447)) (node (lf 401441) (lf 909804095509184524) (lf 401441) (lf 401441)) (lf 9445732885817342951584) (lf 3408249)) (node (node (lf 33537051025429) (lf 1157555955514064908) (lf 33537051025429) (lf 33537051025429)) (node (lf 1495245659191222346) (lf 134148203560980) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 139104664330421) (lf 7600977371862391160848)) (node (node (lf 32438747504683) (lf 1157562553523453978) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 9003083049351756234778) (lf 133605361377491) (lf 133605361377491)) (lf 3227907) (lf 9297870667660967264284)))) (node (node (node (node (lf 2483101701) (lf 8043618171436002656284) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 141300800765994) (lf 16040468655) (lf 16040468655)) (node (lf 5839151127) (lf 9224317882944665042980) (lf 5839151127) (lf 5839151127)) (lf 3293455)) (node (node (lf 96217938927759) (lf 9372080991117006307372) (lf 96217938927759) (lf 96217938927759)) (node (lf 1126004373065261210) (lf 7453223270889304653832) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832853205) (lf 3244363)) (node (node (lf 963870386017198226) (lf 9372081016405773746266) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1736904) (lf 7453223274187839537166) (lf 1736904) (lf 1736904)) (lf 16980467917) (lf 3506559)) (node (node (lf 86441664369572614550798358) (lf 88520752545812) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 61028197556239) (lf 738672805079711766) (lf 61028197556239) (lf 61028197556239)) (lf 68727731871803) (lf 9371648634557661675544))) (node (node (node (lf 110512261177481) (lf 9372080982320913285148) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 1126008769299300422) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 1126030756914511914) (lf 8120901719) (lf 8120901719)) (lf 3490073)) (node (node (lf 82209907429036952849055752) (lf 9371864822732938641460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 9224470989938833129480) (lf 12685058221) (lf 12685058221)) (lf 14967070927) (lf 3359067)) (node (node (lf 50029859676187) (lf 891801246032773128) (lf 50029859676187) (lf 50029859676187)) (node (lf 1477229061658452038) (lf 9002956941965119864846) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 1648379043718479918) (lf 6862891436130552741904)) (node (node (lf 1319069) (lf 141303216979988) (lf 1319069) (lf 1319069)) (node (lf 8781650092566125297862) (lf 9224263832052555104278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14020102025499227619388) (lf 7895981166252251250712))) (node (node (node (lf 42333143965709) (lf 8855274911780210950174) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 1157562559160598638) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 67626206978075) (lf 3195179)) (node (node (lf 46730922074117) (lf 8043699252721969889338) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819292335) (lf 8781325796003048243212) (lf 12819292335) (lf 12819292335)) (lf 1827033) (lf 3375473)) (node (node (lf 120407194820755) (lf 725164211797442572) (lf 120407194820755) (lf 120407194820755)) (node (lf 181425459003467) (lf 1125984577425457172) (lf 181425459003467) (lf 181425459003467)) (lf 16846315731) (lf 6420241635954756255760)) (node (node (lf 1425576) (lf 84665214181402) (lf 1425576) (lf 1425576)) (node (lf 16174948553) (lf 1098962979258712090) (lf 16174948553) (lf 16174948553)) (lf 2105473) (lf 6198817663272125448220))) (node (node (node (lf 112711552966797) (lf 9372080983420424912926) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639129) (lf 891787497707831304) (lf 12416639129) (lf 12416639129)) (lf 9224371956933029675210) (lf 3375425)) (node (node (lf 1252030385236410391) (lf 9372026965513663807564) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 2105535) (lf 9224263826554996965388) (lf 2105535) (lf 2105535)) (lf 16712081609) (lf 3506553)) (node (node (lf 51131384569883) (lf 88520215658510) (lf 51131384569883) (lf 51131384569883)) (node (lf 14027432139) (lf 1071965570347876372) (lf 14027432139) (lf 14027432139)) (lf 1135041812513849524) (lf 9298140877041540218896)) (node (node (lf 1417261) (lf 909817295487451172) (lf 1417261) (lf 1417261)) (node (lf 1089990970819895442) (lf 909817289648717860) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3318163) (lf 6862963500321660567580)))) (node (node (node (node (lf 1122313) (lf 9371783744745506291740) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 134148203560993) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 119311441649815) (lf 945864778902454314) (lf 119311441649815) (lf 119311441649815)) (lf 3522833)) (node (node (lf 783713206245908618) (lf 9371783754641110941742) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094124085) (lf 9224110701968642834440) (lf 4094124085) (lf 4094124085)) (lf 14832804045) (lf 3391821)) (node (node (lf 13745439023113) (lf 88519813898248) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468220762757857351) (lf 9224110705267177717774) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16980222125) (lf 6346364587667236257808)) (node (node (lf 122606218076311) (lf 90170758299668) (lf 122606218076311) (lf 122606218076311)) (node (lf 114912858300559) (lf 8781388851895389683734) (lf 114912858300559) (lf 114912858300559)) (lf 1702429936633724986) (lf 6641539518842936737816))) (node (node (node (lf 109962438246537) (lf 7600833264370896437278) (lf 109962438246537) (lf 109962438246537)) (node (lf 20535787572) (lf 945866983227408458) (lf 20535787572) (lf 20535787572)) (node (lf 8120901705) (lf 9002956972751445442630) (lf 8120901705) (lf 8120901705)) (lf 3277083)) (node (node (lf 7674566190327676371080) (lf 8043618185729653817398) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091053) (lf 9002650696090946486284) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3375457)) (node (node (lf 1270064574955225115) (lf 945844441561317384) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1646791) (lf 9224470993237368012814) (lf 1646791) (lf 1646791)) (lf 131407411798191) (lf 6198817656675055681552)) (node (node (lf 29140078370853) (lf 738678859641421846) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465169) (lf 9224443976037650251798) (lf 5436465169) (lf 5436465169)) (lf 16980599029) (lf 7600869289869380583448))) (node (node (node (lf 9887797112474236461060) (lf 7600977379558972555294) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12416639127) (lf 5239505895649074839560) (lf 12416639127) (lf 12416639127)) (lf 67626072694859) (lf 3326251)) (node (node (lf 46732801187861) (lf 9371873833230728282170) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 9002704739286475030540) (lf 17114325167) (lf 17114325167)) (lf 1810649) (lf 3482023)) (node (node (lf 6862900449933387776138) (lf 891801246301208588) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 129207314800843) (lf 945846087204503572) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867061) (lf 6862999522521609830416)) (node (node (lf 10920724719606218129416) (lf 909815645750247450) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 50033618231379) (lf 9002902905366661087258) (lf 50033618231379) (lf 50033618231379)) (lf 1056881) (lf 7379409283991684235292))) (node (node (node (lf 918828892453707914) (lf 9372080988917983051816) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1531963) (lf 1098953083653881864) (lf 1531963) (lf 1531963)) (lf 9224362949183415074970) (lf 3506497)) (node (node (lf 87421443301523) (lf 9371909873022863589454) (lf 87421443301523) (lf 87421443301523)) (node (lf 2105533) (lf 9002956940865608237068) (lf 2105533) (lf 2105533)) (lf 16644964520) (lf 3277179)) (node (node (lf 103914386186381) (lf 738678859104550926) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027432077) (lf 1098989367538040852) (lf 14027432077) (lf 14027432077)) (lf 8120885303) (lf 5829873772398985314328)) (node (node (lf 11068316686594672508940) (lf 1157555957124677668) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 102762974726248130400632852) (lf 1125990074983727140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251) (lf 9297933718055750565916)))) (node (node (node (node (lf 40133852274697) (lf 7822347314543632957468) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 909835981346619425) (lf 3288670225) (lf 3288670225)) (node (lf 999917878962176198) (lf 945866977925742634) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293461)) (node (node (lf 927837191354310794) (lf 9371873826633658515502) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094074925) (lf 1071931485487185928) (lf 4094074925) (lf 4094074925)) (lf 16980353181) (lf 3227987)) (node (node (lf 84628054252200188107210760) (lf 725156514947497992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 179226167328839) (lf 1071934784022069262) (lf 179226167328839) (lf 179226167328839)) (lf 138554170245292) (lf 7526956208386795044880)) (node (node (lf 8191210140627843104910) (lf 108856349040660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 131405532717255) (lf 945838390623158294) (lf 131405532717255) (lf 131405532717255)) (lf 138005018534075) (lf 7822131139562495524888))) (node (node (node (lf 10403029131) (lf 6715425577628246376478) (lf 10403029131) (lf 10403029131)) (node (lf 3557072917) (lf 1098989370558283850) (lf 3557072917) (lf 3557072917)) (node (lf 14564384969) (lf 9224471024023693590598) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 10403111059) (lf 7896134305132256542774) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 76968632680460) (lf 8523341883) (lf 8523341883)) (lf 778329) (lf 3490145)) (node (node (lf 87421711769739) (lf 1098966828892192776) (lf 87421711769739) (lf 87421711769739)) (node (lf 1712329) (lf 909809593067159572) (lf 1712329) (lf 1712329)) (lf 1144046262788145326) (lf 6862900443329807499280)) (node (node (lf 3557072901) (lf 909809593067249686) (lf 3557072901) (lf 3557072901)) (node (lf 7583965257) (lf 7748371185964799000602) (lf 7583965257) (lf 7583965257)) (lf 9445872513900345000124) (lf 9371765728147973521432))) (node (node (node (lf 95117487743115) (lf 8855364983772758523934) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639543) (lf 7305541231908302716936) (lf 8120639543) (lf 8120639543)) (lf 104576584825608357357961242) (lf 3522861)) (node (node (lf 10182981059645553180693) (lf 9150566947541339553850) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 499761) (lf 7748371178268217606156) (lf 499761) (lf 499761)) (lf 2105561) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 945844441829752844) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053955576194228362) (lf 108856349114388) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139104933028083) (lf 8043618164838932889616)) (node (node (lf 1450153) (lf 1157555956453589018) (lf 1450153) (lf 1450153)) (node (lf 120410953392339) (lf 9002920919765170602010) (lf 120410953392339) (lf 120410953392339)) (lf 2105585) (lf 7895918118056491204636))) (node (node (node (lf 43432789811215) (lf 9371729710346070769708) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959775259) (lf 7305604282303086018568) (lf 3959775259) (lf 3959775259)) (lf 8389369947) (lf 3227975)) (node (node (lf 118208171548823) (lf 9372062995410194464846) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450145) (lf 891790796242714638) (lf 1450145) (lf 1450145)) (lf 1958123) (lf 3391869)) (node (node (lf 990895282853224602) (lf 1157533965415399438) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1695823) (lf 1126034055449444372) (lf 1695823) (lf 1695823)) (lf 205617130815542) (lf 6641530511643681980440)) (node (node (lf 11611185293) (lf 1125990074983677985) (lf 11611185293) (lf 11611185293)) (node (lf 16443416787) (lf 9002902910864219226148) (lf 16443416787) (lf 16443416787)) (lf 3383707) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1196170) (lf 9371765730346996776988) (lf 1196170) (lf 1196170)) (node (lf 61027123585067) (lf 141300532297770) (lf 61027123585067) (lf 61027123585067)) (node (lf 5973401683) (lf 9224281854147646013476) (lf 5973401683) (lf 5973401683)) (lf 3244301)) (node (node (lf 1216014783430770703) (lf 8855364991469339918380) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001528610971) (lf 9224065665972369047560) (lf 138001528610971) (lf 138001528610971)) (lf 8389369933) (lf 3490121)) (node (node (lf 118209782210711) (lf 9372081014206750490710) (lf 118209782210711) (lf 118209782210711)) (node (lf 14228750536) (lf 9224065669270903930894) (lf 14228750536) (lf 14228750536)) (lf 16846250187) (lf 3359103)) (node (node (lf 52228882915351) (lf 1098966829294845966) (lf 52228882915351) (lf 52228882915351)) (node (lf 43435743043599) (lf 7748326147769501958166) (lf 43435743043599) (lf 43435743043599)) (lf 2056315) (lf 7895909108658213191704))) (node (node (node (lf 9740205152083657170948) (lf 9298140883638609985564) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702673) (lf 1157555959406379078) (lf 11879702673) (lf 11879702673)) (node (lf 999917328870719638) (lf 1098993765584617514) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293463)) (node (node (lf 44531361882121) (lf 9371765743541136310324) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107741) (lf 9002902895471056437256) (lf 8389107741) (lf 8389107741)) (lf 6376054815) (lf 3424597)) (node (node (lf 972878685320454280) (lf 725162012505718792) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14362984647) (lf 9002920913168100835342) (lf 14362984647) (lf 14362984647)) (lf 62129856700463) (lf 5829873768000938803216)) (node (node (lf 270361) (lf 111061479538708) (lf 270361) (lf 270361)) (node (lf 131406606491847) (lf 7748524306153106620438) (lf 131406606491847) (lf 131406606491847)) (lf 9372076526007534436538) (lf 9297870665461944008728))) (node (node (node (lf 909811796654784651) (lf 7527109338470707314718) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 134153036562613) (lf 1126015363751493665) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564270233) (lf 9224471026222716846154) (lf 14564270233) (lf 14564270233)) (lf 3408169)) (node (node (lf 29139004497941) (lf 9372062982216054931510) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341855) (lf 6051207673089068548108) (lf 8523341855) (lf 8523341855)) (lf 663585) (lf 3285391)) (node (node (lf 102814874558603) (lf 141296639574028) (lf 102814874558603) (lf 102814874558603)) (node (lf 1663051) (lf 891797393312530452) (lf 1663051) (lf 1663051)) (lf 1974511) (lf 7895918111459421437968)) (node (node (lf 12080971941) (lf 1125988427595989014) (lf 12080971941) (lf 12080971941)) (node (lf 14027448465) (lf 909811792090578970) (lf 14027448465) (lf 14027448465)) (lf 1153061709118423230) (lf 8043744270026546003992))) (node (node (node (lf 95118293082253) (lf 9298140884738121613342) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 693629111150739464) (lf 8120639513) (lf 8120639513)) (lf 120410684874907) (lf 3309875)) (node (node (lf 47830836387863) (lf 9372081006510169096264) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 7453376395475658784780) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1990891) (lf 3424633)) (node (node (lf 51129237069845) (lf 1098966829160628236) (lf 51129237069845) (lf 51129237069845)) (node (lf 12249052440094493458444) (lf 137447141097492) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1135043461982863572) (lf 7896125277042280857616)) (node (node (lf 163830319906859) (lf 90162772344865) (lf 163830319906859) (lf 163830319906859)) (node (lf 1089990970954121427) (lf 9224443978236673507354) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3260675) (lf 9371657643955939688476)))) (node (node (node (node (lf 1409392645) (lf 8855274910680699322396) (lf 1409392645) (lf 1409392645)) (node (lf 12819226767) (lf 115454224187425) (lf 12819226767) (lf 12819226767)) (node (lf 6376054807) (lf 9003083054849314373668) (lf 6376054807) (lf 6376054807)) (lf 3375377)) (node (node (lf 113811198713999) (lf 7600896323561772761134) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261210) (lf 7748371176069194350600) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14832853197) (lf 3260747)) (node (node (lf 963870386419859607) (lf 9372063014101892137072) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1736908) (lf 7748371179367729233934) (lf 1736908) (lf 1736908)) (lf 16980517069) (lf 5756068777307456864272)) (node (node (lf 86441664369572614550798350) (lf 141297310679060) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 52232104501263) (lf 7305649325995941199894) (lf 52232104501263) (lf 52232104501263)) (lf 69827243499579) (lf 6198817661073102192664))) (node (node (node (lf 110512261243017) (lf 8043537107742221467678) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 1126008767151816774) (lf 11879653521) (lf 11879653521)) (node (lf 5973401625) (lf 1126034055449444394) (lf 5973401625) (lf 5973401625)) (lf 3522841)) (node (node (lf 79724190736521) (lf 7822347327737772490804) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 5682236762817187397644) (lf 12685058205) (lf 12685058205)) (lf 17114587355) (lf 3473755)) (node (node (lf 50031738724379) (lf 909815644542287880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1477229061658451976) (lf 9224317870850037137422) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1648386740299874350) (lf 7600761199080276983824)) (node (node (lf 1319065) (lf 141303619682324) (lf 1319065) (lf 1319065)) (node (lf 8191291231262545068174) (lf 9002920917566147346454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672658288700) (lf 8043555118842196099096))) (node (node (node (lf 42334217707533) (lf 9150422816960100646942) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 1126034058066739316) (lf 1499191) (lf 1499191)) (lf 52232909905995) (lf 3244331)) (node (node (lf 46732801155093) (lf 9371864826031473524794) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292319) (lf 9224047653772882788364) (lf 12819292319) (lf 12819292319)) (lf 1827025) (lf 3408241)) (node (node (lf 102815008776331) (lf 738678858970333196) (lf 102815008776331) (lf 102815008776331)) (node (lf 181425459019851) (lf 90162772344852) (lf 181425459019851) (lf 181425459019851)) (lf 2007157) (lf 7600833256674315042832)) (node (node (lf 1491112) (lf 88521021145114) (lf 1491112) (lf 1491112)) (node (lf 14027399313) (lf 1125984577425588250) (lf 14027399313) (lf 14027399313)) (lf 1056895) (lf 6346391615862070296604))) (node (node (node (lf 774704907479523466) (lf 9371765736944066543656) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711622839) (lf 909801896485748744) (lf 16711622839) (lf 16711622839)) (lf 8191345281055680184474) (lf 3408193)) (node (node (lf 1252047977422454807) (lf 9372062994310682837068) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548473) (lf 7748542315054057996300) (lf 1548473) (lf 1548473)) (lf 16712081577) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 141296773791758) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1679563) (lf 1098987168514752532) (lf 1679563) (lf 1679563)) (lf 1135043461982617780) (lf 9371927853336512643088)) (node (node (lf 26941055131661) (lf 1157536165915082788) (lf 26941055131661) (lf 26941055131661)) (node (lf 1089990970954113170) (lf 945846087204552740) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3326211) (lf 7600833263271384809500)))) (node (node (node (node (lf 40133315338245) (lf 7600977378459460927516) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288719405) (lf 141303619682346) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631447) (lf 1071965570347876394) (lf 122609976631447) (lf 122609976631447)) (lf 3178773)) (node (node (lf 927828394321764490) (lf 9371864819434403758126) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094124077) (lf 891787497708011528) (lf 4094124077) (lf 4094124077)) (lf 16980353237) (lf 3457357)) (node (node (lf 31337759301653) (lf 88520082333708) (lf 31337759301653) (lf 31337759301653)) (node (lf 1468220762757857351) (lf 891790796242894862) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 138554573144268) (lf 6420151563962208682000)) (node (node (lf 105014032031887) (lf 90168610816020) (lf 105014032031887) (lf 105014032031887)) (node (lf 131405666967751) (lf 9224110709665224228886) (lf 131405666967751) (lf 131405666967751)) (lf 140204713140467) (lf 6862900447727854010392))) (node (node (node (lf 109962438312073) (lf 8043555122140730982430) (lf 109962438312073) (lf 109962438312073)) (node (lf 20535787574) (lf 1071967772794011722) (lf 20535787574) (lf 20535787574)) (node (lf 5973286937) (lf 9224317901636362715206) (lf 5973286937) (lf 5973286937)) (lf 3293467)) (node (node (lf 7674638256168252850316) (lf 9371783759039157452854) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 675616911396077580) (lf 16980091037) (lf 16980091037)) (lf 17114587343) (lf 3408225)) (node (node (lf 1270064576834273307) (lf 945830697196208136) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 13490512009) (lf 738672804676943892) (lf 13490512009) (lf 13490512009)) (lf 1144046262788374734) (lf 6346391609265000529936)) (node (node (lf 29140078338053) (lf 82466190925846) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436448841) (lf 738675004102967322) (lf 5436448841) (lf 5436448841)) (lf 139105067245757) (lf 7822230218754297856024))) (node (node (node (lf 9887797121270329483268) (lf 7896125284738862252062) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819292311) (lf 630578715964833800) (lf 12819292311) (lf 12819292311)) (lf 50033349713947) (lf 3391789)) (node (node (lf 46732801122309) (lf 8043735281518988918842) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114325151) (lf 738667307521572876) (lf 17114325151) (lf 17114325151)) (lf 1810641) (lf 3506545)) (node (node (lf 8043492070650799079562) (lf 1157533965281181708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 129207314768011) (lf 1071946878649925652) (lf 129207314768011) (lf 129207314768011)) (lf 8121131061) (lf 8043591143241168617488)) (node (node (lf 1333096279248805896) (lf 945844442769276954) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 185823237144659) (lf 9224263834251578359834) (lf 185823237144659) (lf 185823237144659)) (lf 2105599) (lf 7526983236581629083676))) (node (node (node (lf 918828892453732493) (lf 7527055302971760164908) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124075) (lf 1125974681820758024) (lf 4094124075) (lf 4094124075)) (lf 9224371956382669815962) (lf 3522881)) (node (node (lf 100615582834835) (lf 9298140911126400680014) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515697) (lf 9224317869750525509644) (lf 1515697) (lf 1515697)) (lf 16107765928) (lf 3309947)) (node (node (lf 121506572230797) (lf 78068144414734) (lf 121506572230797) (lf 121506572230797)) (node (lf 1810637) (lf 1071972167417741332) (lf 1810637) (lf 1810637)) (lf 8523538487) (lf 6198808653873847435288)) (node (node (lf 11068316686594672459788) (lf 1098968476816801825) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308438262711230484) (lf 7453376408669798318116) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3482023) (lf 7527055294175667142684)))) (node (node (node (node (lf 40134926082057) (lf 8043735265026314502172) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 909835987185123398) (lf 7583703081) (lf 7583703081)) (node (lf 8191327264458147414166) (lf 1071967769371164714) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326229)) (node (node (lf 1187857) (lf 9372026949020989390894) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 1098953083654062088) (lf 4094074909) (lf 4094074909)) (lf 6376087639) (lf 3277139)) (node (node (lf 84628054252200188107194376) (lf 1157502079175065608) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 118211393167559) (lf 1098956382188945422) (lf 118211393167559) (lf 118211393167559)) (lf 138554572898476) (lf 7600743184681767469072)) (node (node (lf 8191210140627843072142) (lf 108862456250388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 113813078204559) (lf 1071939182068580374) (lf 113813078204559) (lf 113813078204559)) (lf 138004481663163) (lf 7895918115857467949080))) (node (node (node (lf 13624254603) (lf 6862999530218191224862) (lf 13624254603) (lf 13624254603)) (node (lf 7852171301) (lf 1157559258209747018) (lf 7852171301) (lf 7852171301)) (node (lf 16711885015) (lf 9002956974950468698186) (lf 16711885015) (lf 16711885015)) (lf 3359007)) (node (node (lf 14161207443) (lf 9150512902146787754038) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 891789696731086860) (lf 4228309039) (lf 4228309039)) (lf 778273) (lf 3514795)) (node (node (lf 102815008792731) (lf 1157559253780561928) (lf 102815008792731) (lf 102815008792731)) (node (lf 14027399305) (lf 1071939182068416532) (lf 14027399305) (lf 14027399305)) (lf 1144045712696787118) (lf 7379409277394614468624)) (node (node (lf 10773132750418941878276) (lf 909815645481811990) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 5436416017) (lf 8781388854094412939290) (lf 5436416017) (lf 5436416017)) (lf 2089087) (lf 8043618169236979400728))) (node (node (node (lf 112709673787531) (lf 9371873817837565493278) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639449) (lf 639585915219591176) (lf 3825639449) (lf 3825639449)) (lf 121510733439179) (lf 3162419)) (node (node (lf 10182981059645284720644) (lf 9298140900131284402234) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 499745) (lf 8781388846397831544844) (lf 499745) (lf 499745)) (lf 1777825) (lf 3277175)) (node (node (lf 8043618172539877081226) (lf 1157540562351046668) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1053962173263995018) (lf 111055640805396) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 139104933028053) (lf 9297996761853464100880)) (node (node (lf 1515689) (lf 1098966830100152346) (lf 1515689) (lf 1515689)) (node (lf 133605092925651) (lf 9224281848650087874586) (lf 133605092925651) (lf 133605092925651)) (lf 3162371) (lf 8043492070646436053020))) (node (node (node (lf 43433863553039) (lf 9371765739143089799212) (lf 43433863553039) (lf 43433863553039)) (node (lf 8254873643) (lf 7453178234893030866952) (lf 8254873643) (lf 8254873643)) (lf 6241869853) (lf 3260743)) (node (node (lf 118209782161559) (lf 9372081009808703979598) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105521) (lf 6051225688587089690638) (lf 2105521) (lf 2105521)) (lf 2056427) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 909815644944941070) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 61028331806795) (lf 6051225692985136201750) (lf 61028331806795) (lf 61028331806795)) (lf 2039929) (lf 6862891440528599253016)) (node (node (lf 12684992653) (lf 1157562554194542628) (lf 12684992653) (lf 12684992653)) (node (lf 16443449557) (lf 9224263839749136498724) (lf 16443449557) (lf 16443449557)) (lf 3211529) (lf 7379508363183486566428))))) (node (node (node (node (node (lf 872488965) (lf 7527109337371195686940) (lf 872488965) (lf 872488965)) (node (lf 61026049810447) (lf 111055640805409) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839151175) (lf 8781596025174830497828) (lf 5839151175) (lf 5839151175)) (lf 3211535)) (node (node (lf 87420906365067) (lf 9371873825534146887724) (lf 87420906365067) (lf 87420906365067)) (node (lf 104466222637210) (lf 738665108498317320) (lf 104466222637210) (lf 104466222637210)) (lf 6241755165) (lf 3539273)) (node (node (lf 819742003801809042) (lf 9372026973210245202010) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14228750536) (lf 738668407033200654) (lf 14228750536) (lf 14228750536)) (lf 16175161549) (lf 3383707)) (node (node (lf 52228882915343) (lf 1157559254183215118) (lf 52228882915343) (lf 52228882915343)) (node (lf 61029271330891) (lf 9002704744784033169430) (lf 61029271330891) (lf 61029271330891)) (lf 69827377979483) (lf 8043483061248158040088))) (node (node (node (lf 92919001391241) (lf 9371927859933582409756) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 1098987171535028294) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 1126015363751493674) (lf 5973401685) (lf 5973401685)) (lf 3326231)) (node (node (lf 82209907429036952849072140) (lf 7822257255745224917044) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 9224263824355973709832) (lf 12685107373) (lf 12685107373)) (lf 8523603999) (lf 3473749)) (node (node (lf 1269787) (lf 74769609531400) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 9224281842053018107918) (lf 1646665) (lf 1646665)) (lf 69826438094895) (lf 6420169578360718196752)) (node (node (lf 270353) (lf 115459526115348) (lf 270353) (lf 270353)) (node (lf 122609439662223) (lf 8781541974282720559126) (lf 122609439662223) (lf 122609439662223)) (lf 2072701) (lf 9371657641756916432920))) (node (node (node (lf 1155085) (lf 7822257243650597011486) (lf 1155085) (lf 1155085)) (node (lf 134152768102564) (lf 1099009161767583854) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794139) (lf 9003083080138081812562) (lf 1794139) (lf 1794139)) (lf 3424553)) (node (node (lf 46731190542357) (lf 9372080996614564446262) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325111) (lf 7305586270103599759372) (lf 12819325111) (lf 12819325111)) (lf 106390194915959185433296928) (lf 3309935)) (node (node (lf 120407060603019) (lf 725162012774154252) (lf 120407060603019) (lf 120407060603019)) (node (lf 50033081294923) (lf 909811792090447892) (lf 50033081294923) (lf 50033081294923)) (lf 16846332147) (lf 8043492064049366286352)) (node (node (lf 12081004709) (lf 738675003700289562) (lf 12081004709) (lf 12081004709)) (node (lf 14027432137) (lf 945840589646413850) (lf 14027432137) (lf 14027432137)) (lf 9445881521099197104318) (lf 9372026936926361485336))) (node (node (node (lf 112710479126669) (lf 9371927861033094037534) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 738665108095533064) (lf 12416639157) (lf 12416639157)) (lf 138003407855771) (lf 3326259)) (node (node (lf 47832447000599) (lf 9371873843126332932172) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 7748524300655548481548) (lf 1564861) (lf 1564861)) (lf 1982698) (lf 3449251)) (node (node (lf 33537051025421) (lf 1157559254048997388) (lf 33537051025421) (lf 33537051025421)) (node (lf 12249052440094493458444) (lf 909835981346619412) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1135043461982863540) (lf 9371864802941729341456)) (node (node (lf 163831125213227) (lf 1157533966891794468) (lf 163831125213227) (lf 163831125213227)) (node (lf 981902380739747986) (lf 9224470999834437779482) (lf 981902380739747986) (lf 981902380739747986)) (lf 3285391) (lf 6862945485923151052828)))) (node (node (node (node (lf 2483134469) (lf 9150422815860589019164) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 115459526115370) (lf 16040583343) (lf 16040583343)) (node (lf 5839052823) (lf 9224443983734231646244) (lf 5839052823) (lf 5839052823)) (lf 3408145)) (node (node (lf 96217938911371) (lf 8043618181331607306286) (lf 96217938911371) (lf 96217938911371)) (node (lf 137451571470490) (lf 8781388844198808289288) (lf 137451571470490) (lf 137451571470490)) (lf 16980353243) (lf 3293515)) (node (node (lf 963870386419851410) (lf 9372081028500401651824) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630279) (lf 8781388847497343172622) (lf 1630279) (lf 1630279)) (lf 16980517037) (lf 5829855753602429288464)) (node (node (lf 86441664369572614550765582) (lf 88521021014036) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 61028197523471) (lf 7453223278585886048278) (lf 61028197523471) (lf 61028197523471)) (lf 1702429936701104218) (lf 6346391613663047041048))) (node (node (node (lf 92369178460297) (lf 6862963501421172195358) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686353) (lf 1157562556476244038) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 9002920943954426413126) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 97316511015049) (lf 9372026952319524274228) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091061) (lf 6051171644292049518604) (lf 16980091061) (lf 16980091061)) (lf 14967070879) (lf 3539291)) (node (node (lf 50031738740763) (lf 1157536164036034568) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027399367) (lf 9003083042754686468110) (lf 14027399367) (lf 14027399367)) (lf 140203907735727) (lf 7895909104260166680592)) (node (node (lf 1319057) (lf 137449758998548) (lf 1319057) (lf 1319057)) (node (lf 8781650092566125297806) (lf 9224281846451064619030) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 14020102025499227422780) (lf 6715425574329711493144))) (node (node (node (lf 42334217805837) (lf 9297996769550045495326) (lf 42334217805837) (lf 42334217805837)) (node (lf 466999) (lf 1126034055919255668) (lf 466999) (lf 466999)) (lf 52232909840411) (lf 3260715)) (node (node (lf 29139004465157) (lf 8043708259921224646714) (lf 29139004465157) (lf 29139004465157)) (node (lf 17114325175) (lf 7305604284502109274124) (lf 17114325175) (lf 17114325175)) (lf 2105567) (lf 3441009)) (node (node (lf 120407194820747) (lf 76968632786956) (lf 120407194820747) (lf 120407194820747)) (node (lf 120410416455883) (lf 891802890870751252) (lf 120410416455883) (lf 120410416455883)) (lf 8389599349) (lf 7895981161854204739600)) (node (node (lf 1491118) (lf 891801247240732698) (lf 1491118) (lf 1491118)) (node (lf 16174948497) (lf 7453376403172240179226) (lf 16174948497) (lf 16174948497)) (lf 1056893) (lf 6641539521041959993372))) (node (node (node (lf 918820095555379338) (lf 8043618178033072422952) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622761) (lf 945830694041583624) (lf 12416622761) (lf 12416622761)) (lf 9224371956933029675162) (lf 3440961)) (node (node (lf 1252047979033067543) (lf 9372081008709192351820) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548465) (lf 9002920912068589207564) (lf 1548465) (lf 1548465)) (lf 16711753897) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 725162012908371982) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758980237) (lf 1126008766681628692) (lf 13758980237) (lf 13758980237)) (lf 8523817047) (lf 9372026932528314974224)) (node (node (lf 24741897609229) (lf 945846092506480676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1071946878649974820) (lf 1744981) (lf 1744981)) (lf 3350935) (lf 7895981168451274506268)))) (node (node (node (node (lf 40133852209157) (lf 8043699236229295472668) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288702993) (lf 137447141097505) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 1098987168514752554) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 927837190414786698) (lf 8043708253324154880046) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124061) (lf 909801896485928968) (lf 4094124061) (lf 4094124061)) (lf 14832803997) (lf 3490125)) (node (node (lf 48929945346069) (lf 88520216551438) (lf 48929945346069) (lf 48929945346069)) (node (lf 179225630408775) (lf 909805195020812302) (lf 179225630408775) (lf 179225630408775)) (lf 138554573144236) (lf 6641512492847125954576)) (node (node (lf 7010483411371519295630) (lf 2818842644) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912858267791) (lf 891795194289405974) (lf 114912858267791) (lf 114912858267791)) (lf 139105067163867) (lf 7526983234382605828120))) (node (node (node (lf 900812294652559497) (lf 7600842271570151194654) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 1157555959674814538) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 9003083073541012045894) (lf 8120901657) (lf 8120901657)) (lf 3375389)) (node (node (lf 7674638256168252850312) (lf 9371846809433940754486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 693631310173995020) (lf 4228341815) (lf 4228341815)) (lf 14966972575) (lf 3440993)) (node (node (lf 1270064576834289691) (lf 1157540562082611208) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 14564270279) (lf 82466190835732) (lf 14564270279) (lf 14564270279)) (lf 1144046262788374702) (lf 6420178585559972954128)) (node (node (lf 3557138469) (lf 88520752709654) (lf 3557138469) (lf 3557138469)) (node (lf 7583965261) (lf 7305649328194964455450) (lf 7583965261) (lf 7583965261)) (lf 16980598973) (lf 7896017195049270280216))) (node (node (node (lf 9887797121271134789636) (lf 8043699237328807100446) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 104465954168982) (lf 5682227753418909384712) (lf 104465954168982) (lf 104465954168982)) (lf 67626072694811) (lf 3457325)) (node (node (lf 10182836931263069331460) (lf 8043744288718243676218) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516145) (lf 7305649320498383061004) (lf 516145) (lf 516145)) (lf 2105565) (lf 3539313)) (node (node (lf 8043618172539944263826) (lf 909815644810723340) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1053962173398221003) (lf 1098968476816801812) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 66528305913909) (lf 9371765723749927010320)) (node (node (lf 11342749833) (lf 1157540563290570778) (lf 11342749833) (lf 11342749833)) (node (lf 185823505580115) (lf 7748542322750639390746) (lf 185823505580115) (lf 185823505580115)) (lf 2105597) (lf 7600770212876601507868))) (node (node (node (lf 1171471) (lf 7600842279266732589100) (lf 1171471) (lf 1171471)) (node (lf 67624059232283) (lf 6051225685288554807304) (lf 67624059232283) (lf 67624059232283)) (lf 6241869909) (lf 3547567)) (node (node (lf 118207768879251) (lf 9371927887421373104206) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515681) (lf 738668406630416398) (lf 1515681) (lf 1515681)) (lf 16644636840) (lf 3342715)) (node (node (lf 846764701413228684) (lf 88520215838734) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14832738445) (lf 1098993765584617492) (lf 14832738445) (lf 14832738445)) (lf 205617131094102) (lf 6346382606463792283672)) (node (node (lf 97318390243469) (lf 1098968479837356068) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 7748524313849688014884) (lf 14564368595) (lf 14564368595)) (lf 3514795) (lf 7600842270470639566876)))) (node (node (node (node (lf 9740061028098951421956) (lf 8043744272225569259548) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583703057) (lf 1157536168196784198) (lf 7583703057) (lf 7583703057)) (node (lf 999917878962176150) (lf 1098989367538040874) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162391)) (node (node (lf 9346855575561) (lf 9372080992216517935150) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 1125974681820938248) (lf 8389107765) (lf 8389107765)) (lf 6376087631) (lf 3293523)) (node (node (lf 828750302635278472) (lf 725157614459142152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 117661570236615) (lf 1125977980355821582) (lf 117661570236615) (lf 117661570236615)) (lf 1957999) (lf 7895891089861657165840)) (node (node (lf 1318945) (lf 108860308766740) (lf 1318945) (lf 1318945)) (node (lf 131406606491851) (lf 1098960780235456534) (lf 131406606491851) (lf 131406606491851)) (lf 9372081034555501134010) (lf 8043492068447412797464))) (node (node (node (lf 10403045515) (lf 7822230222052832739358) (lf 10403045515) (lf 10403045515)) (node (lf 7852171285) (lf 1157562556744679498) (lf 7852171285) (lf 7852171285)) (node (lf 14564384921) (lf 9224317903835385970762) (lf 14564384921) (lf 14564384921)) (lf 3408159)) (node (node (lf 14161240211) (lf 9371900852629469298742) (lf 14161240211) (lf 14161240211)) (node (lf 4228309023) (lf 909804095509004300) (lf 4228309023) (lf 4228309023)) (lf 761937) (lf 3539297)) (node (node (lf 120407194837147) (lf 1125988426656464904) (lf 120407194837147) (lf 120407194837147)) (node (lf 1777865) (lf 1125982378402168852) (lf 1777865) (lf 1777865)) (lf 1974385) (lf 7526983229984559317008)) (node (node (lf 99517413531813) (lf 945844442500841494) (lf 99517413531813) (lf 99517413531813)) (node (lf 7583965201) (lf 9002749782979330211866) (lf 7583965201) (lf 7583965201)) (lf 8523833455) (lf 7896125281440327368728))) (node (node (node (lf 95118293049483) (lf 8043744273325080887326) (lf 95118293049483) (lf 95118293049483)) (node (lf 8120639541) (lf 6051171642093026263048) (lf 8120639541) (lf 8120639541)) (lf 121510733373595) (lf 3195187)) (node (node (lf 10182981059645553156100) (lf 9371927876426256826426) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 466993) (lf 9224110704167666089996) (lf 466993) (lf 466993)) (lf 2105553) (lf 3309943)) (node (node (lf 1286173) (lf 1071933684510367756) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212746) (lf 115454224187412) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 139104933028021) (lf 9371783738148436525072)) (node (node (lf 1384585) (lf 1157559254988521498) (lf 1384585) (lf 1384585)) (node (lf 118211795902611) (lf 9002956948562189631514) (lf 118211795902611) (lf 118211795902611)) (lf 3195139) (lf 8855148809891132719132))) (node (node (node (lf 43433863667727) (lf 8043618180232095678508) (lf 43433863667727) (lf 43433863667727)) (node (lf 8254873627) (lf 7748326140072920563720) (lf 8254873627) (lf 8254873627)) (lf 6241820749) (lf 3293511)) (node (node (lf 100615985488019) (lf 9372026969911710318676) (lf 100615985488019) (lf 100615985488019)) (node (lf 2105505) (lf 693632410759413774) (lf 2105505) (lf 2105505)) (lf 1925323) (lf 3441021)) (node (node (lf 990895282853224588) (lf 1157536164438687758) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 44535523139599) (lf 693636808805924886) (lf 44535523139599) (lf 44535523139599)) (lf 13872528070710125068344) (lf 7379400274593406222360)) (node (node (lf 846773498580074636) (lf 108856349114401) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443482325) (lf 7748542328248197529636) (lf 16443482325) (lf 16443482325)) (lf 3260681) (lf 7600869292068403839004))))))
set_option maxRecDepth 524288 in
private def p20602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5c216fc55305bd277e2ed85d90bae159427285168d5f261c35945f98bf21aba4c3c7070c7924f62bd88ed8cbe1b6637786d891d7075c0e248e987aa31b411848e780760512466c45319d123162ec85d70baa24442b989049187131c2bf8cc30d6d22fe2ed85d909f122e617c82f3048122de1a18308916b176c2ec88ab83be13ca452c03b02f519be172866f0be61b942bf48958b961b8c2bf486d89be0bfc17e802b017120662ed85d90f770764279476790321d9c2eb85db0a3a17643dd81bf09e520663b387bb03b207123ddc5d70bb61eec28e48058bb617642eb856709ca145231cc6390dfa18a23b3c5d90baa23b42eb88ef0ece154c40288aa8ecf175c2ed851d008e175447585cb09be133c17e82eb0a2a339427e84ff10da20640328767034e087c1df85430daa17dc30880a700ee084c1d7889500fa239a436c5d50bae23bc2e584d7099e0bcc17581a309120a942d887030bee18ec0b78127051a11c4466812d11d117d62fa86d0900b175c2ed851d03f60be4179854d04951eee17e82f303fd1a0e36986828eaf06fc12542a38086001210ec2a30baa176446285db0bae145445a821c8777087c1df854285bf0a7c2d8421d843a176c2eb82a30a2a145c2ea84d705fe0bcc3ab82df100a01ac0bf42df8baa176446285db1186175c46385cb09b60bfc17c8489054a16c425f86fb05be098c13285f110da1eec36681250a8600b41dd88b68eaf17542ec88c50bae231c26d84d70a9a154463e44bf854a12242bf85b10dc6090e37e86fa843b176c2eb82a30a2a145c2ea85d9118a230c46385cb09ae0bfc179824310da098c10e88a5117215fc37186e50be217cc37d86cf0a8612fc1df85b10eae0a940348cea9173176c2eb82a30a2a17542ec88c5116b10bc21988bf060622da452c5d70baa1764462854f118d21f62a483fb0ac9090e2ed85d70546145c2ea85d9118a231c17c82f305d61954273854b048622942a98a15116919562a484e68c5b17e431642a38546139463389f8854717542ec88c50bae231c2a788b9036217542ed88c30bae231c2e5804703f621f410c82a303ea195432b85f10bea1b3438085b1097e150a45cc93d09ca17542ec85db1186175c46385cb09ae0bfc179817f100a122415285b10df617c436689670aca313c181851d117206fc1db886d043a150a4b3c2f305f2091249ec4e50baa176446285d7118e135c17f82f3114a159c2a98ced135a259c0bf893d100a261c0b089de916b0a2445a4a1594a209f450a4ced8bb6175c4fc81fb06f214724fcc5d50bb223142eb88c705f20bcc12588a50aa627e411d89ac927b175417984d705fe05fc4028967135a058449e89de99d705fc40249878baa136c17f82f905e602ec1228121135a229406287ba927b175426b82ff05e605fc402800512ce175426f82ff05fa0bcc01f80b5127a07343ab81d7009207fc43e493d930e175426f82ff05fa24f405b809f0ead33a613e8c6e99cf00fc0ae4ce58bb6175c27d851499c70f6434ec0010d3a1b142f24ce1817e337e01f800499bb114c1eb42c9859205340cd47f399ba0a6414a87f299bb1fac151881099b71744215849d098d331626785d51989051617584cf033505060a281410009336601d807099af06ac0bd46bb898e1aec1fa4cd58286051c0024cd383560aa4163830099a3151c2734ccf8cf20c620acc4410801055e0ac800302ad331e1e18cc6999311041864cc7895633346648cc70882138a666c48b091a0c32664c3c31992138a665c36d06b9332619883ac998f0d3c1864cc5875a0ec4281853698d709f411a46bf8bf21afa310cc6b0c41330e2f986e49983131c31c86fd0d691aee35a86a38dfa1a8a34bc5f70d76131a32cc48503ea0da432c86bd0d2d1c163838704997f1bbc3104cbd981611546024cbb87ae04dc34d86318db618c265cc4fd0a351e8e3d285530f4532de11482ab037e07fa65ac1ad0246136c1804243837e0aac121411f835a047a0cbc1a9032d32ce27e84e69963170c29b4caf807a0dbc0374cad858e0a1a655c3d918ff31fc3104ca98d8a193a653c00916a132961b0834898ab0d2462a81e6824706b40914ca386963286345869a993f1ac437a4c9d8c1219ea641c40919060c62304c6db0c11326e18b85e18cf217843448348993314042734c9785ca1b4436986708bcf04dc31985e70d1a0d3264ac69b0de31b6c3784c9398aa0d2a648c2e50cda17c432a81f48c471b143114c8f89ae133c17f82eb029611bc05e81988cff1ac433f4c5d801a31dc0008c5d0c6117be2f786528bd719442f4c0010bd617a2646c34d18aa07a2645c31b0bde1a02303c6ef0c0d32261f7830c990f101c642c31b19070f64640c67918ff1bbc34c468b8db61a2a63ec401117d31ee199832298f30dbc18646ed8bb6175c1b785148c2b1bb430a4c7782c204d263ac23318da0f5a34fc6b10d3d31ce362869c98e3176c2eb836d0a2931be1ec823518db1a7c358866498d71bbc32f4c6982c2003406f4a3d89d228f2633c5d90bae0be417982410acd319611e82328c071bb43014c638d8a198a630c34b18bf00043458c5d8db6178a62dc0ad18b300e404b48fb8ae623ea62bcc53069931563288c538d621a3a628c383069a0c6c6258688989f176c2ec84f0989b00e40024c4b8dde19e2326c6db0c99) (ReplayFast.packedGroup 6 0x23144634417882e0422215c335061110360d28265086e0464636857e877b1c0c1a8c6bd0c75098e1318827102604bc3f2426384c6214409588de85bf04bc4f142b7992e150a131c12d0252219a12fc3330641096e27f8c7082db0a040f3410186660c2a050c5db0baa135c17f82f3020202840bf8828824713f42d040a1820217542ed84df05fe0bf417c82f305d602840708123017232d43b787c702da1d9c025891d022625120b6c5d50bb2176c48682fd05d60bcc17c80a101c2048c65a87c709be0bfc08080b90ede175c487816d04b615442a988ff115e0c0c47188bf0036247402487571111096e2ea85d90bb6243417e82eb05e60be405080e1024632d43e38265086e175c48785cb097d05b626f81010baa17642ed890d05fa0bac17982f9014203840918cb50f8e10dc17f80b90ede175c48782a50912068c2e584db099e153443e85b10df617c435a841f1206102c206895d126e029426341238bae17542ed890f0bb224342e5825f0f8e10dc13281230a9a12fa091c5d70baa176c4878489054a004c12d88ff0246097c3e385d9121a10dc132816d018a259c457416d834605b2091c0a101c2176c2ea84db099e0bfc17c82eb024e0664434812b0246241a12dc263014203842eb85d50bb6243c15284890bb224342e584db09ae133c17f82f905d6154421782b7024e0664434812b120e11c4236858507a216b437f85f30d4a0fcc063825a856f17542ec85db121a175c48780a101c20a9424484db05fe0be412d842f03460994063816d823a18e40b64263856e176c2ea82df120e010c050800508d203842ed85d509b60bfc17c82eb191e0484131886885bf111c15b804305af13fc66542bd85f20bac12b42b7814203842ed85d5099e0bfc17c82eb033221a412f826399e61f1a12fc0a101c23302091c12304b704843e341238baa176c17584cf0142038417f819910d2136c091421b8be61a941fa412381ca240c07bc3db083d03ce2ed85d70a39028605085f10df6175c2ea85db121e0a9424485d9121a172c17c82f305be16c467688ae8143175c2ea85db121e0a940d181010bb2243426f82ff05fa18a437180a1115e03cc3e3843704ca046c08c8013018e02e447f876f0032006c43888e301ee06c40df88890092085c18187670772196207bc5cb05f20bcc12d40f389b60bfc17c8121020217542ec85db09be0bfc17e80f30ede02e4013802909f103ce2ea85d90bb624340918903014222bc10d80f704c603cc43840f78baa176c05088af0246240c33681a30bae17542ed890f054a172c10d82e50d6a03cc07b425b849615342bf40f785fe0be426d8125013a00cc12d80f70009096e2ea85d90bb6243421585d7121e12240d185cb09be133c12d8869094a0b0c263889d07720ecc3b388f901220d4419a83ac84b7176c2ea84cf05fe03e410e82b7057a238444e808f059103ce17f82f909b6049400985d50bb2176c486842b0d6a183c2eb890f0912068c2e5802d11c60ef42638cdb01521294483807710d203cc0a2814f0009048e2ea85db0cda175c48782a50346176448685cb01f603f4434821d04b60afc17285d50bb6028445785d909b60bfc17c81250246086c3b7802709f1086e08085db0baa086c10b8871196e2222091c5db0baa00a4016876f043621c2050c66d0c7e18a42eb85d50bb6243c15281a30202176448685cb09be0bfc17e825f02e21f1c2fb84bb085610cc48188e3198203ec07e8869043a0afc172818f00ee02d43b785fb0bb6175426d82f905ae086c0508871031e00b443480fb024517ee2ea85db0bb224342fb843311c610ac48184bb0c5205c43e3825f0cda18fc2eb890f054a068c08085cb129203ec07e8869043a0afc172818f0436028c438802d123917de2ea85db0bb2243412f85d7121e154c44a417184be068c21b80c5023104062eb85d50bb6243c2ec890d008e17dc3e381a5086e099467888af19ea05c467a85d50bb6040443485f70f8e069426b82ff05e605ec093803b028233dc00288e10df2050c15c85fb120e18f4251818a99ef175c2ea85db121e17644868cf1115e154c14f85cb0076050400288e10286241c23d858b0b5933d62ea85db020221a42fb87c705f20bac0708cf381c6095c10e4cf185f20bcc40c824090fb17642eb887c99df02ec473c03b0009040647382f905d6040412b857381fe0012080c21d11ce040400241719052122406281710c720462080c5d50bb2176c48684db099e0bfc17585731206040420f80bf0331239e17f803911cd33b62a6824499d713ec29a4ce589f614da662c5db0baa137c662853a8bef33042fb80f78bb617542ec890d01ee03d44818573043917de66080e1008e176c2ea82ff05e60bac0028039007600f44528145105221a46728ced043a03f448184a519d6175c2ea85db121e0a9424481a30b960bcc175816f0c6e18ec2fd85f70c7a1c0c0c585ad0572161414688e099db175c2ea85db121e0a9424481a30b96135c26782bf19da05bc31b863b0bf617dc31e8703031616b4251858508e2241a676c5d50bb60bcc1758ceb82520a1c4704ce58baa176c2eb890f0bb2243417c82f30a9a154c12288ae914b135c17f82f31149330617f82f909b6048263ec1a30256128c660816e98db1bac633c6bd0c552856020800493f303f40914171854a)) (q (ReplayFast.packedGroup 6 0x186636286188c0b1b6c30245fd8dde17f2263c6b7098d19c635a84c68bdb1acc26342e58ce60b922eec67105c900062ee80008bbf17b400044878bbe00020c5c1a1031506360d0818c85b7175416d43b78bae0eda1efc1af090d0a7e0d783de82b30a7c0ac4171834e05c21ddc5d307750b260d482c8817306bc05c40b3835e02ca05bc1af016d02d60d780b482f306ac0bc4177835605da0bec1ab02f906760d4819c833306a40cc4125835a0492090c1ad024117262ea85c88b0717642c1419b8352066a2e3c5d50b8d17162ea85c48b77175c2dd40f3835a03ca323c6e70c8d1afe11a866303cd19d617284c70d7e19d2335c66b05c91d4617286770ce91c0e11a86ff83d2198e654866280e300e405680708df702ec0c88ce68de70d2c376c3d706c232222a1c03f0a851b961a686dd99420f62368c40708a63212363c4d7099e0bcc1758471051602a2361c32706311ae612682348d1f0efc26386b90da61b441dd45718a96139a10ec21d0bb217542b845e58b26327c347448d8c7a0e0c4bf42ff8bca0002054c2ff0152175c2ea848c8d83027c04146af9896197a352c45707ad182e358860a8aeb103c18d456f88ae0f6210ec5d90baa15bc47d821c8adf15bc2ba88bc8bc7178c000468793ce13a45144679863615e433e866d8d8a1b7232cc6c50de515c62b888f28c7b18fc31e8a248ca70c6c320cc4b0c9518fe1c5838f143d18f61c28a368c7702fc23546398db61b0a31bcc5f069918ae22a8c868c5316fc2c9461388b20d32308cc8b0ccd183e1b6835a8c1b07bc0f34571917615c447845fb800207a432685e28bf310242d645f78b2632541ec45f38176064408745f1881e16b22e5c6530b2619a437b45ad8636168600086790dde177a2a9c6ef199d15462eb85d5113622642c48587191914b62df852c8a87064404d45418dde1b02054c58d0b1602a2246c2ff11ee162447a42ff8bae175446788d30b0e234216fc8790a4221da0a2c2fd00ee0bac109834509ae133c179828d08e20b7c0a2888d119e081c2994145868a135c267847105fe01dc0a2838b0a66212403f888e85bf0d1426b84cf08e20bfc03b81450bae175427c82070716123444d8899112e162416f45259926079a050c5270a4a0282299c9db08b2292a27cc9db0502292a25dc7510ec601fc39f44ad8b7e098a246c5db0baa217442d8523106d121e11580b4890314ac1a48c530d8d0b6e25685c8814f063431e87070c1a18dc05382db02dd10be1e3848d09c510362e9854087bf0f3405a43b78ac612542dd417f835605fa079c0fd04d603ca15ec4fb0a79063e26386af031d092e0c5845b0bf219020acc5cf090215642d84143807a0d62079c43f024102a60a180770bae175405085db0bb2172c17f84df09b6135c17e82f905e6056401c803f02fa20ac0d188ab01721dc410f83bf07761b5435e8611015205c402588ef01e604943e4801b018e2394181890081e7050c0ac8039128a03cc4d685d70baa135c01f82f305fe05f441585d91222137c26d82fd05f202e409289230ee21f2400c801b0096012443988e511de222c1818cb7076d0566002815901e6175c2ea85d912220be417989ad049624042ab8245116105662eb85d505fe136c26b82f905e60af41a181250f92092c48080c7105605640bf424b81e6136c26b824a857b03cc26d84d70616092e20083df017a0af20a1c14302f70ccc62741438bae175417f84df09b60bf417c88b5016e1dc40a181250f9205ec40c842e82f72514491809f12d9050e2eb85d505fe133c175814310d60674677819a8287175c2ea8143008e137c17e82ff116a02dc3b885d91222028426d84cf05f204943e4817b11ca121c00c8873049625b44d0807900f6103444f88fd13560eb429986ec890f22d42ea85d709be0bf417f80b70ee2050c26d80a10bb2244402382f9024a1f240bd88e50bb6248c12584f282f710dc1df821f034e006c055832d0c2619dc34341438286229400241438bae175424388e509be0bf417f88b5016e1dc407985d70baa0bfc26d84d7099e0be4179812502f61f2467780bf0286006c200841d121624dc48083d31209121e45a84db09be05642ea85d705fa0bfc05b877109ae133c17c82f305d60494491896d134205ec3e48019081a33bc43989ab033a2634662886b01c60724463415981e6175c2ea82ff09b6135c17c82f3024a05ec3e4803b000a02fc0ac824512020334458444f817e239a125c0f30bae175417c82f31056031c062890111620c0c12581bf00e910be07985d70baa0bfc26b82f905e605fc125882b018a22c2206c5d70baa137c267851f071e0ec447e43b79162155c48043658d7a18420b8c21f077e029a08dc3030ad903ce45a85d70baa176448882ff05f2136c09287c9086e09942a685cb0afe1bac35e862b034a10bc070811b189e1b9437386b70dc61bf434984df09ae0bf4179887d081a0c0c477836502fe02e4415877102e200644588873196e03ca1b2c0a1076e175c2ea85cb05fe135c26782f3008e33bc0bd882b090e131c1b2834508da242c226844f13ad10362eb85d50b96153417f82f909b604943e485d9122210bc070840d09ae0bcc480830d018e20ac0bd817f00c210ce05d8004885f313c199887d085d0af62eb85d5057910be2eb85d509b6133c20e82bd857a) (q (ReplayFast.packedGroup 6 0x21f20bac02302e90a0e0118282885f008c21744e38046331a180c02319a50a4601184e2851f008c1804249851e0b9c148424784920bb4123425b84b621922ebc12b1021175647d82348b9722444498587111d13e63ed80e30f09137e12684030dcd136e05f846702a9133e3e68835025a20ba17ec07b00f214ca179c2010e050bae14081e884b723740948824843b16fc2fb41bf808611941ae417b8c1602120a2c32702370e1464d40a983ae070a011c5db0bae0bf417980230a2e14541bc881903fd008e08d825b103202a40bd84fb1032046c0118687070605144f940238bb2176c279802305fa05ec17584fb039206fc12d84df099e0eac10984f10686087426f84db099e108c20d80bd189a1c1c33b41bf903213f408d8a5109d227f208dc5db0bb213c427984f9023606fc45c455189f6139a299c8a50691046e2ec85d70236201227cc5db0bae147418189de89af172c0f442f981fe066216fc2430ce10a3662b8650804705ec01140a9947a27b2050c4530db9008e627825b004628dc50885d90bb613cc27884df099e0eac2eb84d705fa0bcc175881913e602a431e89830142258c43681ff03de025c28b803f09fa14cc27c8471051a21fa050c023189e096c054863d1306206426f84cf07560de4050830c8153313c011881913e622d412d8a370bb2176c27884df099e0eac2eb82fd05e60b7c0ff83790a2a0c3405080b709fa02a216fc5db0bae147418189df028b13a452440238bb61764278832704b6137c62784cf0756175c17e82f30046051440c81ff0a3a0b7c1b082f9091b0e0c64d42f9940a279c0f78954828b008c2ed84df189e133c12d83ab0bae0bf445a881906f2145418684fd014202dc0a28a0512f628bc31f82070aa1051626f84cf07560e0c054c0a9039e0be447340a9899e0bcc1758a29051a02a450c814513110be626b82f905e60bac001806f19ae02ec12b40a186f2136c26b84cf05d600e462681cf013603fc45c8199100a338420040238bb2176c27981d109e20c9c26f8c4f099e096c1d582fd05e6287c505881913da17540ff848d0142081c4bf8c5b18b224bc04e800b00460c5c3008680891b0bcc12d881905fa17540ff81eb13da282c50f85d90bb613cc0e884f1064e137c62784cf0756175c45a892f06f2002c28a84fd147e221c24683170c820792443cc59039e027401185ff04fa318c35c45d584b620644f68a0b0bb6137c62784cf0756175c28e82df03de0de44ac42df8bb6175416f4885800e17a243dc4fd19a10b7e44282df10f5221605085db0baa2214291888698fb13fc638c03d06e20d6a636c27d0d7d313e2ed85d519c9292e27f835a9453122c23842d185a2066a458c02d116128962a58467017e0faa2d0c5a1062d278e100876693b70e0c1a449d78d5e08c22f5c5eb03cd26b630285e29357100c4d0c467017e0fb24c6c251046925b617f86330265259e1558221060125764eb89d506012526280820f196125162f581e4926f106c0844923847e216a48ec44302412446661857e921f101c18c490d83b2072a483c40b120124161b0830c914b22943484903881e219a480c25110cd23fe13d87028db70ccc36d48fd840207a247dcc6305fd23e62d1859f059e0b6a47bc26d0b051b161c286c491eb079c331c66304650f961f284030d871b0c18546c58d8a0c5a479c3fb0615092e251824a91e3111c20183ec91df0fec18643ed8a960fb2472c1dd0395238e24385fd004123860ee82530399234e00482fe91a30c9c18248cf869a231e65083d6918b1404668420b841622fe0ed81ca82eb05540d5817509c522f61f883d49177073408588b183ba0492385c4550e15182e3058650915f1a741ea48ab86860c2a452c5ef03c9227619a830a91370cbc190489986660c1244bc20703c922561c18312911b002c2f446dd8dba0d2a445c37b0302026a444c447069921f618583090872124c271487984861b3243bc3d50da70c9c2bbc3ef06150b062bc85770b9a0b0436985c08de71154379487383a20732438c1d7038121ae184830d064e0fbc18c886999020f52433c11300122176077862305fd216e2f48665046121462ef88378d220d22415c0090bbd20a60e781cb032a0a16134825685070a0c14245b58a8e14042d285a30b8616d41804827846203341ea4285850a0c023f2c59509cd1f2624d82b502fd0dde1bb830c8f8f00242f4476f880e102c5c64767849a073a3abc45506420c8c1bd84030e170d3465086aa8e0f00fc0c88543012a082405c46fd88aa328c35546ef8422072a373c3f1047e23a236dc37b0641015604f80070bc6181402a46d38d2e1c2a363c03f08651b161a486bd864e0d8418445538aa6121a06ac0d5019608c431080ee8d6f0cd401846b588aa09ec1a682350d67199c34846b18b7a15da355c45507b1173e1c2831a814f068c053424b8342092a25fc5cf097d1a1623e8c7c8cef1614363448d8a3e12322bfc5d10afd05be0d1816e8b8317342e045ab8b9e16aa055c1a7015504760d2811c8233069408c45b18b9e16c22d4c5cf0b5116be2e785ae8cb719dc32d46698d7a1a122efc6690bbd199e33486668c4f19a4313461d8cd21872300c6690c0118d635886348c4b1ac4312461b8d62186a34ac6d30d29195e36986568d271bf434946738e0e1aaa319c6c50c65) (ReplayFast.packedGroup 6 0x6ac513841b080e207c46b812910bd13962838a4305ee13742c184fd013213942a284f10a320d0c199836d1276289c51d800b080e115467144e58a0e290c27e8099148e139451d8757144e0e0c31544e586da1394199898282470bdc26e8583024615143dd412385ee13742c184d105e20ba42e4812303b213cc28782450381141e17b84dd0b060bc412285068a4718540004507813206a40d585070a4604b409787cf0aaa1f82291c1a9035614242aa88430252200a284c1a90356208a283c0990a0e236c2aa88a88a0f06a40d5880f0aaa20f409587fa89cb13442708ccb06da01041d8835685fb00f41ae418985ee137450c858309a20ba427885450a1e17240914099835206ac0ab809909b206242a58a1905d20bc417b82fb12ba137428389dd05fa100418542fd89ca1a6417e83d489cb0c9c27245078806101c63d89ce89cb312c1998319139d0ede203886a85fb0fc44c7418989fa168c2d284fd0fc9061627e854509ce029c2ca8514813306a40d58157139a061404c84d105d21714053c4fb0a8a14da04cc185035206ac0ab89e109a20bc426c82e90b8e029c2dd82fd035206ac0ab89d90b7e02642e5858b113d02660d481ab02ae276426882f7035e0bc427082fb05d2081c4b880990312274c1d581cf08a6257420b825685fb06a40d5815713ba276426e82f70b0616fc484854f1215062e1d189f2830b06a40d5815713c209f40b880a7035206ac0ab89dd04021bfc119823f131d05c626882e90b89029e0b881a90356055c4f081ad0a9a029c17e84e504fa21243de88df030a0b1425385bf11b227641df83b70a6e1b2c10089870316038c38143b7843e10320c2c1ab1016061443f850f0a2223744658489054a012c1db41858356202c0d48157030a0a84024850d11ba12241dbc5b1077a05ba17ec0a702e206a40d58157076e0bf427385070a12061443f43b7835206ac0ab827d13c10bf60d481ab02ae237c46c84e709fe13ec4e989d90a46148464641fb8b7e15ea053c1a90356055c4f0817104fa0edc05381e70c9a263c00685e2814f09f40d481ab02ae252c05381fb05fa27222c3c4ff076700f41b8835c85fb09f40f3864f18c625ec4c740a7929606bc0d481ab11021fac4178075094e0b1423e836106e2274c62a82fd0766029a1dbc1a90356055c4f0827d02e206141db837912950ede0d481ab02ae061402488130b0e1d7c408418583d606bc0d5807512960134024880682e306a40d5815713c206140d781a90356055c0d6827d0e321cac0b88752830b0bc40d481ab02ae27840d785890eba06b41db827d0e321cac0c287588b1306a40d5815713c206bc17881ad0e621c843ad876d0b121dac3aa83b7030a1da23aac1ad035e1c840d587310352055c0b887548ebf142c3af836d13a51d7e0d481ab02ae0bdc17882fb05d2114c32a895c8ebb1d742c585870ebd1d763ae858d0ee1062602081af03520622299c869063506261008092830f0e2c1038532830b031c4c74171818a263a0b2c2430b5d04660c283bf043e19d4172816502d20d946338171030604620c2c21f0312061c0c282e506ca319c43148b3835221240d582c5057e098c45984dd09a20ba451e88f6909b15342bf480f835206ac426812b101d175e0d481ab0bad32160d481ab035a1df4095879490c705c40b081189047208c094886290cb04a4244886498b306a40d581ad0f3e04a43c34c4f835206ac2c6858904b5213e0d481ab0b0e175e2eb884e8eaf0ccc3ab435b86de31c41ae835b09c60c22528c4071179225613f84590c2616fc2f245e187060c2c186832706c2178444a47d38346069c0d0872500521f4a525c63102652926103852a947f12440be4a3d8b8a23142e44a3780d6223a517c22b01710ffe1fe83ff052128a619183c306490aae1558240943f0acc11081fe82f705ec0f44a1989fa151c2d985a294230cd41914a0b871618da25cc4b90b8928161b7835886630cc418549fd87ee0c2a4f9c50306bd27b629c84ab06b9279e0ec81cc8a5b080429641bd849a21cc0de49df835e06a404a4989881631ba4c1c4dd09b21004182497f835e06a41ce809492f708ec1194417835206b405e841692cf17f4243496384d60732046c3c5011909be13782670399256601f81910df602ec0a9849102fd0ce619c8320884b0e142d64421884a132c21044c7877211fc263495589720672497c36f061107e62208439064507de0fb81f9051d0d6e020839d06b5233e1218644917309540e748b588120f52452c11301ad008e0e682cb04ce008a449c67b062d0236112808d01690b3e25a82ce900b12a440244b389660b42448c453119d223e24c817e83c307840e248878422073a43ec1d9038521b622983d8906b01e400f4025822600921f6c46307d920660ef81ca900b10ec21747c387160d323cec2cd020a12cc0ce4707896e12e429e409786f6027404b46dd88b2164a27bc1d909ed187630e86a08d0f26cc4928641835e06b43204677931605844d8464183ae00ba31fc409190918f614481528c4f06bc0d481ad0f861c7c03d879c8c17189c34040f7887203da300c0f90241086610c840c859f0b3c2e2453986da292a29ac37906110b4e2a280b705a614d205bc5450a7101ce039806f045602da2edc5450a31008e01189668b6b008c2da45d98046)))) (q (q (ReplayFast.packedGroup 6 0x281205bc4fb016d07ce135860081ef12a407b417189f60b4a0b5c2b1146d05a6020897e82cf0b5425c416385aa2552097c445116104b61e280b482471514279411d87860c2208cc475099211ca055c40f0631029624785ba8133167414440378032134417485990b89007624485b0803302640d781a9033e06ac0d681230a9a286400c80370a121744052801d10921ef43ad8171086e098c25380ab05420a740b58163054a21fc45488dd0ac6144c46a88cb0436131a055c0370352007442481ab0132048c50c817104c60b1400c8509035a1ef41328437035e1d6c2e8854d033e02ac43f82170cdd02ae01b801d033e02640d48849035e1d6c05281ad0f7a006428485d104ca06ac0918a1902e2098c162843702322364253854d0a1e144412d88cb091216c41dc82de803b029400c80370a12048c2a6809918b210dc132801d097e096a00ec099006e067c00c8509014a0a5c62c8265035e06a409487470356048c50c817104c60aec055801d0ba214342878857099e01d4025821712d21774140865703e502ae2e8821f077e0ada052c019006e14242e881231432153404c81af0352067c0d581ad10161cc43c387dd086e09940b88263094e029414a829905261fc441288030a26158c40b881d1222131a052c0ab035206ac01b87dd0132048c50c817104c6129c40582b9003214240d6878704ca10dc0d787310ba215340cf811d042e087c05287f1003a096c28885ab102e090c1dc84850ce104762e8819f0cdd02ae0d481ab0132048c50c803702e2098c40587dd0572006428481ad0f0e099421b85d10a9a067c13b8c4f0cde02960d581af0e62202c04c8217043e1fc4287801c806f048c50c809909a206a40d582e9006e02942c684e4814b026401b812d035206b40d5812f0ee600643f08265086e17440d78725024628642a684d1033e0ba405287d5077211e42bf86e90dd617d434b83bb09421f7c13185450b8d02960d481ad03561dcc3f08265086e15342bf81ab035e06a439286e30dd2090c2fa811d0fc614341dd87de806f0064091854d013206bc0d58c85101e10dc13280370e56029405588070afe1b8c37482430bea0eec406850d0bae047623d85a8815706a40d587d1094606bc3958c8504ca10dc2e8819f077211e446140a5835206ac01b87d1094606bc3958099190a00644078265086e1744091854d033e112c05288070772230a052c099089606a40d580370fa2128c0d7872b190a006440784370ba2048c2a6819f014a1b8c37582430d2e0efc406850d0a22175c3f985b0814b02646428019101e099421b884d024500de04c8c850032203c13284370ba206bc0d4819f025611f439d80370bae029422c845101562114286868f109502ae1dc804b0ce21a4c1b340a5835206bc39d81231432153404c81ab0afe1ba42fa83bb109614342878075108a133c0268968806f02646428019101e099421b81230a9a12fa00cc123143202640d481ab003200dc64280ab025605c413180a5109e047442380c7135d04760d48561107a03144d740a5835206ac04c8a19006e02ac095817104c612842e681af0e7611f4642854d033e15742af8847107a10c4063825d014902ae04c8037190a28642a681af0352067c0d5872b0fa205c425182630b9a02ac2ae855f10121fec23b843104ba0334052c9af08b2115c4d283f309fe0ecc35486a3128618b433880a5023902ae0d481ab0fa20b1425181af0e5632140d685d7109e11ec2d486f90e021c142fa85c10a3e0eec40684ed09d612b43f340379432153404c81af035206ac0d6812d025e1c943b9817104c6163425082bb006e1f8c14c85ab0df21c0438285f50b82147c1dd87df09da13ac25687ca806f06a40d681ab0ee615742af87d90f9e03344d740198246286404c84d1035e06a40d582e90156316400c801d0ba6171413182bb04c21cc410f83bb006e1b5c366824302d20a641498167104909862e9809918b215340d781a9033e04a414b8747043e0eec36b86cd0ea2090c12e88430abe096c43285b082d315340cf81ab0b561d44412825d02cf157c401403784fe026200cc0ab0246286400c401d835206ac410812910c100660d481ab0132134417485c504c631640d781ad0a8a13b4275803702ce103400c801d0ec1059e0d481ab0fd204a441640ab8246286404c81a9035605c413180ab0a0e2362055c1a9109206ac04c8123143205c413184a70b9a22cc0d7875b035a1ef4405819f043e0efc1dd86d50dae0d940b3886f09de232400d8435015605a434b41678032098405581670ea1141e0d7875b035a1ef42a284ed09d621bc256c0370032103649f85bf1271048e17884d9024616ec20684ad04b6153c28385098132142446d450785ee13742c1425b813206a40d5825a895b103417884d9024616ec04c84dd05ee06a40d584ad025a04bc3f1854f0b061f82256c40d05e2136409185bb0132137417b85d70a9e160c407440d8246293417884d90b76026426881a903560ba413f84ad0a3e1514206884f09cb1714131440d835e06ac405875b11ba236415284890b62087c1df8879081912b6526809909a206a40d582e90b8e12b452341238246062627e85708247141c27e809905e20bec521812313ee13940c4853708aa28ec1d981fe83130ccc0c445379486026426e84d10352) (ReplayFast.packedGroup 6 0x147c13787a10f2608640d986d70cb607d21e7c49b0a390d6e2648178827f0b3409f84af0ae60662134c02f04d208a21a0c573032d078613381e0867b0b3412b422f879e08ba0fbc26b061600a401681d7823e064e07a800481b703cc135817909a6124409080f507cd018e0d381a100c628341ad89b501b60fbc0eb819301e603e4185830d064e00a43e98745093200141e980610e8e051c0bc419380c628341ad89b501b60fbc0eb81a50346067c185830d067a0d042fa82cd020a064c3c283d30f0e12bc2174193833e1264148819302f2019c0fb45f5834a068c0d381a10ee61c3c24c806702d600ac3f581c30f1e1e343c981b313c9075e0d281a3034e068405d80ff01ea1dcc387830d0932019c0bc40db86b626d40d281a30342075c06d80bb01fe03d43cd8773092e05e206dc1d7129e018c50680db13ca003c2fa80f30c0917d61ad89b503ae253c06d89e5001e018c50685f5020a181636a88ae8beb187408440db834a068c12685f5046e08c406d89968beb075c4a781a3034e071c0f58997001a1c1402886050c2d0956291870483ef06940d381a10e1e00146778c4d007a272c0cd8a07095e115439041d786b626d40cf824d04a609540eb89e50bea265a0ebc1d703ee070a114c2b1051e08a430f45f5802208ec2fa87049007292c34d47f3892e100209ec13d0fe30aa465640db8cca186c06d46d5880e28444ff461f845600ba1adc063141a09344cb86d50c3e188c30a867d0fe20d6c38247f18daa188c33e861f0c2a06940d1801113ca23ac11b80db06b70fbc1858327066a0d6c4ff40d7916a1b4c1ad406381ae018c4cb823b11d62792310c2b100be05da031c24d00c5035e126823700c7265c03189b5034a06843104063834a068c0d380bd0bea036c06b83ef002200344f2894f061a0c2c002806300c201740e1802d0e191e8e0d281a10f461e4a3f5c2ad02fd0b4e13582d2831b0b0c0c647e984f6198c20647e784f61944332840d0fcb06dc119420f841e22e2310c2310c4203aa169c43f13f10b1616282d28fc71f8c5e08bbb08a62ee23f1ccbd08b2115c5ff40f1995603c23f0c37b0a711f7e24c817c845f08bc05a47dd8a920faa3ecc2310cbe1f4662580aa844f0b2c113828e8f9f044c00480dc8827104c0928106892b151428c8515056612542dd47bd8a920fec1f447bb891610e425482908ad315a43dd85648edb1db418547bb855e09023dbc26704da159a3b8c8fb04651db6186880507d51b0630486c0804b0024012421f89fe087a1aec04306b910d602184348ed702142238273030205723b4c50519a11d860ef81cc8ebf0dec05b475d8b6632e23adcba901762f4a278c54509e10d3e1a785188eaf16cc28b435d8a0a0d7221ac505086917462e888c28eab15ac2b282370afa08c447685788ea32ebc05d8bdc8e632f5405d8baa8e0b068c0d280d88dff2edc05d8b8c8dd72f0c05d8b968dd32e9c05d8bd08dc713fc60846d58342069407546cd88a60e0c31f4659968a02ec59c4591880e08722c4c2ff18c6196411985890b211b2e12889888d53115c22a8c308adf101c2b746978b6614522c7c5bf0b1d1a4e22a834c8d1f31fc1ea466f8b7a029a26bc5bf09ad0ece1d985928bbb0d842ee465d84a2102c474465783d61462316c46d0031187620188ae8c0318741ea45f5890a08c22eec455118e0ae22ebc69f0d49174e10381e88b9b09f42ea45cb8a4e164a2e4c4550c6d171e13e85fa84ef0ba426c82f1051609da2b8c5010ae116c60c185b105fd17166158547185116d66108547183d16c631180f085d7081c17545ab892e01ca2d4c2070bf51696011890d05d20bec10945a3973202ec5e2459f972a02ec5e0459d88b20d2a0ecc1030399008e48681d9038a008c0e145898b4e16222ccc27b04fe2fca2cac5050ae1162611b856a8aff0ac40bb4563847e2fea2b0c2730469157e11f82308abb0aa40bb43a7830609ec0bd4397874e0e5c148445188a208d21aec46906b91556056806e8a9f1a7c36f453781ba039c1ea451384fe3062288c25103f5143e1c286368a1b143405f80bd16f914365dd80bb172114265c780bb1771141e59b80bd16bd13b6100888a89cb077c37744cf97fe02fc5dc44c784fa07a225fc1a3034a035a25cc0bf16a512b62ef8385106d129e34889da894712640bc44a186b6320445a44858c2a1972218c5e904f610c223dc02f053e00d223bcab501762ada23ac23d04762d8a239c6070101114609b86350cc9112e332823285ab08fc16a4437849a221a21ac46906bd10c632881e6881b09ec0f343f3839a072c179c24d05e50f0e59a80bb16810efe5c980bb17790eee128893c877308fc06e43b38cce1bda1d5c45504c50d9e26484d507550d96112828e86b7102418c4337880e0c6a08fc11f02421114019406d835606bc03642db85b6167a142c1cf050a072a16fc2a919ad0b5613d823285a7228c41d80e50f5d0b16162884101c61eda163c26b02410b1607480e70f250aee22a827b18e90ae622a834a856f31fc07742a783be00d214ec33708260c8a14cc48b09260d7214bc45518c10a5613d88fb18c90a4e13f845718dd09de237801884cb102445742638d3a0f5a130c2c704ad05d601d817484bb00f41ad425b803216d208ec3c10239090e1538098843f0db44f6421b807a)) (q (ReplayFast.packedGroup 6 0x69c386877f006a08b40e4877903c61df416484cd095e12dc05a87870f060c7c02e803d06221e041a38a1a805b068c0d28029034e1c340d08773010e15cc0d181a5005206843b982cd04ae068c0d28029034e1c340d0877301161de4031802d0eee078c3be808705da32b4023c149000900b60d181a5034e00a438680ad005a0bb402f402d8346069401481a1067a1dca014c029059a00b402380ff02720162023c02d00520b340cf806504ce0ab41478047015e01840cd84c902f9011e0318029027a0b34156819f04ce0a3c02381a5034e08a4017822300cd0196023802900c6130417182e105ba06940d3801300ca023415482b5015201ac04887170e261c6403387110e46023c0d9813f03a61c84322858b02c9024604880a880d702a404682a900ca011c0148063034a069c0e4806b00cd02a604682a905de0194023802d00520b3403181a5034e02a40e48067016a1334002813b033502a6023802d08f502460358028811b00a4016806102ed01ae043800480cf1c5438981e30e310196023802d00520b340cf82b10452017e17a81e103fd011e014804700be018609d800480bf00a401682cd01f201661ad8198805b00a4016804701f20b3402c8c4d03390166014802d01f2132c163404781f20b3409c81f309960662016c029059a00b40568039005e001407f8139033212dc0e48c5a805b00a4166819f005a01640588047051e05cc1a04047805200b402c804702720012023c2cd04a6065a016c029059a018c0d2819f034e09a4017871303921c540f1813d0e3100a60d280290342069c387806100ce1e5c032878f015a017c0b98063033e33540a0879f0f2a078c02387910f32050c016834704ce02a44d18793047627a2030c1a1034a00a4030878f05620242030c1a1034a00a402f806300c205043ca81c904dd01860f581c303420694014805f00c60184046878f01220aa415687950f26078c3c881c900d61e32048c17f111e125c186408d856207fa030c1a703420694014870f00c608ac112878f0f22078c3ca814100bd00b61658364805301843e4802d00c2017c014826b0886125c090817f01ea0bbc1588005007e02d411783c90a3900a60168029061501ae66a81b3132208fc13e89f5143227ea016c06104d6017c0d381a1002600b439b806b05620aa415a82ad0e761d240d081a70e721cd426082e305c20b7466a87470392162c39981b303a6233c2d7406b8596067c0bf888f044e0a3c24d82210a3900b6030805f00c6069c0d0808d01221cf4016806a812305fc24b888f11a1023615882a90e6a078c39d406b8342069c079874504d6049c26082dd097a050408f873b01ea078c0028735028e0ac43a3817f092e126c3a1874907a6162c22d86730df216ba030c05f04d601840358063034e06840468cef0282047c39d81c903c61cda046c05f04d601840358173033e00a4058806706020a3c16581a100c609ac04680db088633bc090408d87de0c1a035c1a703421cd4014806719de0702030c05f04d601ac6778121088a110c183405f834e068402f8091011a05640c980ad0e6a0ac4030419381220564135842f02f1056604681a5034e0684387878f00ca15fa046c05f03d602341568cd702ee1264038408d8122017c0d281a703420234056870f000a09ac07a891d03ed02360bc84d3011a09ac0488192811b024402f8063034a069c0d0870f0f2602bc2ae879503c61e44165808d03ae05e424b84990f361e5c0d081a5056a1e940ac87010d2a05e40d081a50f32131426084910f3e0d1c1b141d7834206943cc81a70e1e067c0fa8a3f02fa0a3c3cb83590f3e125c24d826d068e15b43d18a388123017c03181a5034e068401c821901221c3c044879103c615743ca409180be00e40eb809081b7211c0f188388123017c01c81a703420244251873e812306840d3805f0432018c01c817705521cec0f1873701221d0402080f302f21d1424b84910e86036c3a383d3068e28c210cc05f0072069c0d082190afe1cd210cc62100be00e40d281a10f1e075e01484a30611070648e830680c309ac297405f8432017c030806700b200a413583070886064a030c17702f20bbc26a80b480bf017c10c826b00c6069c0d0873500c203cc0bb81790e8a0b9c17782a9056a0ab424b84910e761d2439c874301b61d1c0f1855907a6162c39b8a451482096c1094061834e06840e0873f00c2126402f8735043209ac03182df0e76078c39b81c903ad07060d381a103821fc439d41c180be086403181a1034e1cd40f1873703921ccc13583cf055a1ce40e08530879f0d840cf8227079e335a02fc21904d60ac40bb805f0a5f335c217c4d30327064c0904219834a069c0d0870f04320ac4032842f09aa05f210cc1a7034206943878063098a0b8c17082d9097a067c009878f0fe21e540f1879103920b2c11282130f1a147c2fa828f055a1e4c0d981d30c8e21c44e387090d9e0a042e082190f4e14bc3d045f5834206943c7806304ce02a43c98531836609ec4e3442f80ca0f7a023c063034a0684023826f83c61e420fac0670fbd011e031826f034e06840d2870f044a023402381f484df069c0d081a50e1e0f1417382ef05620aa415a80b50f1e1e5403381e30f22084c298851c83eb131417182dd034a067c0d081c90596084c298878d051e) (q (ReplayFast.packedGroup 6 0x4ae4b5823b12e5043613987708207319406dc00b11f5033667185e9088e19942b080188037033400d830f09ba13440d484d9035a106c086824d0802036c1bd8103080e0c2c19383130cfa318c639823500c604aa081c1af035a290c4d3855f0cbe199462585e9062e002419380311265036e00d830f020602ec09c800301b6141430740db80360c3c06d81028257101c1ec40cd80360c3c06680bb0205033609c801b061e04ec081401b819a02ec035801a8207137426881a9035a24da066c141003501ae03581388037137426c8401003604044ce401b820606a40d6801b017604ac11d823f13ee33bc4b2810702121904006824d080624ec06683d50d42199c11a82730293006409ec44719c503360d781ab035a0334069870d013e1b1c4c2412b8176040c26e84d1035e06a427081ad0256289c0838109049a100c11886650d3e0f6422381750d6e2594442893a825702ec0d481ad020e137c084401b85e20bdc12284d909ba100408181ab035a006c4ee823f07e220043da80c305e20ba41438019088e098a00dc103003608fc51384d909ba1004080401b85e20bdc12284d909ba10040d781ab035a04f41f88a270d6e24ec095877b0e52006c19987fc825713440d781a9035613640d680c702c21e4c4b2812b195e11b43dc413d835206ac400883f025604a463a410389ba0bdc0d482f109b206b45108103049a041c05d8139134e21ec5218401048a08fc09e4147835e06ac04f81610e5104f64ea81ab05e20ba40d68a0f050e09ec3d888a7018e1fea081c9a7020604f40a0c87b027f04e40d481ab05e20ba405c82890086054a09ec4dd05ee290c2c1833309ee13a44f7406b99a2141403541038176040c09c813b99a2141406d413989a209da081c4dd05ee0bc426c8a430802091411f8139020631ea09cc1ab035a22843d780c70ff104b6004800d123503ce00685de810f06bc0d4808701e604b4027873500fe1d2a096c1af035206ac393807f0e4903ce0d481ab009a01ec02587cc810f018402580f280c306bc0d5874d009e1cb202dc06100b6021c670808a810f062402dc061010e0bdc174806b007e016c09e4123934a08fc51d411f925a044c4d2409192de04b448f406180c2047c091818900b7047c0d481ab05d20244035815302aa090c02d4123810e0bdc174813c80c3021c486800303d606a40d6820100c204ec3258139020e048c20b81e5140104e609c813f136d048e05c82fb10f60ba410981c9024504ee03082fb05d2084c09c800309ba0bdc0d481ad0c0e050450e89bd082e041c05c81c90275050603082010272000c043864103d606a40d6813f140225dc4db8929082e04240478a0f0806254404f800700aa020c1a38ce2827f08040f581e50ca20bec17482130272000c043813f0392071417b82f1048a15442a385490171048e17b84dd024504fe0d881a9035a041c34387c71315018604382f705d2018409ec25713cd018600181a9035a041c084824d08060804043864103d604f43258689027e01840f28a0880c3000c0f583850b9e19ec304808303ca24a404f89511112018209fc1e512ed04f662586d90af215f418c832709ed04ee43d81238b06048a09cc2f705d2038412b89e7010d04b6433896a82430d8429240a9824228740548a2282430e141c78a34823f022c05880b881f320ac340857481e706a40d587f700f21f5a06dc0bd012102e626882f109b20ba4144846b003101ae26882f109b20ba403540b1835206ac17882e9017e136c31e408f8006134426c803b011d024626882f109b20ba405d806a810f06bc0d582f105f607fc043806f815a01bc01d808b012232ca057c3430a6902b60d781ab000601ba054c383071625e2048c08b09a213642a5808f88da0182046c3db0031022e26884d908e2019a043c2fb05e20de40ff406b850e18b2033c01900cb0bc4174828880c7111c139801880c3137426881a905e21384174801902ea0a1a02fc2870031016e2cd84e680b3182c18c402d8082026a015c4fd11f100a611680b8804f00ec01e8470802700ac00980f904d60cf2009c1a30052068401581a70e4a009c3e980130059011e2a284f4806b00f4002402d834606843e584c509860b8c17081d50c9219a4196402b8052018c0d281a3034e06843b9870d059a00b43ce8785005606740b18197099a12bc25b87870f0600d4023877700d21e040a18347137601641928a1a80b310242278a30808f069401481a303421dcc01682cd0056065c0318163033a133425b80350076069c38680b1095e1e1c3c582e305c20b6425e80470ef2084c002851f02921df42c685c10e12191c0e4801303aa1dd2023c1a5034606843b981e3008e1df201ac1a3034a1e0c3c581a70e1a08bc05a83df0f1208b411287770a4214ec4af81ef038627c2015c029005a068c0d281a10ee61e743c282cd034e1c3407f800500561ddc115805b016a04b414f84cd07921e0c18f877f03361e041888043029e286c1a38786805706940d1802903421dcc07f8063005a00140d3870d006a0f3401580b505de08943bc81e30efa0534656402b834606940d380290e1a00d401581a10ee603fc031802d000a0b341268cef00ba00f40cd8781095e12dc3c38783068e274447f8201039500d60d281a3005206843b980ff00c600b43ce8785000a) (ReplayFast.packedGroup 6 0x2294013419b86da13fc28a412d934a0e2c4d44123835606bc091806f995e0de40374123824604b4006800f132504b6091894d0022250a091c641025a048a0ccc23f0589065e0f78054832704340be804b0307013c389417d835e06ac0d6810d0eee01343864063804e0bfc319806280df06bc0d5806e8263064c0be410d835606b43c081af035a1ea4024871a80c7060c09880630219064e0d781a90356064c3ea80490e7d064e0d781a90356013c026872482fb06bc0d481ab10621f34025873482ef01fc2fd413b835e06ac3b1888300922052094c1af035206b403f807d0e1d04360c1896c81e717a4061c665131902e626881a90356136400c863b02a502b612b81ce81331b042f1408b8022338a02bc5e90de9009e00d80c31386009c1b0805711de26fc18683ef05e20ba4060808b07ae111c00c828906ba016c3ae408b8036009c1b08057015a251c079869c80af006c06189c300ae009c1b0805b0eba23bc05c40578036009c1b080c3138623bc02b406b87ae0c5c1f788d080af006c06189c3013201aa013c01b004e26f427f801b0116251c086805703de26da062c0bf0189043600d89b300ae07ac43e4057803604344b7808b128e03cc0d781ad0252249435b89b90bbe000434086a10c06015c09d89bf02e6051e43b890e8277006c06189c30116251c01389bd0a920fec1f284650ced04a600d808b00aa251a086c01b035e06a44db8027137a01040498211138202541bd82010116251c07985df0bd21b24328852b03d2079429f827303d60d3c00c40f3803600344c5408b8036009c09d89bc804f006c01380c310f6270a013c2f105d2009c032c2890031009e1a2808b003613440d481ab09b2111c235834b017e1a440328153004e251c00d80f313150346238828b0031032e1fd87dc818f016c0e14053935a014a04cc1a90356010c04c81548187030c2a682f705e20912062c1a90356065a061c01b131608fc06183ef003605f44df898b018e03144a340c78036003400085e90c2a19946348233136209cc00c8467138a09f44db40c582ee06ac0d78caf00b6071a061c01b02fa26fc4c580c3019608fc4b780c5033622ac49280d10202031a068c01b035e06ac6578465128e051c4d840c7803626e44b784d1035613840d689bd075a0e143d980c70ffd032e061801b02fa26fc4c581a9035606b411f80c50332032c063879302521ec2065c1ab0ff6006c4db80a904f626c2062c1ab035a0344065877a8187006c0be89bf131606ac0d680c512de064c40087b5018604340d4883f0356200400d88a7025304a44d880bf007e054a0c9c01b047e262a062c01b1316064c08080c4833700640ccc273047e1dc20c9c01b02fa26fc4c581af035206ac6578947032605844d880bf032f119402181548327006c4c581ab047e2002062c01b137201dc26881ab09c206b44de83ad070a1f0440d80c5115905f600d898b07e213642a684dd07a210040d6823f0f6a06ac40080c3047e0fc434e83d7088e043400c417789d226ca0b9c01b080e103c4df41658036103c4d841638706315a0a8c967003d053e1b08296829b003c0f785ea827f273c4ce816112a504ee0d781ab195d04e6397874f009e1d92095c1af035206ac04384bb025621d402487f4825701e403e8852816324141a5409988ca11a409f408d864e154a022c0110aa500be17882e908c6006414380990161006e01780450036105c05e81a9035a041c084808d07c60f740ac408d849a04ac04689cf027209cc00c8467145609f45004139849a02344e7892b05e20ba4058803b12a6027c09c801919660a2209cc1af035606b41ed81510eb21cac38c80c713390236495808d140209ec2ea412b85e20ba44bc8a010152273c143827b003208d422386650c6a31344a98c77133902a601f80b0811b00244ce402f835e06b40ef802e808b02341a1804481330bc41748043050d011600d80bd035206b4022809907b6042204cc01b082e026409580bd03520bc417481ad003209cc14382890162010c2a589a1020e093427385010152053a022c01b017a01140ac412382762482022c01b082e023404c812b017a0c9c17b81a905e20bec17481ad0212100c1f184e7008a048c0588043061a0d8428585510152084c2d283150396090433d84ef0ace1a2c1a48a3b09d227aa091c4d109b204e41aa8470808b006c20b808d035a06a405e810907c6139c2018107049a0264095832705ee06bc0d582f105f60ba423184670a02165c02d8139008a02a41098075062a24340e583610cf619f412084ef0d16318c2b38349024608c204cc01b017a13440d482f109b206b40848c4d029a05641f184e70132256409c8041196611c204cc2f105d202620acc2f105d200641f5854b051105360d4801b035a02f408482e905e20f6c363805e82570234193891f12d6002400d80bd035206b42ef86810632100c084408d803602f40d781a9035a04e408481070062100c126814d011a25ac48f80090bd2199436f82310af204ac2be84f6811b0bc4174803f050e0234185414d803602f409c81ad03520424083824d029a0e1418583db003209cc0a7c4030c2208d20a6c4dd09a206a4270830b07f60f6c0a681750086255c4d28a3b001a248a0a6c2f105d20f6c02f414186da0c2209dc007128504e600d80bd0009))))) (q (q (q (ReplayFast.packedGroup 6 0x194234815704e6099406682331286034c27c4065809a256c0138409024604f4033406180c202b44a94061804e01344ad8123081210940478940809b00bc0628957017e012c1b08123015225042ef869106960d24223837b070a05644a983030641012e03a80e300c225040258095116e247a025c9790246009c00d84dd09a2260420e84090bbe1a4402580f7088e04fa025c1ab00b625f406880eb0696013402587ee80c3038c03a8123004e01844a9808500ca256c20480e5084a255a032c95312a224540178123004e13440d781a9035613840d680c5075a255c4a1838500ca17a42ef84470ca21a440ab834904e617ec0f380790e3a1cb403d811705420ed4342408581c601844a98951122a01d401781270246009c26881af0352067c0d584e1035a0434062805b075a255c4a1838510a620cc03287410fae178c10b82a108f218240b780850f320d44101811505c90436071806112a601d4013801b09ba13440d484e112b6107420480e5075a255c1c2885881cb038c4a980270812048c09e80f680c3038c03a802f0036137426881af035206ac0308043018a03dc20e844700be14e41bd80e502e621543ed804b0e8903961848327035e06b403d81730e3e06ac0d6878500961efa03dc123004e03942ef86810629018600d84dd09a2138402d83ad0262018403d842301d7009c098810d01ca06bc0d5813881c700bc09181af035206ac0d6830f0d6e017c223815704e604ec07580ad025617ec22380f700b604c409180271252027c071412b861e017c22380f700b604c4091802700f2038e08680e501c60332056c123035206ac017830f00be111c0ab827300360bdc17480ad12a103ae09d830f00be111c0d481ab005e055c13981ad035e1adc09180270256254448d89430226234c24385fb0c4617f410081cf039609340e8883501d504ae09d830f00be111c0d481ab005e055c13981ad035e1adc091801b05ee0ba40b4812b125202b62fd8201015904ae187805f088e03dc02d813b035206ac017815704e6048c013809f021a044c4cc812b0bf504360d781ad021a060c0be412b82760c3c02f844701ee016c100812b035206ac017815700ea0bc4174828909a213842b883ae82d30c3c02f8447035206ac017815704e606b40d786b70246009c5078933013e259c2fd82010396074400f8113134d04ee187805f088e03dc0d681af0d6e01d44a0891f01a202544c040f7805e0d7403340d1824617a43328651122e25dc0d481ab005e111c0ab8273024e067c4be805b089a04c42fd81e7042a0b0c0c681f1130e19ac1198259046902560178027035e06b4062805b12d6044c0c94075824617a4332802f035206ac03a8157012309cc4c68026811f00bc01f81af035202541bd81230bf2009a030c1ab02760184026804b0fd901d6223802700be00bc01f89df06f6048c2f8406d835e06ac65781691281017e02f806d080601d4510840b004d01d64ce802f004e006c17b81a905e20ba40d680bf0f7a289c1228257033101960918c5f00c901b62018c7a80cb0d344ab405f805e017c06281af004e06b403686b700ca01d4047811301a1023e091885d004d01d6128802680db017c01780c500e9017e02f802f024606bc0d481ab00da00fc26d85df0d2202541bd8ce3069a28ca03ac12319c62882036c05f00da03440178123004e119c00c827301e501b602f802f0246006c26e84d100da338c5108423134101b6013801b035e06b435b806d04a20242036c1ad035e1adc013806d120224a2036c1ad035e1adc02d802f01ee09cc00c807508ce023c03640f78246177c348802f035e06a407b80bf08ce05d4043834d0bf601f43a34175804e047c0ba40f78246009c2438cbf00ca044c076808719c628ca043c5df0d2205dc1a640758246009c0d681af0d6e121c2fe802f0032119c032811310ce093403a895b013e21cc00f40758246338a032c12319c624ca02fc12309a206bc0d584e100be019450e8a2b075a25e42ef869106960d8402d8a0100ea254c04382010365019617882e901ee01920d9c1230b8d05d601784dd09a206bc0d481ab09c206b40ba87870e421eb4024895682cb06bc0d581ad0f0a1c7c3d586270092250202fc05f015200ba02fc4d109b211ac02f413f8246338c4c040d18246338c4d3405f804e006c26e84d105ee06a417481ad083e1f1442f80e304ae2302017c4d105e21364174802f00be0342031c45319c5017e0d581af195e04fc09185e30c9a017c0318041005e134426c836d05ae23bc237405f80be00bc09f8a2b02ca0bc426c85bb09fe0db428d81eb02da280209fc0270246103c09f416580be273c0b28123027f154c1938140805f070c02f89cf004e06cc091802f13aa04fc17f832718e615dc45a41c38366070c02080270246072402f81b3038600bc02080271442102c510812319c6111c16b41c9881e1f842d641c3836606ac0d78caf00c6009c0e18123081e09442d841c3804e06cc26e801b09a2017c211812312f2103c24382ff0b5a312c639837b038626041ea83ef004e103c36141c38a0a0fb4231800306bd07061c28348836706cc00c82f105d20a1a09fc123004e1f44243406380be048c4e7813f00c625e20d9c4d109b20624236405f85e20ba402f80f7803631ec07b810083630e0c309419d8246) (ReplayFast.packedGroup 6 0xecc4c640cf86da33240a040af82da0a0406840ad888e282a00fc333003d01261c784ff02820db41938049112502a6001809080f72d4c11e8b7680df10ec07b4037806e010403d83930a71016613f8459069a1a34348863318c604d411980cf0bbd014e0088a68803f0c8c05483208027004c4558013132e007c00680af129d007e4cb83ef04a9004e009892680370aa40bf4013834a068c00983ef132e00240bb40138026283400d89b5017a007c4a78c7906160c34503832706c2046c6268974803f06940d38007003e0c9c471401f860a0d840d181a7000e014a00dc1a503420c2c193840f00b203b2009c1a5003626d400f81a1002627fc0768cbf0d32188c33e80d68037004c4ff801f00de02ec4358997139604cc503836f0036253a037c005003e01bc4e58133140e00f44a789970037004c4ff801f001a154c17f83270c32006a037c01f002627fc36382a312ea281c1c281a70342020464e831a803f004c20389fe80270ccc00989b50816007c185404b874a03d200fc3ef034a068434780ec80270174009401b8aee1c12009c997034a068c0d389270012004c2ff8619097e1c1411b823b07de27940e2830b061a071c097816b0095004e0098997001206940d38333003e07440ec8322802731ec02e80130202272a009c013020a03f44934013924e265c00484030026041c126801b11ce253c0a286c712e9006e0d081a503461dcc4cb89cb015a0364373829307de284c50b85470ea9004e00d8c7b01f6004c20c81a3034e068419a842b113a01bc2498373079205e43924101924e001408084030266281c50a8975028a00f44a74145924e068400386db02d104ce0d181a108aa200c3554101800a068c0d08101129e05444ba8a15140e115409986330289054600381a5034e06840b4848706f617f418f8327004104060d181a7034200e401e8975140e1154099862f0c0e02041bd832481fb06940d388e7039a253c0e8800702a1006e08080048027004c07e841304e20732009c10f0026006a080c17d0076040400982d3003709ac00d8331024904064cb894f001a043c20180d907de040206cc1a50346180406c417d81f631ea0bbc52301b105d620383d48097012c3864173880e19e418d85330aae275a0b7c27d11e900ce0ef803282470c9444d812282d3027c2398486819b0604201810e816b093442d4089834a033202eca11115610ac19c8439092612c408e806680b70fbc2ee40258462016c32f83ef0bfa0c2c193802480b708c424287ce8067072c1a188ab116e016c01983c9000a022402e80b481871f1c06141658aea1abc4c641598b0e31f42558371028204741868441199a019a0a4c2d1021d051e4d58c04828b001c17f413f8aea103c33e866d0a2104f624482a502dd02d611280b4827708ec11f8bbe8273145450f8518826310ec033401d854a0072096c3c700cd012e1e4804a8257151467541298a720b5c0348140824731e403f821a80530f14014411f8776263208bc59303d216f410082bc822b114c13e889107ae1a6c32686f10b9607a2086c27f04f62a7a084c27f0ee103de21e84f081eb0e5403340f386f20c32075c1ef001e2512072c23b16ed038e11d8b7281a3194431a8134819b10b433840c7864a28a425580668037042408784430035031632f8699104d02e6203865f0cca312c34f8146815b126c15a8cd6815708f411d8a72815312c418483c100dd02561268c6a8123152400cc3fb0031023e13e8be0803300641f44085861a0c2c1b08144803300643b6407f80321eea011c019004501f600c839680f700641ff40798032097203ac019100901be00c85d880db006414140698032138a033c0190521019600c828e80c30cbc1b5830880bf0db444c405b8ec20a9c07a826b12390136020818a809701a451740498c7219341c782071492079429f8656806f010410f4031870a1682017c1910be6009e084801b84d6049200cc1ab035e01bc0178019007e010c02d804d0246009c0d781ad006e0124504897d0036287435b892d023e027c389848703de17f44f5801f03a2031a00dc123005e006401f85df0d02010c26884e1061e0eb401b804900b6009c00d84dd035e06b4211840f015605941938031023d0126024802f003200fc4bb81230bbe1a44025800306c2006c26e84d106960d24223837b070a280419083250606056420f4049824600bc00c803f0bbe1a442f486510096010c02d804d06c206a40d5834b0692111c0ab827303ce07a40f881ef03da017c4b981c7018e08dc0e880490c82247a024c123090e17f417f8619009a009c089819d0092007a02fc49f004e06bc0d4819f035606b41bf8385040601fc03e81290e4a0454089811708fa19d448c86b7122500de025802f0032010c01f8361024606a40d58999134a25ac2ef85e90d2219441a58349088e0dec096815709f609cc0f484e7040200dc29e4019824617a4332809100be009c00c84090246052200cc04b00c2048c2ef869106c200bc0328273003202e42238467069628ca02fc02f035206ac02f844702ae09cc032c12301e6009a030c36d009501360178123035206ac4a8806112ae013402f8953088e01b40ab806704e610d42fd839b040e2582026c02f00c2255c013804d12b6048c00d84dd09a206a40d581ad061e102420e85e90cca)) (q (ReplayFast.packedGroup 6 0x2bca0f9c27b12f5078616b8539088e0dec64341658a0a05920ecc4e9184906960078011157505d60088a5482cb0db409cc5450272061209dc4e9154904c62828069925e0dbc638806905f903be01e892f18f231c408e80ee825f13a461b412b89d2311a08cc4e9186503de00881e081b71ef409780ca811f0fbc0ba407f880e1092022c7c7089500761c1853307de178200cc0190276011c00e83d10232011403f801f0842092401980db080e023c13e845311ad023e5c48b4b12022a1203fc3d1178209f43f186cb16f901165da8bcd16fe102c128886d0d42199c0ec8230803b007c09d8019003a0114019808f00fe13a45c3825102c9036e10c80db14f5023e5f08b8514fe094400585cc80ff15241fd88f3064e01fc13e83f309de07742b4407f97aa2e240f98b4a808b2f0413e8b7d006629dc0618b40803b00645da8bc716fe00745e184e9179623cc19381f3168500765da807f03f5006609d8019003a011401984e917ce2a0c03ac27d044d01165e0827d006608ac53b401d83f62ed200cc13b003e092402381a500320f4408c804511c200cc2a6807508a609f400e88a90376088a00ec24105560ab4157887f101623740f7801c80eb2f545428075080e002c19384870b5a1b641bd838302562f9203acbd5150a101c0058552808b0f4407b8bc3179a08a40e381cf179221b412686990db219bc2bd4019834a006409d801f008a00cc04788e10a9202f43de83fb11e61f7419d813100ea123c2b2856b09d60aac28e404597c22f5405e87bd11e62d2c2018327008900665e38549017a00620d2c01f0276011c5db8bb5178208b42298407034a071c6748afd086e2ef2116c0e117761434048422b844600245a0408f811e089c53f422997862f340d281c715fe08445e441a98d7a320a0b2cbd315062e1c4818b488277011c0b2801f10f606a401984e917a62a0c5a484070016109409d85ad160609341c1888717c506a65db887b177e2d0401981a914ed05960c48165177507ce11d81f28413082445f42278016088a112c27d044717344f185fa84431d841798818843716b4478863684332e0403c898c842f0dec193812a842b09442e642138bca0d320ffc0110bd107ee2748bca83f308ec11841f78bbe129a0f8c40719c5018e203806283db0d8445b41db880e07d20e3c3830da104ee09d885a82e3101c03e416590f604ce2748bde825f111c2018c50825b07ac0ce4107814e0b3c05b408d820e12cc08540478046011a037c27d0205012e204807c808f2ee40f6804b179e00cc53e8bb9001604b4203887b17ba01f4568806f17b21514099804703b60234032820f02e22e0c1bd816504fa2f12046c4fb0b72145428b836103d601545e28b01086e31b2023c08d008d01be096840700fa2b445dc806f049a073c10081f080fb0de4435406f825a101c0fb82310cbe21ec36c81fb17b9012e5dc8b4704be0ccc63d887b17ba08ec03e8bd909f61514278806f025e0dd4025407d968e097c1bd8c7b0962100c199812d00ba29f428f81f907de071c18283af06ea01f45e28b8304fa030a0fcc3d511d21a6412685410a5a073a0fbc23b168d07d645786d30aa504b60118bb903da04b400f8bcf17ae1ef44798b47017a0c9c11d8b8303e709443ec412d80462ee40f6801f179e04b42018bd70a92139c1fd8b4704761d54118865f1896142c4688318825b04b412689e6825b2ee40f6824d17ae2ee40e7812d04a22e0a096c201082a10440968ad103e303ac5e241ed89d22f6a095c4f1025615f4358413d87f623bc1858361064e123200ec13d077a00720f2c23b04fa1dc20f1c00f03c308ec3b84131895204c20efc545076105be0dc81bb02dd076611d8b4283af00dc09441938a060d5c1c8819282830f2c0a041d584fe08ca052c4ff03360b5c28c82b30149043e01e8128816702cc0a04027804e043a0e9c37915c90726126876082c30fdc0bc407980f2144c5e1407980f209f45ea40af82c202ba03cc27f04f6306201ac079006904b61fd88ef039204b418541c987f20dda0e3c32f061501fe19988f280c313fc02f836d00c201fc1ab831d028107161008818838715242a8407d84be0a7403e41b5801a003c0038a6682f311840bc403780820db406782d7061a333401b8400836719ec34d80d6835f101c2e741ad86f608042a141ab871e194c2e941a98012069e20383f1115d06961c286d08347111c62e409b807e026a0cec0b7033a067e1bd8ca4833b13ec2ed4143842a0a6c0da8c90824307ac09041238716081c646407980060dbc63c892f00f2050c21581f9065e0e741cc85ab00cd01e603c8353024506661c785a081df0a6422083a100cd031628886df0db2189406280ee83270e7c033418d84e2258a0c5c207074d060e5bb80bf169105fe1bd811a82fb177c17f885b0d42186429b417988ba019a0bbc003021505ae16682f8818f122c0fc80c682d3001c0b4402f817600ba0a8c0e10edd051627d84948027004c4ff413383ba1604279412f89ce156c28a40178d42005c2ef40b3879a02ca08dc0030422026a00bc699081232fc625831904a2005c07740d184f603440f4410584f617ea07dc23f01f504062748c1681fb13a461740fb8476303207bcbc3080e2f1a07ac0f5047608f45b640f58ac62d3a03dc23b00f503b62f487e681b3) (q (ReplayFast.packedGroup 6 0x2fdc01a8bb708ae09fc63c83ef02f61a92059c4ab08d50176100837b013100d601e803500ba02cc00f806080bb01745fe8bf717d2114c13e8123161200fc21986cb171902ce00f80b280bf09f402f40c785520652059c03d17d200f41128bfc80bf02cc0d684d6806b00f402f803517ea2d4402e8009151500d60198175006a01865a780091511017e0bc829d007a0664021806105ae031c02f419997fa2fa40c5c29b161105ee34d86f10c5105e601e8179003e2fd20bcc1d719bd056648386c71719053e01f82d6822709fc08940c584a2031209fc383027d051e1c185c88287115c13f8590823f12a423584d30835044e207811e81f316fc22c80f880af0a0402b8592812f09f41104095839209ec0e28702802b081c1c7829f04f6174c3258c4b0c0e0052024c27d023d00f601e804918022fbc04a8143017e00640ac80bd17262d5400180090226234c082848718c608042fe82d5181a0fec477830b06c20c9c25688510042025c5874143806601245478bef007a051c00c8c01029e050c56e414f84f6001c0cc41478092025401e8c0111ce2b746708b0f070a05ec5aa4095809200f46008c07028e05640a7809516a9053e5aa83bf0012053a050c40908a606a40504143989a2c3c1c2814316a9051e0198049180e2fbc01e8c01028e2ef413d817915ba062c5c984090e160e146268b0e8317115413d8c4d161e0e1435a86e5019a179a0bcc45518ba2d520a3c049180e00f46008147180e2e4c54781790bf200245aa4179870a337c587414780922a3c01e88e715ba001c2ef8681180206bc3638b0e828700240bc413d870605ea07cc28104250256004826c802b005418b4049807a02540248beb068622dc1b081f70a6a089a024c095007a012409e8b8b150e2fac1c180f9169904f605e8a8717d60e0c09e8ad511ce00645a688950012094c5f9413d817a2a1c1c1800701b62d345f8823f0b4216b442d8327080609344fe88ba812b012401e8095028e00cc00c827b07060a1c0bc86510cca06d420681e9040a04f40c58991132a2d5c11982390285062e00482d51521051e04a8049006602fc0a3417b801a05e20a3c8e702ea0972059c27d0b7e084a04ac049007a02545c780b300662a2c0bd8b0b03160064653829b028e16b20bdcce1008e2d4400488d30b42318c19382d511e6300a059c38f161602cc5c78ce1008e09ec0618b50812b02cc05e81a3012a2c2c002820701322b6401d804704f61c0c0d5817b019b09340664099800e026204ac0bd189a2b645a88007017a22142d686510cca100c04a87bd180a300c4d082d5008d068e05e838f1616313456c800719c2011c13d8199820a221410086650ece08d2024c04917da00f407d8bea809300cc01e8049151a2ffc1c182a502f3096c4284049809203ee203801c809300f4024840700fa2b6415b8b50816700cc54540498092301200ac0150105012613e8407043a047c0e381ab0fc62e3c3638b0a807b01245f784ff06da05e42ca81bf181e092413e80330b2a0af45478161008200f458780b315ba027c5aa824701f61d4a0bcc049058e301a0acc033151d01261b681590b2a01240b08041007a089c1848b07064e0662024c03309fe0db40df82bd02c201040248b1115fa2bdc16a803d052e23ea0b0c2bd06da0b5c052814102f2058419f830482b305641638bec82b305641b6822d06ba0b1c1618adb17760b5c13d81a316a50b1e1b683b6845b075c11682c3000908b60ac82c715be09f40248407045a2aba163c033058e2a4c13e8049080e297c116c22d0439025613e81e905fe08046318095039d0b1e00381da856b09fc15a41e180860782162c0bf08ca032a116c4470459075e00181d6858701046038bed00922c320cdc5bf0a52163c29f85a703350af61b688ee856f069c43d8c02834f00340d342b588ae3172159c45703e10ac623a88c516c9027604e8cd8855f0fbc058418583de23d202ac1ef01d601541008184832b00fc37d8194855b081c07541218a2e048428a42ab854a2a32154c46b0922054a153c7c30716081c3b585d2854b00245a942a38476011212bc5bf0db9065612b819502b9047e2df811e842b08545f542a18022042611d8108853f09ec2d4429d96162fac602829b84fa16a2114cb3f00222e520bac229036a002c0ba42998532297c0088a5c8533002c0048af6852f0a5c005800f14a50a5e52f8007155d0a4613f845908a106861bd8612814b0db405240b3821e02ca0c7c1a1031d0a3e1128b12822f0dec08b40d58a9e1aaa064c0d511d20f5406482b68517115413d88ff0d6a13b42284289837203b2143c67f18a609da06bc69f01ad0a0e1c180110be109de1c189db0d7a0c5a138c5e904df00440058a6c84db10240fa418586c20612135c4e914e509a60f7840c80e714d41bc807280a7002c0294073867601ca133c3270061099627e875d0eae0d8429f848084c714fc524425f89d22c7212ec38303ee096e35e85a084b3177c34886810d8909561c5834884a70e0c10d41b9837206ec3f4405b916e016c45542458bbe1a04121c38f066d090622a850e829f0eac1f7814f061908f62748b24846f13a4590422f84562eea116c04105ad08ae1b6835c81df14140774229836a29640048ab8844f2b540068b4c80d70db416b8539088e0dec035421989d2) (ReplayFast.packedGroup 6 0xb413e824d099e08d411286650012003435f8c53151a2b6c0f58c5b033e01c200bc01f01de011401b8005007e005c0178c1108a6010413f804b04762d6a020c6eb16b6241c02f402f802e00fc022802f006e1aa404d87e707de314c18683610b3a2d9c05781d2805f005c01f8037008a001400c80bb04fa00bc22986cb0081012e1198c750cca0fbc62980b0808309f43748659022a08ec1f78185061a0de4563402f84fa000c5b38ba3002208ec0c2823315ca19941bc861b061a0fbc3e780df1542057c2aa4017807e011401b804b002e022c0204017809600fc01b8005003202ec03b802f08121b34436801700662a6a03bc5a3081202ca025c045051200fc0228037009609f4050840900ee06cc435864d06f2183455f4077847608cc32f86651896035a025c037000a012c05d8018809709f4025845300ee03dc59e811507de03ca03bc077047611dc59e860d07060a3203bc18504662b2c0b18664809709f459d823b030a08cc564866506f21a7c047830c807f00dc0228005000601dc01f8c39183228b4618804b0d5209ec3f3828b0c6a314c34f8137026a1a4c1ec83d7094a0afc241837d01d2109c0c7404b8e622dbc0198907154d00fe01b8045000a012c04a803f00222d9204ac01916ca02ec008826d1741012e01b8045000a0a2400c80bb012a012c00c80bb0ea22ecc114825c812b02e41368751159a2ecc09e8b3e808b00dc0028027110e0934078804517d22fd42298094808b001401b8027110e093407880c5110e093400c80bb01922fac5c58453008a06040bf863e819331ac332869f01920de418683ef19ba22d428440c998d6199407c84090bd223340648b5081f3006405d8ac50786003411240f1800630145f98bfd05162d642cf8409019209b2063c00f00222b0205cc00f00222b0a04dc5d70fcd013612880b9046100b61088887009a0e8c281802d02961c1c0b5409384fa183202fc033152901066088143183900fe6108147185500e601e8bf6805300e40c880288073073c14282cd005300fc04d80930052072a013c03d0069001600f8004803708ec13e8663098d0016002801b16d22fdc61a8c13047609f447a81ef189a2b9a00dc0050036306450a8c1108a62d6c5f48cdf003201e406986650c6a31dc6268ae08037001450a80270032006c443824d018e01e40208b6705161afc01c81ef157901060028027142a006407c80c6804f006c27280268037285400280c7003601045b5899f13362d9c08a85bf04fa114c06c82130bee164c2748b39070e0df420286f500be1aec31a8019090604d2020ca15000a031c02080f90031010650a8005018e006c11d827d0466198432688fd0081006e0028b6f142a031c11d8c4d00662bac55381ef120e1fa45d5801b17a9031e5fe803517ea114c443824d012b09f463586650cc2314c32686f1022e0d32002ccdf142a025400c80051836309c06380ef1845031e1c18894800b285466f80950032001406380ef01e104165bc80f9802203b2078c0f108b203e45ba80af189a2bc207cc38301f103c65bc80110bd21944626826915e9031e61f8b71002217a43288c4d02da07bc5764005942a337c5dd87e318160a045a980050072317456d40958066285466f80950032031c07880ef01171154203862b0706022c5b040f19842011c13782b2812b285466f80c701e2025400c840703da1bf204ac095008d03c600c8c4d02ea03b2063ccdf142a00f43f18211103231340ba81f0818b101c14940b3983a30840628b5c805f2e645d081c71739009e10888e5110e00fc50a801b050a031c02b401b83222854013802f189a006a020c209039e239440c804100ae09841b380b30329010601f8191004e00bc02040c784c20ea416680c681df08440838886815f07bc05740d38476075201ac03517f102761fe830480af20a404d4045881203c2020c15d06020552017c11f08d6132c017401b832200fc37d801b02a9009e26484d30836009a01ac041031200d2020c033003e00d4020803d15122c240308045176e0a7c5f4404597d2177c2f484870d221944303889703d62fa4103822b17ea0e2c12a809901060d8404e8ad68083011401e8be9176e2fdc01a804101de2fd427e8379061a0fbc15d8cd101e901065f48ad704f62d3c0208bf508aa015a020cad704f62d3c02082d7088e015e63b86310cc20b5443d8bfa808b00f45fb8a8902b22d3a01ac03d003e2ff401a8bb7008a2fa413f8220806b00f401a80bf00ae007c5848bfd17d209f42e9864f18c608cc04880f480af338401a4045807a00d400f8bfd169e01845f4818b008a2edc0688bf508b2016402b8527020903460208160808b007c5f48a89169e2ff40688bf5008a111c13e805f01862e32022c01f17d202fc5fe827d169e032c07a804481a311940a7405b84fe115c2ef85e905fe1a84332863300b61a9201ac01f0069016e0698134806b00d401e8b4f17fa2fdc5db817900b62c245f4845705d6081c328864f01a21a7c63183d701a7034c0ea405b976e2fdc01b805b17e905e601e8061006a2edc5f48179053e2c220bcc03d169e2ff45fb8035176e2fa40bc8bf5022a0fbc0bd80f315ad05ee01e8bfd056a2fda0bcc03d169e2ff45fb8035176e115c13f804102f22b5c63b85390c5e18d41bd85410dea066a0bcc03d17fa)))) (q (q (ReplayFast.packedGroup 6 0x2b5c00385e905fe199430c8c7317f62d3c07a83f102fa22f41dc855f171a100c088824d021500d65fa8b0904f611540918bf90a021b2c5c6820f0a8a238410580650b6e0482015c87b003e08dc43d803300560074014801f006a00ec00c8189006d00ee13d822104f606246198103154500d643d8034807300440058a6a806b00cc015803507a200de01d853506f201cc19f87f3061900d6014801f003a03f4015801904f611541bc830d07de0aec65d81bb010d00ae43d801f005213a45748033154a0ab402a8c36803b007c015801d161100b62b88034805700a400f802b026200cc544802d04562eda016cad7000e0a7c0b28bf880571da4014801f005614140348164805700cc2828069027600ac09782ad04562b3a015c00b053e0a5461b40298052007c5f44029803e012a012c58509fa013200ec769046d006e5ac82251699000e0018189007200ac1a28003003602fc00c80bd003e007460c8b5b00f22e5c22c805904a2114406c837b030216fc08d8c14803b00e401583450006006c05f8019017a00741e880ef005200b43328024805b314c0d881ff16c100a66158b6505062e8200dc0ef003a000c01b801b003e13a40488c16803700ac01b801d068a000c274801b0032007c6268091186e30ec0168ae8803713a400f8c4d006602440148c3b16da080400d4037807200ac00e8345000613a401f8383006e00640488895185900fe0488c28807300ac00e834500be00de6708002803b03bc00e402d84fa095c22c86f50dee18d462985ef026a1674027840c8057000c0c4802d000600dc05f8019005603bc05e801f007230446108c1d02262e6201cc27b0fce0884138402b805a007c077802a806f03bc00f802d005613a4001802d003e00ac0488c4d188231145778c2f0072003c01b8bac8073103c0248c1e806f313400f802b15de307c0f784310d8e011a016c00303120344001402b807a2fd2013c57100790096069827f131a141a00ec01f004d000e00f8002802f0394119400d801e002c52d40058022002c53740038006001400e88c5001a04645fb400d802e001400e88c5000600940ec8017000600740128005118a221c126802d0422003413d82350cca314c27486bf025a30f2006c00d0009009600288c5110e0934016821117da2ffc60480771776143405d84b900ae103c2af837b0c21007600180170072007400284e910f630ca00ec041006e0074144802509d2060a012c12b002213a412e8c3c803b00dc036400d805a084401580188007005c002801d118a0034001810117d1000e443824d118a00b40018025007e006414580fc804b000c5fa8bfb05161bfc5a781510dcd003600288c5110e09340168211001a011401f801909d2009460f404597e2101c3738b4c801b0014016800d00be00fe108802b81760a142a28948801b00b4006401d802e001400e803f008a012c00284fd0b0a13a4015808b009b16d4273402b89d20064015840900fa06940fa402b817600ac5cf403f807a2fa200ec017000a009c022801d09d200fc3f38c530d3e1bcc43d8c2e807f13a400c803f00562db40198907154900fe015875a803b011400b8027000a13a4144803f081201f4026801d018e09b2026c87b01c6013201fc019017601ec015803e80f702ec0158bac808b075c00bc045002e01ec5f68005118a076203dc07b008a005c50a8887049a001462688c519be006413d86bf03de086203dc045002e28545ff8887049a084466f801900ef09ec35f823503d61994629819c808b005c0228039008301040ec4071926224d42f6406d800a00ac02fc2890031011650a8017007231340208cdf003209ec2748af300f60612020c87b0009005e50a8005002e337c00c80410422221c126804510f601b40808887049a084402f406d97d2017e3af86b4808b00145fa88c501f901060028a1519be00640208017006a0114025c87b0201011622a87e718a61a7c37682b88083285466f8019002e2fd4608827b189a2b940f18b66805f08ec0de81f8802f285400b802f19be00640208211110e0934012c0a70b7a0092020c00500320a2427e858509ce13a407d85c4807f03ec5d8402b8b66151c27e82090056073c0e6820d03ba01b416d8a18805716cc2a387b700da00aa017c017142a00bc00284fd0b0a139c27485b4805f285400b8cdf00321f9c44684e9000a13f40198cd11551009620380d50af5005e50a800d807a221c126821111ca00142808209014e02dc2a288190b860dec03285b70a2e07f4014887b0032003435a817317e100360b98c02801313a41638bd2800b007c0028017001200dc00c8025007e221c126802f184e306c13f800d046900be0028017001200dc00c8025007e01043f38c53110e030407f811b06f6184c0174041801200dc00b8019020a009201fc28916be309c6098c231836034c35981b0805f07fc5b84025802e0014605803917da2ffc443824d18d6003614886650302314c0d0811a801300fc37781d1110e093400280170176002401b800d005e2d7c5cd823b004a00cc54c403f800a005c0048037001a02ec01f8c13174a2da413e80c300662a8a01fc0bb005e308c60d813f173500be13e816f0445003661a8b79187e004411d85e3090e1a2c6258277189202d44434009800a049c00b8b53181600e45f68211110e) (ReplayFast.packedGroup 6 0x44048826a800b000400580110012001c009808507de05d46778535064e00142508a6280270004004802104dd003e0a2830c8003004c000800f0012001c00f80bf07f628940e180db1662089458d401f80260004003801f005200940158407090e16b42a986d9042d0096012802b805a2cb2012c0fb004900a658c8063163d009659480631661007e43d800e802700040078009002602fc2a482c510f60fec0658b27088e2c5c13e8588802700040078009000e004c00f887b005a2c9a00fc76903c22cb413e810f029a2ac2009c0010012001c58c81e1162d00060078001001202fc04840018012001c00f801300fe0e14093800110a218dc0158031084a180c223847904e609f421483b5093a116c35686730d2a01c41b481ef013e05a402881810069004e003801f001e0024009802b04fa21ec0108c3e8027177c37086a10d020914015827d10f6004c621804300d5007e00382590012007c0108c1a803f001c0078009004a00a454b801f15c6221424386df1896004a014c0430a720db416b821f0722117c033833f0139009600382c7048a307200fc1711835004e2038337042e243a007c00f002613a40c48b33005a2c72009c009001e02fc093800700260e1400f821b004a13a42f4802f04fa2dea012c4e9070a0f4411d85e900620bfc243802f0c6e2144212885b08520ed430c860704fa09e413a849d08f2094412784bf002e2aac52780a30ce9007e2748b63070a02fc11d85e905fe18dc212885b0cca18642238403049a08cc1f3827307de037c06e815f0222039c0ad8177173d004e007801309d20624622802d183d003e0098009000e003c11e84e9165600dc559848718962c740758201080e03ec18d875f165d005e04180810406092a007c4e9002e001c0098009006e09642f48651187a2aa457782450126065c6208c4506c2003a00bc4e9000e004c612807f183d004e003800900860c3c1158028801f13f409c400980260024005800f0032043c52b4013801206e402940098012004c00c8aff09d22c0c3b48b0504fa05340878aac80270024003801301da2c5c17f8c6309d22c7400b8af901a62c7a00bc8c504ba2c6a009c013057a002400380ed058e2c62009c00901da097a004c00700120064009801701da21ec012826711e5005e00380090032004c07680190bbe1a4400b8025003e09046134025984204245ae401784b215340124013800e002400c80130bd21f9c2ef869109d2307c00f8c2d0a96326412e8c288027001c004801901da13a460f82411849002600482bd002e004c00480390ae213a42f1864d17ce024c0878ad2807313a45f1829b0b2a2f9a00bc009057a07ec009c0ed00120af42748b630b2a04246164009800e00e40098009002a2f1c03a876917c100561638006801300e400981330072004c18780088027005c00a85e900261f9c01f40138bd21f9c2ef86a1002608ec5b0856f0561004e18780130a9a17a4332885b03aa177c3708681066e101c0f8890f049e0e341c084490652174416040178bd2199416381d9052a09ec00b4015802a00ec122803f96be04243b48c26807700542ef86810486076201cc039007629e45328a8104760bfc63184e904662a0c13e88c5150900ee2ef85e90d42199401f803b118a0434119823b14de0acc53a403f94e207cc54d403b815608cc13d8a9914d2294454e4039871e00e453c82070b4203ac193892f14ad00e61c7829f0b5a101c54c401f870a184a006c1cf011a063409284cb087e0522003c00d000e007c01c8bfd012e2fa201cc00d003e001c5fe8be900c2089201ac15f02ad00860218128803b140c034400d803e001c0068b23162a09f400e822114c1007600f8007001a2c8c58a827d05462bea006c033003a003400f8007004100be3288665007d008601c803509d2008401d80bf0bd21944332802f04fa00fe11981b703cd00be5ad8c170386032c056802e804300d460c8c3b0bd2070c05485df090e19443328c390d22181c01080bf054d008660c8079004100ee01a8079003211641508b5b14d601bc0918b6d03862daa010c5a918ca30e40e18c3a803b00cc00f800d000e007401a803b16d213a4535800b08a617a42ef84870c6e338c32886a10d2217f41bf838919ba0d2c213847f07ea1a9c35186830d2a0cac1b4809f0126008450180888077001c00f800d003a2dba01acc31154201d4608402d84fa00ae2f485eb0cca1f9200ec011003a00ac01684530bbe1a8434882af19b900be00881e5182900b600881e5182500ae11d8011186a306455385e90c861994119827b00f2241c398802f11ce07bc575401d802230c40f28c10801b043c019801d003e003413e814d00ea296a006c01f15c20d1400f800d09d21b8c6098655182d003600f800d003a2a54446866516b6016c0fc8bc3049a010c0e7805d0a7100a6052821f0a7205040ef401d8066007c0038aeb001e2a9c04f888d000219443018c1903de225c0288c3902be140c274860d01d630ec13980790402010c05381670caa075c0a940078052007c00e802b000e23145fa8b0917f213f41c5820704ca07ac44b81870c960d842a082630d2d001e015801d003e00a45fd8007005a2fdc01a86ff169e0fc411f865c800f007c015800703122fda003c01f005600a400e8035176e0f440198a89006e)) (q (ReplayFast.packedGroup 3 0x17a433286b90019007600a8013000e00040ba8259180a08545c74015800a001c000803d06da1544067830d07f20f840c94013800a002e0038001004d001600580010556001c0b88004801700140048013000e00040054013800e000400e803c801709645ff400582ea00040028013151a2b6c0038385068a000401e830f0132080405b80a7096a002a009c07f000d002e08e83ac800b00140054011980a08945f5400b80020024605822517d900260ed8006800b001c000803d118a00145ff8ad916a2069c60140058002001c01e88c50bd2199400a8bed18122d4c16a822e800300cc00082990012001405f80010016) (q (ReplayFast.packedGroup 2 0xa3a002c033000e000401e8005002600341bc81c3001d003600a8013000a001c000801d001a05d4093803d038602f407083d100220e142f48637090e178c3328c4b0c0e1a2c0e08479003600641128adf1526027c00b4019950e2b545f88169063603342af400d8002004c00a801d000a02f400c81750b32) (ReplayFast.packedGroup 0 0x46000c0198001000a0a62000c001000a00245868b070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20602 : (runProg 6 (evenMask 217) (s20602,get4 s20602 0) p20602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h59 h66 h67 h74 h83 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u116 (R u113 (R u83 Z2605 83) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20602 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5120,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1148,(R Z6458 u85 85),Z1148,Z1148⟩,⟨(R Z2185 u74 74),Z7542,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3359⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5463,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1486,Z6789,Z1486,Z1486⟩,(R u48 Z2360 48),Z3651⟩,⟨⟨Z551,Z5852,Z551,Z551⟩,⟨(R u96 Z1658 96),Z7074,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2718 113),Z3877⟩,⟨⟨Z724,Z6142,Z724,Z724⟩,⟨Z1984,Z7298,Z1984,Z1984⟩,(R u116 Z3093 116),Z4912⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5183,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1229 96),Z6574,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2239 u123 123),(R Z7666 u85 85),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3424⟩,⟨⟨Z356,Z5591,Z356,Z356⟩,⟨(R u32 Z1533 32),Z6848,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2404 48),Z3706⟩,⟨⟨(R Z614 u74 74),(R Z5962 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7142,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2795,Z4746⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6200 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2018,(R Z7342 u85 85),Z2018,Z2018⟩,Z3155,Z4933⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5241,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6641,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2279 112),Z7812,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3467⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5693,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1579 32),(R Z6913 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2464 48),Z3820⟩,⟨⟨Z650,Z6030,Z650,Z650⟩,⟨(R u98 Z1859 98),(R Z7188 u74 74),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2865 u52 52),Z4776⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6278,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u112 Z2058 112),Z7410,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3235,Z5029⟩⟩,⟨⟨⟨Z282,Z5303,Z282,Z282⟩,⟨(R u32 Z1430 32),Z6739,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2332,Z3557⟩,⟨⟨Z512,Z5749,Z512,Z512⟩,⟨(R u32 Z1637 32),(R Z6973 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u112 Z2485 112),Z3857⟩,⟨⟨Z676,Z6086,Z676,Z676⟩,⟨Z1924,(R (R Z7234 u74 74) u85 85),Z1924,Z1924⟩,Z2988,Z4863⟩,⟨⟨Z1029,Z6346,Z1029,Z1029⟩,⟨Z2115,Z7473,Z2115,Z2115⟩,Z3320,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5141,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1180 83),(R Z6462 u85 85),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2204,Z7549,Z2204,Z2204⟩,Z3385⟩,⟨⟨Z329,Z5505,Z329,Z329⟩,⟨(R (R Z1514 u85 85) u89 89),Z6797,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2364 48),Z3663⟩,⟨⟨(R Z560 u67 67),Z5867,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7086,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u118 Z2764 118),Z3883⟩,⟨⟨Z740,Z6168,Z740,Z740⟩,⟨Z1992,Z7306,Z1992,Z1992⟩,Z3109,Z4917⟩⟩,⟨⟨⟨Z185,Z5189,Z185,Z185⟩,⟨(R u96 Z1238 96),Z6592,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2247 48),(R Z7682 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3433⟩,⟨⟨Z378,Z5603,Z378,Z378⟩,⟨(R u96 Z1548 96),Z6860,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2428 112),Z3715⟩,⟨⟨Z621,(R Z5982 u85 85),Z621,Z621⟩,⟨Z1827,Z7154,Z1827,Z1827⟩,(R (R Z2808 u51 51) u53 53),Z4755⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6218 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2023,Z7367,Z2023,Z2023⟩,(R Z3179 u54 54),Z4957⟩⟩,⟨⟨⟨Z261,Z5263,Z261,Z261⟩,⟨(R (R Z1358 u74 74) u89 89),Z6692,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2302,Z7829,Z2302,Z2302⟩,Z3514⟩,⟨⟨Z473,Z5712,Z473,Z473⟩,⟨(R u96 Z1601 96),Z6924,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2472 112),Z3825⟩,⟨⟨Z656,Z6040,Z656,Z656⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7199 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2927 113),Z4782⟩,⟨⟨(R u83 Z967 83),Z6294,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u112 Z2071 112),(R Z7430 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3262 u123 123),Z5056⟩⟩,⟨⟨⟨Z289,Z5309,Z289,Z289⟩,⟨(R u96 Z1444 96),(R (R Z6752 u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2341,Z3613⟩,⟨⟨Z531,Z5810,Z531,Z531⟩,⟨(R u96 Z1646 96),Z7006,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u50 (R u49 Z2531 49) 50),Z3862⟩,⟨⟨Z680,Z6098,Z680,Z680⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7258 u74 74),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R Z2996 u114 114),Z4884⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6369,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2133 u97 97),(R Z7503 u85 85),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3325,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5146,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z1193 83),(R Z6480 u85 85),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2219,(R Z7652 u85 85),Z2219,Z2219⟩,Z3397⟩,⟨⟨Z342,Z5540,Z342,Z342⟩,⟨(R (R Z1518 u85 85) u89 89),Z6803,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2378 112),Z3670⟩,⟨⟨Z565,Z5872,Z565,Z565⟩,⟨Z1770,Z7092,Z1770,Z1770⟩,(R u118 Z2776 118),Z4735⟩,⟨⟨Z761,(R Z6177 u74 74),Z761,Z761⟩,⟨Z2006,Z7313,Z2006,Z2006⟩,(R (R Z3130 u53 53) u57 57),Z4923⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5213,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z6601,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2255 48),Z7775,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3445⟩,⟨⟨Z391,Z5652,Z391,Z391⟩,⟨(R u96 Z1559 96),Z6894,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2432 112),Z3756⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6001,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u98 Z1846 98),Z7169,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2823,Z4763⟩,⟨⟨Z883,Z6234,Z883,Z883⟩,⟨Z2028,Z7392,Z2028,Z2028⟩,(R Z3184 u54 54),Z4980⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5267,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u59 (R u25 Z1376 25) 59),Z6708,(R u59 (R u25 Z1376 25) 59),(R u59 (R u25 Z1376 25) 59)⟩,Z2311,Z3524⟩,⟨⟨Z477,Z5730,Z477,Z477⟩,⟨(R u96 Z1606 96),Z6938,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2476 112),Z3829⟩,⟨⟨Z664,(R Z6054 u85 85),Z664,Z664⟩,⟨Z1901,(R Z7207 u74 74),Z1901,Z1901⟩,Z2958,Z4817⟩,⟨⟨Z989,Z6317,Z989,Z989⟩,⟨Z2083,Z7457,Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48),Z5062⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5414,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1456 96),(R Z6760 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2345,Z3617⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5825,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1650 96),Z7018,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3869⟩,⟨⟨Z697,Z6110,Z697,Z697⟩,⟨(R u118 Z1960 118),(R Z7265 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u59 Z3006 59),Z4903⟩,⟨⟨Z1103,Z6385,Z1103,Z1103⟩,⟨Z2146,(R Z7509 u85 85),Z2146,Z2146⟩,Z3331,Z5097⟩⟩⟩,⟨⟨⟨⟨Z158,Z5164,Z158,Z158⟩,⟨(R u32 Z1216 32),(R Z6492 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2233,(R Z7659 u85 85),Z2233,Z2233⟩,Z3417⟩,⟨⟨(R Z351 u67 67),Z5564,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1523 32),(R Z6822 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2389 112),Z3699⟩,⟨⟨Z588,Z5919,Z588,Z588⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7111 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u118 (R Z2783 u114 114) 118),Z4740⟩,⟨⟨Z773,(R (R Z6186 u74 74) u85 85),Z773,Z773⟩,⟨Z2014,(R Z7335 u85 85),Z2014,Z2014⟩,Z3144,Z4929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u25 Z1311 25),Z6617,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R u112 Z2269 112),Z7793,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3452⟩,⟨⟨Z405,Z5679,Z405,Z405⟩,⟨(R u32 Z1575 32),(R Z6903 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2437 112),Z3761⟩,⟨⟨Z645,Z6014,Z645,Z645⟩,⟨(R u116 Z1854 116),(R Z7179 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2836 u115 115),Z4771⟩,⟨⟨(R u50 Z902 50),Z6258,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u48 Z2045 48),Z7403,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u118 Z3202 118),Z4986⟩⟩,⟨⟨⟨Z275,Z5286,Z275,Z275⟩,⟨(R u32 Z1414 32),Z6717,(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2315,Z3533⟩,⟨⟨(R Z481 u9 9),Z5743,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1630 32),Z6951,(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2480 112),Z3852⟩,⟨⟨Z668,Z6072,Z668,Z668⟩,⟨(R Z1919 u97 97),(R Z7214 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2965,Z4852⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z6334,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7464,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z5066⟩⟩,⟨⟨⟨Z308,Z5427,Z308,Z308⟩,⟨(R u25 Z1477 25),(R Z6781 u85 85),(R u25 Z1477 25),(R u25 Z1477 25)⟩,(R u48 Z2350 48),Z3644⟩,⟨⟨Z544,Z5834,Z544,Z544⟩,⟨(R u96 Z1654 96),(R (R Z7041 u74 74) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u116 (R Z2680 u114 114) 116),Z3873⟩,⟨⟨(R Z719 u74 74),Z6134,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z7277 u74 74),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u59 (R (R Z3023 u51 51) u57 57) 59),Z4907⟩,⟨⟨Z1138,Z6392,Z1138,Z1138⟩,⟨(R u98 Z2167 98),Z7535,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3339,Z5115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1162,(R Z6459 u85 85),Z1162,Z1162⟩,⟨Z2189,Z7543,Z2189,Z2189⟩,Z3372⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5473,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1502,Z6790,Z1502,Z1502⟩,(R u48 Z2361 48),Z3656⟩,⟨⟨Z554,Z5859,Z554,Z554⟩,⟨(R u98 Z1749 98),Z7079,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2719 113),Z3878⟩,⟨⟨Z735,Z6156,Z735,Z735⟩,⟨Z1989,Z7299,Z1989,Z1989⟩,(R Z3101 u123 123),Z4913⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5184,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1232 96),Z6586,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2240 u123 123),(R Z7669 u85 85),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3427⟩,⟨⟨Z359,Z5592,Z359,Z359⟩,⟨(R u32 Z1534 32),Z6849,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2405 48),Z3708⟩,⟨⟨Z616,(R Z5964 u74 74),Z616,Z616⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7144,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2796,Z4749⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6201 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2019,Z7362,Z2019,Z2019⟩,Z3156,Z4934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5242,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1355 u89 89),Z6642,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2281 112),Z7814,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3495⟩,⟨⟨Z470,Z5704,Z470,Z470⟩,⟨(R u32 Z1580 32),(R Z6916 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2467 48),Z3821⟩,⟨⟨Z651,(R Z6034 u74 74),Z651,Z651⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z7190 u74 74) u85 85),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R (R Z2866 u52 52) u54 54),Z4777⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6282,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2061 112),(R Z7425 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3252,Z5030⟩⟩,⟨⟨⟨Z283,Z5304,Z283,Z283⟩,⟨(R u32 Z1431 32),(R Z6748 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2338,Z3559⟩,⟨⟨Z518,Z5785,Z518,Z518⟩,⟨(R u32 Z1639 32),(R Z6974 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2487 112),Z3859⟩,⟨⟨Z677,Z6088,Z677,Z677⟩,⟨(R (R Z1945 u34 34) u54 54),(R (R Z7235 u74 74) u85 85),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z2991,Z4868⟩,⟨⟨Z1044,Z6348,Z1044,Z1044⟩,⟨Z2121,Z7483,Z2121,Z2121⟩,Z3321,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5143,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1181 83),(R Z6464 u85 85),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u59 Z2205 59),Z7551,(R u59 Z2205 59),(R u59 Z2205 59)⟩,Z3388⟩,⟨⟨Z334,Z5508,Z334,Z334⟩,⟨(R Z1515 u89 89),Z6798,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2375 112),Z3665⟩,⟨⟨(R Z562 u67 67),Z5868,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7087,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u118 Z2768 118),Z3885⟩,⟨⟨Z747,(R Z6170 u74 74),Z747,Z747⟩,⟨Z1993,(R Z7308 u85 85),Z1993,Z1993⟩,Z3115,Z4920⟩⟩,⟨⟨⟨Z186,Z5192,Z186,Z186⟩,⟨(R u96 Z1241 96),Z6598,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z7684 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3437⟩,⟨⟨Z379,Z5624,Z379,Z379⟩,⟨(R u96 Z1556 96),Z6882,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2429 112),Z3733⟩,⟨⟨Z622,Z5994,Z622,Z622⟩,⟨(R (R Z1839 u34 34) u52 52),Z7155,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R (R Z2810 u51 51) u53 53),Z4757⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6220 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2024,Z7369,Z2024,Z2024⟩,(R Z3180 u54 54),Z4960⟩⟩,⟨⟨⟨Z262,Z5264,Z262,Z262⟩,⟨(R Z1359 u74 74),Z6700,(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2305,Z3519⟩,⟨⟨Z474,Z5720,Z474,Z474⟩,⟨(R u96 Z1603 96),Z6928,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2473 112),Z3826⟩,⟨⟨Z657,Z6042,Z657,Z657⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7201 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2936 113),Z4799⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z6301 u85 85),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2073 112),(R Z7431 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3264,Z5057⟩⟩,⟨⟨⟨Z293,Z5312,Z293,Z293⟩,⟨(R u96 Z1445 96),(R Z6755 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2342,Z3614⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5813,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1647 96),Z7008,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 Z2671 116),Z3863⟩,⟨⟨Z681,(R Z6102 u74 74),Z681,Z681⟩,⟨(R u98 Z1951 98),(R Z7261 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z2997 u114 114),Z4896⟩,⟨⟨Z1095,Z6370,Z1095,Z1095⟩,⟨(R Z2134 u97 97),(R Z7504 u85 85),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3326,Z5091⟩⟩⟩,⟨⟨⟨⟨Z141,Z5147,Z141,Z141⟩,⟨(R Z1198 u85 85),(R Z6481 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2224,(R Z7653 u85 85),Z2224,Z2224⟩,Z3399⟩,⟨⟨(R Z347 u67 67),Z5541,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1520 32),Z6805,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2385 112),Z3672⟩,⟨⟨Z567,Z5875,Z567,Z567⟩,⟨(R (R Z1786 u33 33) u51 51),Z7094,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u118 Z2780 118),Z4736⟩,⟨⟨Z763,(R Z6178 u74 74),Z763,Z763⟩,⟨Z2007,Z7316,Z2007,Z2007⟩,(R (R Z3131 u53 53) u57 57),Z4924⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5214,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z6602,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2259 48),Z7779,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3446⟩,⟨⟨Z401,Z5658,Z401,Z401⟩,⟨(R u96 Z1560 96),Z6898,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2434 112),Z3758⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6002,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z7171,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z2829,Z4768⟩,⟨⟨Z894,Z6238,Z894,Z894⟩,⟨(R u48 Z2039 48),Z7394,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u118 Z3189 118),Z4983⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5277,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u83 Z1394 83),Z6713,(R u83 Z1394 83),(R u83 Z1394 83)⟩,Z2312,Z3525⟩,⟨⟨Z478,Z5731,Z478,Z478⟩,⟨(R u96 Z1607 96),Z6943,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2477 112),Z3830⟩,⟨⟨Z665,Z6066,Z665,Z665⟩,⟨Z1911,(R Z7208 u74 74),Z1911,Z1911⟩,Z2959,Z4827⟩,⟨⟨(R Z1010 u19 19),Z6318,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z2084,Z7458,Z2084,Z2084⟩,(R u48 (R u32 Z3284 32) 48),Z5063⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5417,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1466,(R Z6761 u74 74),Z1466,Z1466⟩,Z2346,Z3618⟩,⟨⟨Z539,Z5827,Z539,Z539⟩,⟨(R u96 Z1651 96),Z7019,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3870⟩,⟨⟨Z705,Z6114,Z705,Z705⟩,⟨(R u98 Z1963 98),(R Z7269 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u59 Z3009 59),Z4904⟩,⟨⟨(R Z1119 u54 54),Z6388,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2159,(R Z7511 u85 85),Z2159,Z2159⟩,Z3333,Z5100⟩⟩⟩,⟨⟨⟨⟨Z159,Z5165,Z159,Z159⟩,⟨(R u32 Z1218 32),Z6569,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2236 u123 123),(R Z7660 u85 85),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3418⟩,⟨⟨(R Z352 u67 67),Z5565,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1530 32),(R Z6825 u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2390 112),Z3701⟩,⟨⟨Z590,Z5954,Z590,Z590⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7114 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u118 (R Z2785 u114 114) 118),Z4742⟩,⟨⟨Z774,(R Z6197 u74 74),Z774,Z774⟩,⟨Z2015,(R Z7336 u85 85),Z2015,Z2015⟩,Z3150,Z4930⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5235,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u25 Z1315 25),Z6618,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u112 Z2273 112),Z7795,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3456⟩,⟨⟨(R u65 Z443 65),Z5681,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1576 32),(R (R Z6905 u74 74) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2457 48),Z3762⟩,⟨⟨Z646,Z6018,Z646,Z646⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z7180 u74 74),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R Z2838 u115 115),Z4773⟩,⟨⟨(R u50 Z903 50),Z6261,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u48 Z2047 48),Z7404,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3207,Z5001⟩⟩,⟨⟨⟨Z276,Z5288,Z276,Z276⟩,⟨(R u32 Z1420 32),Z6722,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2318,Z3534⟩,⟨⟨(R Z482 u9 9),Z5744,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1633 32),Z6952,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2482 112),Z3854⟩,⟨⟨Z669,Z6074,Z669,Z669⟩,⟨(R Z1920 u97 97),(R (R Z7229 u74 74) u85 85),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2973,Z4854⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z6336,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z2110,Z7465,Z2110,Z2110⟩,(R u112 (R u96 Z3310 96) 112),Z5067⟩⟩,⟨⟨⟨Z309,Z5430,Z309,Z309⟩,⟨(R u25 Z1483 25),Z6784,(R u25 Z1483 25),(R u25 Z1483 25)⟩,(R u48 Z2351 48),Z3645⟩,⟨⟨Z545,Z5836,Z545,Z545⟩,⟨(R u96 Z1655 96),(R Z7044 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 (R u113 Z2708 113) 118),Z3874⟩,⟨⟨(R Z720 u74 74),Z6136,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1977,(R Z7291 u74 74),Z1977,Z1977⟩,(R u59 (R (R Z3025 u51 51) u57 57) 59),Z4908⟩,⟨⟨(R u118 Z1140 118),Z6397,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u98 Z2170 98),Z7536,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3341,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5137,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1163,(R Z6460 u85 85),Z1163,Z1163⟩,⟨(R u59 Z2192 59),Z7545,(R u59 Z2192 59),(R u59 Z2192 59)⟩,Z3375⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5484,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1508,Z6792,Z1508,Z1508⟩,(R u48 Z2362 48),Z3658⟩,⟨⟨Z557,Z5862,Z557,Z557⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7081,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u113 Z2724 113),Z3880⟩,⟨⟨Z737,Z6158,Z737,Z737⟩,⟨Z1990,Z7300,Z1990,Z1990⟩,Z3105,Z4915⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5185,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1235 96),Z6588,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2241 u123 123),(R Z7670 u85 85),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3428⟩,⟨⟨Z366,Z5597,Z366,Z366⟩,⟨(R u32 Z1535 32),Z6853,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2408 48),Z3710⟩,⟨⟨(R Z617 u74 74),Z5966,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7149,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2797,Z4751⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6202 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2020,Z7363,Z2020,Z2020⟩,Z3157,Z4935⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5259,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6649,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2286 112),Z7816,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3509⟩,⟨⟨Z471,Z5706,Z471,Z471⟩,⟨(R u32 Z1582 32),Z6918,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2469 48),Z3823⟩,⟨⟨Z652,(R Z6036 u74 74),Z652,Z652⟩,⟨Z1871,(R Z7193 u74 74),Z1871,Z1871⟩,(R u118 (R u116 Z2867 116) 118),Z4778⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6290,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2065 112),(R Z7426 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3260 u123 123),Z5042⟩⟩,⟨⟨⟨Z287,Z5305,Z287,Z287⟩,⟨(R u32 Z1432 32),(R Z6749 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2339,Z3560⟩,⟨⟨Z519,Z5788,Z519,Z519⟩,⟨(R u32 Z1642 32),Z7001,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2515 113),Z3860⟩,⟨⟨Z678,Z6090,Z678,Z678⟩,⟨(R Z1946 u34 34),(R (R Z7237 u74 74) u85 85),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z2993 u114 114),Z4870⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6353 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2130 u97 97),Z7485,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3323,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5144,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z1191 83),(R Z6465 u85 85),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u59 Z2208 59),Z7561,(R u59 Z2208 59),(R u59 Z2208 59)⟩,Z3392⟩,⟨⟨Z336,Z5534,Z336,Z336⟩,⟨(R Z1516 u85 85),Z6799,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2376 112),Z3666⟩,⟨⟨(R Z563 u67 67),Z5870,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7088,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u118 Z2774 118),Z4733⟩,⟨⟨Z748,(R Z6172 u74 74),Z748,Z748⟩,⟨Z1995,Z7311,Z1995,Z1995⟩,Z3121,Z4921⟩⟩,⟨⟨⟨Z187,Z5203,Z187,Z187⟩,⟨(R u96 Z1244 96),Z6599,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2249 48),(R Z7686 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3439⟩,⟨⟨Z380,Z5625,Z380,Z380⟩,⟨(R u96 Z1557 96),Z6886,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2430 112),Z3738⟩,⟨⟨Z628,Z5998,Z628,Z628⟩,⟨(R (R Z1844 u34 34) u52 52),Z7157,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R (R Z2813 u51 51) u53 53),Z4760⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6224 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2025,Z7374,Z2025,Z2025⟩,Z3181,Z4961⟩⟩,⟨⟨⟨Z263,Z5265,Z263,Z263⟩,⟨Z1360,Z6706,Z1360,Z1360⟩,Z2306,Z3521⟩,⟨⟨Z475,Z5724,Z475,Z475⟩,⟨(R u96 Z1604 96),Z6931,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2474 112),Z3827⟩,⟨⟨Z658,Z6046,Z658,Z658⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7203 u74 74) u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2946,Z4805⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z6302 u85 85),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2074 112),(R Z7433 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5058⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5362,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1446 96),(R Z6756 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2343,Z3615⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5815,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),Z7009,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u116 Z2672 116),Z3866⟩,⟨⟨Z694,(R Z6104 u74 74),Z694,Z694⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z7262 u74 74),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R Z2998 u114 114),Z4897⟩,⟨⟨Z1098,Z6372,Z1098,Z1098⟩,⟨(R Z2135 u97 97),(R Z7505 u85 85),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3327,Z5094⟩⟩⟩,⟨⟨⟨⟨Z154,Z5157,Z154,Z154⟩,⟨(R u32 Z1203 32),(R Z6484 u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2228,(R Z7656 u85 85),Z2228,Z2228⟩,Z3412⟩,⟨⟨(R Z348 u67 67),Z5558,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1521 32),(R Z6820 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2386 112),Z3675⟩,⟨⟨Z568,Z5879,Z568,Z568⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7109 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u118 (R Z2781 u114 114) 118),Z4737⟩,⟨⟨Z764,(R Z6179 u74 74),Z764,Z764⟩,⟨Z2009,Z7319,Z2009,Z2009⟩,Z3132,Z4926⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5217,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6614,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2260 48),Z7781,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3447⟩,⟨⟨Z403,Z5662,Z403,Z403⟩,⟨(R u96 Z1561 96),(R Z6901 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2435 112),Z3759⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6003,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u98 Z1848 98),(R Z7174 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2834 u115 115),Z4769⟩,⟨⟨Z900,(R Z6245 u85 85),Z900,Z900⟩,⟨(R u48 Z2041 48),(R Z7399 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3191,Z4984⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5279,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u83 Z1403 83),(R Z6714 u74 74),(R u83 Z1403 83),(R u83 Z1403 83)⟩,Z2313,Z3528⟩,⟨⟨Z479,Z5733,Z479,Z479⟩,⟨(R u96 Z1608 96),(R Z6947 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2478 112),Z3831⟩,⟨⟨Z666,Z6068,Z666,Z666⟩,⟨Z1917,(R Z7211 u74 74),Z1917,Z1917⟩,(R u50 Z2961 50),Z4833⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z6322,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7460,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3300 96) 112),Z5064⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5422,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u25 Z1471 25),(R Z6763 u74 74),(R u25 Z1471 25),(R u25 Z1471 25)⟩,Z2347,Z3619⟩,⟨⟨Z541,Z5830,Z541,Z541⟩,⟨(R u96 Z1652 96),Z7021,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3871⟩,⟨⟨Z706,(R Z6121 u85 85),Z706,Z706⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z7274 u74 74),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u59 Z3018 59),Z4905⟩,⟨⟨(R Z1121 u54 54),Z6389,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2162 u34 34),Z7531,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3335,Z5106⟩⟩⟩,⟨⟨⟨⟨Z161,Z5173,Z161,Z161⟩,⟨(R u32 Z1219 32),Z6570,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2237,(R Z7663 u85 85),Z2237,Z2237⟩,Z3420⟩,⟨⟨Z353,Z5583,Z353,Z353⟩,⟨(R u32 Z1531 32),(R Z6826 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2402 48),Z3703⟩,⟨⟨Z591,Z5956,Z591,Z591⟩,⟨Z1796,(R Z7115 u85 85),Z1796,Z1796⟩,(R u118 (R Z2786 u114 114) 118),Z4743⟩,⟨⟨Z775,(R Z6198 u74 74),Z775,Z775⟩,⟨Z2016,(R Z7339 u85 85),Z2016,Z2016⟩,Z3151,Z4931⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u25 Z1316 25),Z6620,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2274 112),Z7800,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3460⟩,⟨⟨(R u65 Z447 65),Z5684,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1577 32),(R Z6908 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2460 48),Z3763⟩,⟨⟨Z647,Z6020,Z647,Z647⟩,⟨(R u98 Z1857 98),(R Z7184 u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2839 u115 115),Z4774⟩,⟨⟨(R Z904 u17 17),Z6262,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u48 Z2048 48),Z7407,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3211,Z5007⟩⟩,⟨⟨⟨Z277,Z5291,Z277,Z277⟩,⟨(R u32 Z1425 32),(R Z6731 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2326,Z3553⟩,⟨⟨(R Z483 u9 9),Z5745,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1634 32),Z6955,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2483 112),Z3855⟩,⟨⟨Z670,Z6076,Z670,Z670⟩,⟨(R Z1922 u97 97),(R (R Z7230 u74 74) u85 85),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2984,Z4857⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z6338,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z2112,Z7467,Z2112,Z2112⟩,Z3317,Z5068⟩⟩,⟨⟨⟨Z310,Z5453,Z310,Z310⟩,⟨(R u25 Z1484 25),Z6785,(R u25 Z1484 25),(R u25 Z1484 25)⟩,(R u48 Z2352 48),Z3647⟩,⟨⟨Z548,Z5837,Z548,Z548⟩,⟨(R u96 Z1656 96),Z7068,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 (R u113 Z2712 113) 118),Z3875⟩,⟨⟨Z721,Z6138,Z721,Z721⟩,⟨Z1980,Z7293,Z1980,Z1980⟩,Z3052,Z4910⟩,⟨⟨(R u118 Z1141 118),Z6400,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u98 Z2176 98),Z7538,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3352,Z5117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5139,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1164,(R Z6461 u85 85),Z1164,Z1164⟩,⟨(R u59 Z2203 59),Z7548,(R u59 Z2203 59),(R u59 Z2203 59)⟩,Z3384⟩,⟨⟨Z328,Z5487,Z328,Z328⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6794 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2363 48),Z3660⟩,⟨⟨(R Z559 u67 67),Z5865,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z7083 u85 85),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R u118 Z2763 118),Z3881⟩,⟨⟨Z739,Z6160,Z739,Z739⟩,⟨Z1991,Z7304,Z1991,Z1991⟩,Z3108,Z4916⟩⟩,⟨⟨⟨Z184,Z5186,Z184,Z184⟩,⟨(R u96 Z1236 96),Z6590,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R Z7672 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3430⟩,⟨⟨Z377,Z5601,Z377,Z377⟩,⟨(R u96 Z1547 96),Z6855,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2411 48),Z3712⟩,⟨⟨Z618,(R Z5981 u85 85),Z618,Z618⟩,⟨Z1818,Z7151,Z1818,Z1818⟩,Z2807,Z4754⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6206 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2021,Z7366,Z2021,Z2021⟩,Z3158,Z4936⟩⟩,⟨⟨⟨Z247,Z5261,Z247,Z247⟩,⟨(R (R Z1357 u74 74) u89 89),Z6690,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2295,Z7827,Z2295,Z2295⟩,Z3510⟩,⟨⟨Z472,Z5707,Z472,Z472⟩,⟨(R u96 Z1599 96),Z6923,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2471 48),Z3824⟩,⟨⟨Z653,Z6038,Z653,Z653⟩,⟨Z1873,(R Z7194 u74 74),Z1873,Z1873⟩,(R u113 Z2924 113),Z4779⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6293,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2067 112),(R Z7427 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3261,Z5053⟩⟩,⟨⟨⟨Z288,Z5306,Z288,Z288⟩,⟨(R u96 Z1440 96),(R Z6750 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2340,Z3561⟩,⟨⟨Z522,Z5795,Z522,Z522⟩,⟨(R u96 Z1643 96),Z7002,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z3861⟩,⟨⟨Z679,Z6092,Z679,Z679⟩,⟨(R Z1948 u54 54),(R Z7257 u74 74),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2994 u114 114),Z4875⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6368,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2131 u97 97),Z7487,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3324,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5145,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1192 83),(R Z6466 u85 85),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u59 Z2209 59),Z7563,(R u59 Z2209 59),(R u59 Z2209 59)⟩,Z3393⟩,⟨⟨Z340,Z5537,Z340,Z340⟩,⟨(R (R Z1517 u85 85) u89 89),Z6802,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2377 112),Z3668⟩,⟨⟨(R Z564 u67 67),Z5871,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1765,Z7091,Z1765,Z1765⟩,(R u118 Z2775 118),Z4734⟩,⟨⟨Z749,(R Z6174 u74 74),Z749,Z749⟩,⟨Z1996,Z7312,Z1996,Z1996⟩,(R (R Z3126 u53 53) u57 57),Z4922⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5211,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z6600,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2254 48),Z7773,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3443⟩,⟨⟨Z385,Z5649,Z385,Z385⟩,⟨(R u96 Z1558 96),Z6887,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2431 112),Z3741⟩,⟨⟨Z634,Z6000,Z634,Z634⟩,⟨(R u98 Z1845 98),Z7167,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2822,Z4762⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6230 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2027,Z7376,Z2027,Z2027⟩,(R Z3182 u54 54),Z4979⟩⟩,⟨⟨⟨Z267,Z5266,Z267,Z267⟩,⟨(R u59 (R u25 Z1364 25) 59),Z6707,(R u59 (R u25 Z1364 25) 59),(R u59 (R u25 Z1364 25) 59)⟩,Z2310,Z3522⟩,⟨⟨Z476,Z5727,Z476,Z476⟩,⟨(R u96 Z1605 96),Z6937,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2475 112),Z3828⟩,⟨⟨Z659,(R Z6053 u85 85),Z659,Z659⟩,⟨Z1899,(R Z7206 u74 74),Z1899,Z1899⟩,(R u50 Z2957 50),Z4807⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6314,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2076 112),Z7453,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5060⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5368,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1450 96),(R Z6757 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2344,Z3616⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5816,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1649 96),Z7013,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 Z2674 116),Z3868⟩,⟨⟨Z695,Z6106,Z695,Z695⟩,⟨(R u98 Z1957 98),(R Z7264 u74 74),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u59 Z3005 59),Z4900⟩,⟨⟨Z1101,Z6374,Z1101,Z1101⟩,⟨Z2136,(R Z7508 u85 85),Z2136,Z2136⟩,Z3328,Z5096⟩⟩⟩,⟨⟨⟨⟨Z156,Z5160,Z156,Z156⟩,⟨(R u32 Z1215 32),(R Z6489 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2230,(R Z7657 u85 85),Z2230,Z2230⟩,Z3415⟩,⟨⟨(R Z349 u67 67),Z5561,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1522 32),(R Z6821 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2387 112),Z3677⟩,⟨⟨Z569,Z5883,Z569,Z569⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7110 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u118 (R Z2782 u114 114) 118),Z4738⟩,⟨⟨Z771,(R (R Z6185 u74 74) u85 85),Z771,Z771⟩,⟨Z2010,(R Z7334 u85 85),Z2010,Z2010⟩,Z3139,Z4928⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5227,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1307,Z6616,Z1307,Z1307⟩,⟨(R u48 Z2261 48),Z7791,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3451⟩,⟨⟨Z404,Z5671,Z404,Z404⟩,⟨(R u32 Z1573 32),(R Z6902 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2436 112),Z3760⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6004,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u116 Z1852 116),(R (R Z7176 u74 74) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2835 u115 115),Z4770⟩,⟨⟨(R u50 Z901 50),(R Z6246 u85 85),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u48 Z2044 48),Z7402,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u118 Z3193 118),Z4985⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5280,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1409 u89 89) u123 123),Z6716,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,Z2314,Z3531⟩,⟨⟨(R Z480 u9 9),Z5738,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1629 32),Z6950,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2479 112),Z3832⟩,⟨⟨Z667,Z6070,Z667,Z667⟩,⟨(R Z1918 u97 97),(R Z7212 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2962,Z4848⟩,⟨⟨(R u83 Z1018 83),Z6324,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7461,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3306 96) 112),Z5065⟩⟩,⟨⟨⟨Z300,Z5423,Z300,Z300⟩,⟨Z1476,Z6779,Z1476,Z1476⟩,(R u48 Z2349 48),Z3620⟩,⟨⟨Z542,Z5831,Z542,Z542⟩,⟨(R u96 Z1653 96),(R Z7039 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3872⟩,⟨⟨(R Z718 u74 74),(R Z6122 u85 85),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u98 Z1968 98),(R Z7275 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u59 (R (R Z3020 u51 51) u57 57) 59),Z4906⟩,⟨⟨Z1133,Z6390,Z1133,Z1133⟩,⟨(R u98 Z2164 98),Z7532,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3337,Z5107⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5178,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1221 32),Z6572,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2238 u123 123),(R Z7664 u85 85),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3422⟩,⟨⟨Z354,Z5586,Z354,Z354⟩,⟨(R u32 Z1532 32),(R Z6828 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2403 48),Z3704⟩,⟨⟨(R Z612 u74 74),Z5958,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7117 u85 85),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2787,Z4745⟩,⟨⟨Z777,(R Z6199 u74 74),Z777,Z777⟩,⟨Z2017,(R Z7340 u85 85),Z2017,Z2017⟩,Z3153,Z4932⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5240,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u25 Z1317 25),Z6628,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u112 Z2275 112),Z7802,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3462⟩,⟨⟨(R u65 Z450 65),Z5692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1578 32),(R Z6909 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2462 48),Z3764⟩,⟨⟨Z648,Z6026,Z648,Z648⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z7187 u74 74),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,Z2840,Z4775⟩,⟨⟨Z920,Z6266,Z920,Z920⟩,⟨(R u48 Z2050 48),Z7408,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u59 Z3222 59),Z5023⟩⟩,⟨⟨⟨Z281,Z5298,Z281,Z281⟩,⟨(R u32 Z1426 32),Z6734,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2330,Z3555⟩,⟨⟨(R Z484 u9 9),Z5746,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1636 32),Z6958,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2484 112),Z3856⟩,⟨⟨Z671,Z6085,Z671,Z671⟩,⟨(R Z1923 u97 97),(R (R Z7231 u74 74) u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2985,Z4858⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z6340,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z2113,Z7471,Z2113,Z2113⟩,Z3319,Z5069⟩⟩,⟨⟨⟨Z320,Z5459,Z320,Z320⟩,⟨(R u25 Z1485 25),Z6786,(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R u48 Z2359 48),Z3649⟩,⟨⟨Z550,Z5849,Z550,Z550⟩,⟨(R u96 Z1657 96),(R Z7070 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u118 (R u113 Z2713 113) 118),Z3876⟩,⟨⟨(R Z723 u74 74),Z6140,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1981,(R Z7295 u85 85),Z1981,Z1981⟩,(R Z3078 u52 52),Z4911⟩,⟨⟨(R Z1142 u85 85),(R Z6457 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2179 98),Z7539,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3355,Z5119⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20602 ok20602)
