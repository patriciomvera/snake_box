import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s15660 : Store4 := (node (node (node (node (node (node (lf 40134926016521) (lf 129749620391972) (lf 40134926016521) (lf 40134926016521)) (lf 1712209) (lf 3514795) (lf 17247272968)) (node (lf 990895282853224602) (lf 138003676356811) (lf 3309929) (lf 1157540564095877158)) (node (lf 11879686289) (lf 7315742795) (lf 8855392010868080934952) (lf 4563812360)) (node (lf 1564833) (lf 69827109511255) (lf 9372026953419035902006) (lf 1125977980355887118))) (node (node (node (lf 95668115996815) (lf 945847186716393510) (lf 95668115996815) (lf 95668115996815)) (lf 119861130461395) (lf 3522845) (lf 115459526115340)) (node (lf 160532187676709) (lf 14832804045) (lf 3219847) (lf 115459526115396)) (node (lf 12819292327) (lf 13429734148749316948012) (lf 8855355984270085161004) (lf 84665750994956)) (node (lf 178126521466949) (lf 113643749955258445950812216) (lf 9372080998813587701818) (lf 945840589646364698))) (node (node (node (lf 1482909) (lf 115454224400434) (lf 1482909) (lf 1482909)) (lf 16577667287) (lf 3506491) (lf 1157560353694859278)) (node (lf 2751766537) (lf 1826977) (lf 9371657643955939688476) (lf 1126015366369067090)) (node (lf 67623924949019) (lf 7583948847) (lf 8855355985369596788782) (lf 129749620244492)) (node (lf 1486246157188972619) (lf 13946306040904549089338) (lf 8043708269816829296716) (lf 1107970178647736346))) (node (node (node (lf 50029859676187) (lf 1062964968028782660) (lf 50029859676187) (lf 50029859676187)) (lf 16711885001) (lf 3539285) (lf 141298384551972)) (node (lf 15906349229) (lf 16443613413) (lf 9150368779262130241576) (lf 1098956382188716040)) (node (lf 16980091053) (lf 2007157) (lf 9150666023434607001652) (lf 945833992576598030)) (node (lf 1062970472298815690) (lf 139105067245757) (lf 9150666041026793046100) (lf 9224480007033692536858)))) (node (node (node (node (lf 42334217707533) (lf 1126010965704917028) (lf 42334217707533) (lf 42334217707533)) (lf 14027448465) (lf 3293449) (lf 115459526115336)) (node (lf 12819095707) (lf 138003407790235) (lf 3211631) (lf 1157562554328760358)) (node (lf 1378133375436881971) (lf 16846266603) (lf 9150566937645734903848) (lf 137447141163016)) (node (lf 2105533) (lf 1684415537923154006) (lf 9298059835337991585850) (lf 7748542316153569624078))) (node (node (node (lf 1187857) (lf 1125991174495567910) (lf 1187857) (lf 1187857)) (lf 1744981) (lf 3195173) (lf 141303753916428)) (node (lf 161631296618535) (lf 8523604047) (lf 3506557) (lf 141303753916484)) (node (lf 8120639541) (lf 130307497500845) (lf 7822230230848925761582) (lf 4563697676)) (node (lf 15503909071) (lf 2056315) (lf 8855392028460266979400) (lf 747682205102555162))) (node (node (node (lf 14429905049) (lf 137447141310514) (lf 14429905049) (lf 14429905049)) (lf 1761491) (lf 3178821) (lf 84665751052314)) (node (lf 12349415590) (lf 1777825) (lf 8855419025868775440412) (lf 1157562559026380908)) (node (lf 138001394393243) (lf 1648379043382935598) (lf 9150539919346505515054) (lf 115454224400396)) (node (lf 128657491853515) (lf 9372081034555501134042) (lf 9150666036628746534988) (lf 1098962979258925082))) (node (node (node (lf 102815008792731) (lf 9002956974950468698186) (lf 102815008792731) (lf 102815008792731)) (lf 67626072694859) (lf 3408225) (lf 141300800765988)) (node (lf 11879702695) (lf 1892519) (lf 8855256902879259574312) (lf 84665750994952)) (node (lf 12819325103) (lf 68727329169461) (lf 8855337975369133785142) (lf 747675606824828942)) (node (lf 1695823) (lf 1153061709118423230) (lf 9298239994716249522262) (lf 945847186716147748)))) (node (node (node (node (lf 1171471) (lf 1126015363751493668) (lf 1171471) (lf 1171471)) (lf 16174948553) (lf 3293453) (lf 141296773742604)) (node (lf 270365) (lf 9224371956933029609626) (lf 3178869) (lf 141301337702450)) (node (lf 134153036562613) (lf 2056427) (lf 9372026945722454507560) (lf 1062964968028782600)) (node (lf 1450145) (lf 135805995245751) (lf 9298113878533520130106) (lf 9076743918260092289038))) (node (node (node (lf 114361021759633) (lf 9224281855247157641254) (lf 114361021759633) (lf 114361021759633)) (lf 14564368595) (lf 3326245) (lf 1157516373229092878)) (node (lf 100067236446375) (lf 14967038159) (lf 8855193839290336739344) (lf 1157559258209747018)) (node (lf 12416639129) (lf 8855504637150434525356) (lf 7822239238048180518958) (lf 91264028819468)) (node (lf 15436792014) (lf 68727732002907) (lf 9150566955237920948296) (lf 9002758790178584969242))) (node (node (node (lf 14362787992) (lf 1107996566926999602) (lf 14362787992) (lf 14362787992)) (lf 8120901717) (lf 3293509) (lf 141297579491354)) (node (lf 15772115117) (lf 2900074) (lf 9371783745845017919518) (lf 84664140267528)) (node (lf 16845856923) (lf 140753663295664) (lf 9150548926545760272430) (lf 1098993765584617484)) (node (lf 59928551710789) (lf 9298289549712696230074) (lf 9150539936938691559502) (lf 9002920919765170602010))) (node (node (node (lf 119857371906203) (lf 9224471030620763357266) (lf 119857371906203) (lf 119857371906203)) (lf 121510733439179) (lf 3195235) (lf 141301337702436)) (node (lf 12819226767) (lf 8120770601) (lf 7600959370658021179432) (lf 4563697672)) (node (lf 17114325175) (lf 136905641205973) (lf 9150512902146787754038) (lf 9002758783581515202574)) (node (lf 14027448523) (lf 2105599) (lf 9372081016405773746266) (lf 111055640870948)))) (node (node (node (node (lf 1216014783430656015) (lf 1062940778772709414) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1522266157846528083) (lf 3293455) (lf 17247387660)) (node (lf 1319065) (lf 6241869901) (lf 3252619) (lf 141303753916466)) (node (lf 65425170161703) (lf 68727060930605) (lf 7527082324569524437036) (lf 78068681129996)) (node (lf 46734412161093) (lf 9372063017957162926262) (lf 9298140900131284402234) (lf 747682203089272858))) (node (node (node (lf 1286297) (lf 9224434977634488516646) (lf 1286297) (lf 1286297)) (lf 1761367) (lf 3309863) (lf 1157536164438687758)) (node (lf 1384489) (lf 1827037) (lf 9371846792941266337816) (lf 1157554860700041298)) (node (lf 12416524441) (lf 7584178255) (lf 9297978763947629002798) (lf 1125991174495322124)) (node (lf 1663051) (lf 69827243630651) (lf 9372026963314640552008) (lf 909811792090644506))) (node (node (node (lf 1777817) (lf 1126015363751493682) (lf 1777817) (lf 1777817)) (lf 16711885015) (lf 3244363) (lf 1157554856941944858)) (node (lf 15704998062) (lf 1925351) (lf 7379481348182792060968) (lf 78068681129992)) (node (lf 8389107741) (lf 16846348531) (lf 9150485879449511854132) (lf 693632411296284686)) (node (lf 59928551661581) (lf 68727732019293) (lf 9150666037728258162766) (lf 9002956948562189631514))) (node (node (lf 10478164998020239958042) (lf 121510733373595) (lf 3342691) (lf 141304022384676)) (node (lf 11879702697) (lf 197920146653224) (lf 9371864816135868874792) (lf 91264028819464)) (node (lf 96718788214909369626001440) (lf 9150688575524852891828) (lf 9150566945342316298294) (lf 945833992576712718)) (node (lf 13893197967) (lf 3187075) (lf 17247535137) (lf 135247849472036))))) (node (node (node (node (node (lf 1188989885655154697) (lf 945866977925742628) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 5436448841) (lf 3383707) (lf 141298384551944)) (node (lf 1302559) (lf 138003407855819) (lf 3342697) (lf 1157554857747251238)) (node (lf 11879653521) (lf 1007723) (lf 8855401018067335692328) (lf 111055640870920)) (node (lf 2105535) (lf 69827109511223) (lf 9372062982216054931510) (lf 909805195021025294))) (node (node (node (lf 113260302041231) (lf 1062940778772856870) (lf 113260302041231) (lf 113260302041231)) (lf 133055269994707) (lf 3359007) (lf 141301337702412)) (node (lf 1368103) (lf 16980353229) (lf 3244411) (lf 141301337702468)) (node (lf 135802505322663) (lf 13429788191944845393964) (lf 8855419034664868462636) (lf 945840589646282764)) (node (lf 14430101705) (lf 1153058410315284696) (lf 9150503904843137646664) (lf 1107970178647621658))) (node (node (node (lf 1745053) (lf 129749620391986) (lf 1745053) (lf 1745053)) (lf 1777879) (lf 3350935) (lf 1157562552718147598)) (node (lf 101166882300070) (lf 2105565) (lf 9371783744745506291740) (lf 1157562557281550418)) (node (lf 11585104751533025091610) (lf 8523702351) (lf 7896134300734210031662) (lf 134148203626508)) (node (lf 120410416455883) (lf 139105067032763) (lf 8855401037858544992332) (lf 1125984577425653786))) (node (node (node (lf 50031738724379) (lf 1098993765584617540) (lf 50031738724379) (lf 50031738724379)) (lf 14564270233) (lf 3359063) (lf 17247387684)) (node (lf 129754989985965) (lf 16376496357) (lf 9371729708147047514152) (lf 1107963581577674760)) (node (lf 4228341791) (lf 68727597867093) (lf 9372062981116543303732) (lf 1098956382188896270)) (node (lf 120960239378634) (lf 9445872513900345000124) (lf 9298239993616737894484) (lf 91262820859940)))) (node (node (node (node (lf 42334217805837) (lf 1062964968028782628) (lf 42334217805837) (lf 42334217805837)) (lf 14027432137) (lf 3326217) (lf 141303082745864)) (node (lf 12819095695) (lf 9224371956933029675210) (lf 3244399) (lf 17247535154)) (node (lf 1482805) (lf 15906726091) (lf 9371927866530652176424) (lf 115454224400392)) (node (lf 1515697) (lf 1684415537923153974) (lf 9371846811632964010042) (lf 9076707889463073259534))) (node (node (node (lf 9346855575561) (lf 7748542329347709157414) (lf 9346855575561) (lf 9346855575561)) (lf 64327135158341) (lf 3227941) (lf 141304022384652)) (node (lf 161631833489447) (lf 14967070935) (lf 3383707) (lf 141304022384708)) (node (lf 8120639513) (lf 139104127393965) (lf 9371756733043346669614) (lf 115454224138252)) (node (lf 14362984648) (lf 69827377979499) (lf 8855401035659521736776) (lf 7453232287984164061210))) (node (node (node (lf 14429905055) (lf 945866977925742642) (lf 14429905055) (lf 14429905055)) (lf 16577650899) (lf 3195205) (lf 88521021210650)) (node (lf 101166882300070) (lf 2105553) (lf 9371927859933582409756) (lf 1157560360539963508)) (node (lf 12819325083) (lf 1648386739964330030) (lf 9298113871936450363438) (lf 945866977925742604)) (node (lf 128657491869899) (lf 9372081034555501134010) (lf 9298239989218691383372) (lf 1107970178647883802))) (node (node (node (lf 120409073885339) (lf 9076743951245441122378) (lf 120409073885339) (lf 120409073885339)) (lf 50033349713947) (lf 3490145) (lf 115454224138273)) (node (lf 11879702671) (lf 8121098313) (lf 9150404808059149271080) (lf 84666958954504)) (node (lf 17114325179) (lf 1675407239156768820) (lf 9150485880549023481910) (lf 747675608032788494)) (node (lf 5436465227) (lf 1153061708849987774) (lf 9150666044325327929434) (lf 1107976775717404708)))) (node (node (node (node (lf 43432789811215) (lf 91264028917798) (lf 43432789811215) (lf 43432789811215)) (lf 14027399313) (lf 3162383) (lf 10804822028)) (node (lf 270361) (lf 9224362949183415074970) (lf 3277173) (lf 141303082745906)) (node (lf 1499191) (lf 1925323) (lf 9298275998224501112872) (lf 1098993765584617480)) (node (lf 2105521) (lf 9372063017957968363734) (lf 8855401027962940342330) (lf 9224317870850037137422))) (node (node (node (lf 417819) (lf 8707809049979369701414) (lf 417819) (lf 417819)) (lf 14832804051) (lf 3162407) (lf 141296774037518)) (node (lf 126455515512999) (lf 17114587343) (lf 7527046280379342618640) (lf 1157560357721391178)) (node (lf 16711622839) (lf 9298240007368015970476) (lf 7896026214343152943150) (lf 945847186716147724)) (node (lf 1646665) (lf 68727732002875) (lf 9298140907827865796680) (lf 9076545766473557393434))) (node (node (node (lf 14362787998) (lf 1126010965704917042) (lf 14362787998) (lf 14362787998)) (lf 8120901705) (lf 3342661) (lf 1157536165243994138)) (node (lf 12483674284) (lf 1892581) (lf 8855419026968287068190) (lf 3355541512)) (node (lf 1126004373065261210) (lf 16577896691) (lf 9371909855430677545006) (lf 1108000964973576204)) (node (lf 42336231399437) (lf 9372076526007534436538) (lf 8855401038958056620110) (lf 9076707896060143026202))) (node (node (lf 119859250954395) (lf 138003542139091) (lf 3228003) (lf 141303619682340)) (node (lf 855780697969049742) (lf 197920146980936) (lf 7896107275837910876200) (lf 111055640756232)) (node (lf 12819226783) (lf 9298276040563618513108) (lf 8855392018564662329398) (lf 9224119712466432475150)) (node (lf 114912858300559) (lf 2105597) (lf 9298276037806919712880) (lf 115454224252964)))) (node (node (node (node (lf 1216014783430770703) (lf 1098969576328544294) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 120410953392339) (lf 3326223) (lf 10805084172)) (node (lf 1319057) (lf 8389369885) (lf 3277175) (lf 137449758998578)) (node (lf 12416639143) (lf 62129722466349) (lf 8855247897879028072492) (lf 945833992576417804)) (node (lf 1459212463857270853) (lf 9372058511608756486326) (lf 9371927876426256826426) (lf 84665751076890))) (node (node (node (lf 12147990681) (lf 9224471006431507546150) (lf 12147990681) (lf 12147990681)) (lf 1540282755513507922) (lf 3326247) (lf 945844441963970574)) (node (lf 22542605918217) (lf 1827033) (lf 8855419023669752184856) (lf 1157559258746617938)) (node (lf 16711622825) (lf 7584178223) (lf 7600959373956556062766) (lf 4563812364)) (node (lf 12175328519692063703115) (lf 69827243499579) (lf 9298276015816687157320) (lf 945840589646479386))) (node (node (node (lf 14564139161) (lf 1126029657402867762) (lf 14564139161) (lf 14564139161)) (lf 14564368585) (lf 3293515) (lf 1157559254988521498)) (node (lf 1417261) (lf 1990887) (lf 7600842277067709333544) (lf 78069889089544)) (node (lf 12685107373) (lf 16577880275) (lf 9150512901047276126260) (lf 7748326143371455447054)) (node (lf 59929625468941) (lf 68727732019261) (lf 9298239990318203011150) (lf 9076743924857162055706))) (node (node (lf 85837127663781805736280076) (lf 138003542139035) (lf 3178857) (lf 141298384650278)) (node (lf 11879702673) (lf 1925227) (lf 8855364989270316662824) (lf 909818389160312840)) (node (lf 1564861) (lf 9298262528114529304756) (lf 9298140897932261146678) (lf 1062927584633176078)) (node (lf 122609439694991) (lf 3252619) (lf 141300800765985) (lf 137447141163044))))) (node (node (node (node (node (lf 1188989886728896521) (lf 1098989367538040868) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 14027448525) (lf 3178761) (lf 17247535112)) (node (lf 10551960982613844549658) (lf 120410684874907) (lf 3178861) (lf 1157559255793827878)) (node (lf 3691421747) (lf 876619) (lf 9150548923247225389096) (lf 115454224252936)) (node (lf 1548465) (lf 66528440148023) (lf 8043681238323460374586) (lf 945833992576860174))) (node (node (node (lf 113261375783055) (lf 1098969576328691750) (lf 113261375783055) (lf 113261375783055)) (lf 133055538430163) (lf 3490079) (lf 141303082745868)) (node (lf 30239724216359) (lf 8523604059) (lf 3277179) (lf 141303082745924)) (node (lf 16577388711) (lf 139104127590605) (lf 9298140892434703007788) (lf 1062934181702746124)) (node (lf 15503843529) (lf 1153058410315055288) (lf 8855365006862502707272) (lf 1125984577425539098))) (node (node (node (lf 1745077) (lf 134148203774002) (lf 1745077) (lf 1745077)) (lf 14967038163) (lf 3408193) (lf 141297579229210)) (node (lf 101166882300070) (lf 1810593) (lf 9371846795140289593372) (lf 1157559260491448428)) (node (lf 12685107355) (lf 8523702319) (lf 8855364992568851546158) (lf 135247849472012)) (node (lf 119860593524939) (lf 140204578791643) (lf 8855419052257054507084) (lf 945840589646626842))) (node (node (node (lf 6107160603) (lf 1126015363751493700) (lf 6107160603) (lf 6107160603)) (lf 16711884953) (lf 3318163) (lf 10805084196)) (node (lf 1433647) (lf 2023655) (lf 7379517376979811090472) (lf 84664811470856)) (node (lf 8523341855) (lf 68727597867061) (lf 8043618185729653817398) (lf 1107963581577854990)) (node (lf 1062970472298815690) (lf 8523833463) (lf 9150566962934502342742) (lf 91264028819492)))) (node (node (node (node (lf 1206988891270283277) (lf 1098993765584617508) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 16174948557) (lf 3178765) (lf 141303619682312)) (node (lf 8191210140627843104910) (lf 8191345281055680184474) (lf 3285391) (lf 141300800766002)) (node (lf 64324987412517) (lf 1941739) (lf 9150666016837537234984) (lf 945866977925742600)) (node (lf 1515681) (lf 1684412239320891446) (lf 8855392020763685584954) (lf 9224281842053018107918))) (node (node (node (lf 96767761850510) (lf 9002920926362240368678) (lf 96767761850510) (lf 96767761850510)) (lf 12544200349672429731908) (lf 3260709) (lf 1157509776159227918)) (node (lf 161631833538599) (lf 14967070927) (lf 6198808649475800924176) (lf 1157540566511796298)) (node (lf 12416639157) (lf 9298240007368016167116) (lf 7379517380278345973806) (lf 134148203511820)) (node (lf 15436726472) (lf 69827377979483) (lf 9150548940839411433544) (lf 7748380193164053757978))) (node (node (node (lf 12215107736) (lf 1062960569982206002) (lf 12215107736) (lf 12215107736)) (lf 2023639) (lf 3227973) (lf 84671052791834)) (node (lf 12349472937) (lf 1712289) (lf 9372062967922403770396) (lf 1157562559563251828)) (node (lf 16845889723) (lf 925805) (lf 9371900848231422787630) (lf 1126010965704917004)) (node (lf 1679437) (lf 9372081034555501002938) (lf 9372026965513663807564) (lf 1125984577425801242))) (node (node (node (lf 120409073901723) (lf 9224317903835385970762) (lf 120409073901723) (lf 120409073901723)) (lf 67626072694811) (lf 3514795) (lf 115459526115364)) (node (lf 12819226791) (lf 8121098281) (lf 8043618178033072422952) (lf 945840589646282760)) (node (lf 12819292335) (lf 1675405039931916340) (lf 9371846809433940754486) (lf 7453232281387094294542)) (node (lf 5302214671) (lf 2105473) (lf 9298239996915272777818) (lf 1125991174495322148)))) (node (node (node (node (lf 1215997190170869775) (lf 909818389160411174) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 1728595) (lf 3211535) (lf 17247272972)) (node (lf 1319071) (lf 9224371956382669815962) (lf 3162487) (lf 141303619682354)) (node (lf 65424767508519) (lf 1941613) (lf 9372062974519473537064) (lf 1108000964973576200)) (node (lf 2105505) (lf 9372063017957968232630) (lf 8855419042361449857082) (lf 9076897040647423164430))) (node (node (node (lf 679963) (lf 9002956955159259398182) (lf 679963) (lf 679963)) (lf 16443416787) (lf 3211559) (lf 88520216051726)) (node (lf 126456052383911) (lf 17114587295) (lf 8855220860888101011472) (lf 1157562556744679498)) (node (lf 12416622761) (lf 9298226494919463764140) (lf 8855256906177794457646) (lf 1062940778772611084)) (node (lf 4899512329) (lf 68727731871803) (lf 9371927884122838220872) (lf 9224119719063502241818))) (node (node (node (lf 1253401) (lf 1062964968028782642) (lf 1253401) (lf 1253401)) (lf 14564384981) (lf 3162443) (lf 945844442769276954)) (node (lf 15704899756) (lf 1925349) (lf 9371927861033094037534) (lf 115454223941640)) (node (lf 4094124061) (lf 16846332147) (lf 9150666020136072118318) (lf 1126015363751493644)) (node (lf 59928551710733) (lf 2072701) (lf 9371909873022863589454) (lf 9224281848650087874586))) (node (node (lf 119859250970779) (lf 121510733439131) (lf 3260771) (lf 141303753916452)) (node (lf 3288719405) (lf 197920146980904) (lf 9371846801737359360040) (lf 115454224138248)) (node (lf 17114325167) (lf 9298276040563618513076) (lf 8855401025763917086774) (lf 78069889384462)) (node (lf 14027448463) (lf 2105593) (lf 9372063014101892137072) (lf 129749620244516)))) (node (node (node (node (lf 113811198713999) (lf 1125991174495420454) (lf 113811198713999) (lf 113811198713999)) (lf 133605361361107) (lf 3391773) (lf 17247535116)) (node (lf 160531650773029) (lf 14832853205) (lf 3506553) (lf 141304022384690)) (node (lf 135802102669479) (lf 68726792233005) (lf 9297969755648862617644) (lf 84664811470860)) (node (lf 178125984563269) (lf 2039929) (lf 9150666026733141884986) (lf 84666959036442))) (node (node (node (lf 1482905) (lf 9224480013630762303526) (lf 1482905) (lf 1482905)) (lf 14564384979) (lf 3277107) (lf 1157540562485264398)) (node (lf 2751782949) (lf 1827025) (lf 9298239960631389061144) (lf 1108000967859552338)) (node (lf 16711622809) (lf 8523751503) (lf 8855337970971087274030) (lf 111055640870924)) (node (lf 1486246156383649867) (lf 67627146502203) (lf 9372062992111659581512) (lf 1062934181702942746))) (node (node (node (lf 1269787) (lf 945866977925742660) (lf 1269787) (lf 1269787)) (lf 16711885013) (lf 3277139) (lf 1157560354500165658)) (node (lf 59926403915789) (lf 1990891) (lf 7822203205952626606120) (lf 909805195020582920)) (node (lf 12685058221) (lf 16846315731) (lf 9150539922645040398388) (lf 747675606019506190)) (node (lf 130306155323595) (lf 114852675792886373586534460) (lf 9372062995410194464846) (lf 9224317877447106904090))) (node (node (lf 12684861595) (lf 122610245066955) (lf 3211625) (lf 141298384797734)) (node (lf 16174686383) (lf 893035) (lf 9150512894450206359592) (lf 945847186716147720)) (node (lf 1564857) (lf 9298276040562678857908) (lf 9150666024534118629430) (lf 1098956382189010958)) (node (lf 14966972559) (lf 3318163) (lf 78067540279304) (lf 111055641018404))))) (node (node (node (node (node (lf 1188989886728962057) (lf 1107996566926999588) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 14027448521) (lf 3211529) (lf 141300800765960)) (node (lf 10671579279) (lf 138003407855771) (lf 3244397) (lf 1157560355305472038)) (node (lf 3959857203) (lf 8255266891) (lf 8855419032465845207080) (lf 135247849472008)) (node (lf 1548449) (lf 69826975031351) (lf 9150485882748046737466) (lf 1125977980356034574))) (node (node (node (lf 113261375897743) (lf 1107976775717650470) (lf 113261375897743) (lf 113261375897743)) (lf 133055538446547) (lf 3178789) (lf 141303619682316)) (node (lf 1324087980348211239) (lf 6376054863) (lf 3416479) (lf 141303619682372)) (node (lf 1107989974287311014) (lf 139104127590573) (lf 9150666019036560490540) (lf 3355738124)) (node (lf 15503909065) (lf 1153058410180837560) (lf 9371873840927309676616) (lf 747682203894595610))) (node (node (node (lf 116560313417880) (lf 135247849619506) (lf 116560313417880) (lf 116560313417880)) (lf 16577650899) (lf 3547567) (lf 1157516374034399258)) (node (lf 11812544678) (lf 2105561) (lf 8855401011470265925660) (lf 1157560360003092588)) (node (lf 16845873339) (lf 8523472943) (lf 9150512897748741242926) (lf 137447141163020)) (node (lf 128656686547147) (lf 138005018534075) (lf 9298140910026889052236) (lf 1062934181703090202))) (node (node (node (lf 50031738740763) (lf 8707809069770579001418) (lf 50031738740763) (lf 50031738740763)) (lf 1794139) (lf 3375457) (lf 17247535140)) (node (lf 3154436111) (lf 16577781927) (lf 8043600163634562908200) (lf 747682203089190920)) (node (lf 12819325111) (lf 66528305913909) (lf 9297996782744185028662) (lf 1125977980355772430)) (node (lf 129757137731789) (lf 69827243728959) (lf 9150666042126304673878) (lf 909818389160312868)))) (node (node (node (node (lf 1207006484530069517) (lf 1108000964973576228) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 14027432081) (lf 3244301) (lf 141304022384648)) (node (lf 270367) (lf 9224371956933029675162) (lf 3309935) (lf 115459526115378)) (node (lf 11363716799950966136882) (lf 16846250187) (lf 9298239969427482083368) (lf 1126010965704917000)) (node (lf 2105529) (lf 1684415537855774774) (lf 9150539925943575281722) (lf 8707809036785230168078))) (node (node (node (lf 936845490254913678) (lf 9076707902657212792870) (lf 936845490254913678) (lf 936845490254913678)) (lf 134704738771155) (lf 3309861) (lf 141296773922830)) (node (lf 100617059377319) (lf 17114587355) (lf 7379454313390888255504) (lf 1157554860163170378)) (node (lf 12416639145) (lf 9298240007368016167084) (lf 7600878309163263246382) (lf 91262820859916)) (node (lf 15436792008) (lf 69827377979451) (lf 8855419050058031251528) (lf 8707610884998695272474))) (node (node (node (lf 14362591384) (lf 1098989367538040882) (lf 14362591384) (lf 14362591384)) (lf 5973401673) (lf 3260741) (lf 141297579343898)) (node (lf 12550791341) (lf 9445732885817342951584) (lf 8855220868584682405918) (lf 1157562559697469558)) (node (lf 138001528610971) (lf 140753663525072) (lf 8855401021365870575662) (lf 1062964968028782604)) (node (lf 51132458688581) (lf 9372081034554964132026) (lf 9372062994310682837068) (lf 7748542322750639390746))) (node (node (node (lf 102265185861787) (lf 9224435001823744327762) (lf 102265185861787) (lf 102265185861787)) (lf 67626072629275) (lf 3162467) (lf 115457378631716)) (node (lf 11745419407) (lf 7583899689) (lf 9371783751342576058408) (lf 3355738120)) (node (lf 12819292319) (lf 1675407238955171892) (lf 7896134305132256542774) (lf 7748380186566983991310)) (node (lf 6375989263) (lf 1056889) (lf 9372063002007264231514) (lf 4563812388)))) (node (node (node (node (lf 1216014782356914191) (lf 945847186716246054) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 6107603027) (lf 3244303) (lf 141298384551948)) (node (lf 1319069) (lf 6241869909) (lf 3211639) (lf 135250735710258)) (node (lf 65424633258023) (lf 68727060930637) (lf 9372080988917983051816) (lf 1126015363751493640)) (node (lf 9445588753034933305504) (lf 9150697582724241866934) (lf 9150566947541339553850) (lf 9224470993237368012814))) (node (node (node (lf 679987) (lf 9224317884044176670758) (lf 679987) (lf 679987)) (lf 1098999269854716114) (lf 3227943) (lf 141296774184974)) (node (lf 126456052433063) (lf 106390194915959185433296928) (lf 6862999522521609830416) (lf 1062964971585765458)) (node (lf 16711622837) (lf 9298240007367613317292) (lf 9150404811357684154414) (lf 1107976775717404684)) (node (lf 14497218761) (lf 69827243630683) (lf 9298239987019668127816) (lf 84666959151130))) (node (node (node (lf 1515673) (lf 1108000964973576242) (lf 1515673) (lf 1515673)) (lf 14564384969) (lf 3195211) (lf 1157540563290570778)) (node (lf 15704998060) (lf 1990885) (lf 9298239963929923944478) (lf 747675606019325960)) (node (lf 4094074925) (lf 16443662547) (lf 9372062977818008420398) (lf 693632410356760590)) (node (lf 59928820162629) (lf 68727732084845) (lf 8855419053356566134862) (lf 8707809043382299934746))) (node (node (lf 1286173) (lf 138003542139083) (lf 3309923) (lf 137449758998564)) (node (lf 11879702701) (lf 197919609782312) (lf 8855355982071061905448) (lf 91262820859912)) (node (lf 17114325151) (lf 9298276040563618382004) (lf 8855419040162426601526) (lf 909805195020877838)) (node (lf 14966972619) (lf 2105585) (lf 9372081032898448162936) (lf 134148203626532)))) (node (node (node (node (lf 113811198828687) (lf 909818389160558630) (lf 113811198828687) (lf 113811198828687)) (lf 133605361377491) (lf 3490077) (lf 141300800765964)) (node (lf 160532187643941) (lf 14832853197) (lf 3187075) (lf 141300800766020)) (node (lf 16577405111) (lf 13429788193594314408012) (lf 8043699245025388494892) (lf 747682203089190924)) (node (lf 178126521434181) (lf 8121147509) (lf 9372062984415078187066) (lf 909811792090529818))) (node (node (node (lf 1745049) (lf 111055641018418) (lf 1745049) (lf 1745049)) (lf 14564384979) (lf 3391797) (lf 1157559254183215118)) (node (lf 2751782921) (lf 2105567) (lf 9372062965723380514840) (lf 1157560358258262098)) (node (lf 1531963) (lf 8523751471) (lf 9150485876150976970798) (lf 115454224252940)) (node (lf 1486246157188956235) (lf 13946297033705294348346) (lf 9372081006510169096264) (lf 1098962979258777626))) (node (node (node (lf 32437673631771) (lf 1126010965704917060) (lf 32437673631771) (lf 32437673631771)) (lf 14564368537) (lf 3293523) (lf 1157562553523453978)) (node (lf 15906250925) (lf 133056612319460) (lf 8855220874082240544808) (lf 945833992576417800)) (node (lf 12684992669) (lf 1126035163149394130) (lf 8855419039062914973748) (lf 78068681310222)) (node (lf 130306960629963) (lf 139105067245805) (lf 9372081009808703979598) (lf 9224434971037418749978))) (node (node (lf 14832345243) (lf 138003676356819) (lf 3228009) (lf 1157536166049300518)) (node (lf 11879686313) (lf 8255283307) (lf 9371873823335123632168) (lf 1125991174495322120)) (node (lf 1564849) (lf 2023543) (lf 9298239977124063477814) (lf 1107963581577969678)) (node (lf 999913480378728590) (lf 3350935) (lf 78073982730248) (lf 115454224400420))))))
set_option maxRecDepth 524288 in
private def p15660 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x175419f85d2870b0f741c28383070214ca1c2c3f107ea0f742b683850aa5133604380268913128424444cb85d61412262c47905a111c623882d0898717cc28782f10b6d0eee1f9856d0aca0eb42b343b587760ed402244c1810e01d225cc1170d3912d60e8865080270cf425a8013099d0d061a383410be90c662e385c50632147a254c53b0b4e0cfc2d2441f855e0faa1eec537111615421dbc20b053e0b3a14dc0ef01b1056617283b6808b0fcc1f883f50bee17d417685810a2d0106020804509e90346124804e808b0b2c16180d08083011402e836105960b1c0c981890082038c18a803d036e17d41fa83f102b212e201ec3f507e600fc01e837682b317d41fa83f307e20fb4049829b02b216fa14dc5f507ea0fc426682eb0989056614d815907ba01e4254846d083d0fe6181889e87631a641bec0370d7d071616582c700c306dc0d540458312060c030815300c217d428c835509ea01140e283f707e60b4c16c82e9065e0df2022c35507ea0fcc45f804486fb0d3434141c585960b0c03380d18956079a033c8bf00c7034416f4061858606240ca808107e222f4458837d05ba035c06d84f5038a018c03084cb0986019c26041c585960b0c0ca8445038a078a031c65f0c8a0ec42fa83f507e60fc4168846f07f2109c04e80b905da13542fb83b50bdd018603184d100c2166a1bec2c305960df4186831309dd0df645e88b10326060c06b80d9117e0b7c17480f3038a0b0c16581e306f922fe0c9818905c2038a45ec3f307e20d5418883ca91630b2c16182bf05220c4c06b837d11620b0c15f888d051d071616582c303f207140e5830b03cd22ee1ab887891730fcc1f888b88b3f0fdc1f982e1065d13be0f284f489570fdc1f982e1095513562fa83f507e2167c17684ee80c7018c02f84d486fb064c0c4837d01c522e618483ce80830fd41f9804100860dda45bc1890326038a458c2e103cd17d61f883f507ee17d40c9818f114203342dc469586ae0dca255c30d065d108e255842288070adc23384030846021224bc4a1092d182e1fa83f10c151a4e1fa83f1031e060c093835305ca182e1268392808b0dd402283728b9f00dc35145118d261b1c0c78183116113d627c837d0326063c06682cb058e06dc1fa83f307e2144427a83170b7f16fc2fb44f585960b1c0db83f507e21a9430581b509ea16f225fc6a903a21aca25cc4bf05d612e22dfc2eb0b7d16e628883f105d613d617684f48a230fdc1fa83f10bea144417885b88b9b1a5401b86ba8b0706742c1809e89f30fc41fa85cf07ee17340c9818f05da033427c48b5859606540c98030916700dc34048b18d06049c457c1170ad9223e168888f03790df617084a6866f06742c1809c86670cdc16a833286ef0df416b8376915b064c0c780c491570b2c16181e6915309bc35648a785a211bc1fc8427014122962298431014122361ab888c914710cc0554583885e114623284508b03064c0c780cc8adb0fc41fb858107ea160c175856d11430b2c16381b6913f0674224c2d10892227624f846e913706240c1851902a5226635c80370d25225e0438070880b127c202461b849206c2253c3f707e60c34196446b87e20acc167444583060afc046443f86aa0b7a1ccc61b0c3a065a1a4c34d06910e561ca82db07311006200846b056d05e60bc843f094e1112332c6670cca065a19ac3090669184e30a8613032d19de33b8679032d22261ac82de90f70c4416f45f182ba044221ac2d1086a02a221bc437082f126420b45df8626072a20ec4a70839168624c84a288c712ac2314485893e12122ccc3f707e60fc42ef833f0bb50ef61658195032600ba1d8c3f307e20ec41d983b9077a17c21dbc35b10f50ec61f983f1076e166c1d885a0876f0edc1d585988bcf02a404f8433912a10ca21dc3f707ea179a1ffc3ff0875105625084148afb0fdc1fa82ef05e215f22f3c2ef05e2179a43ec88905a1116624c84588a330fcc1f883110a320f241ae86598cb221ce32b868d80661a4232cc0370c4d193e346826b0c9d10c61ff84308c3300d432245198c3214643488627806a193a30cc5190a41117e232845e88bb123422e457187ee0fd41f885830afa0cf42b8456f867a15ba2c8c2d1086b10d425084708b1f0fd41f9858f06ca1642290c03710e5147607380ac8a330d7428c80a30306063c43d812710f9146618883f30506099c1fb82d30a321a34182851d0d260cb40e688908a3b099c34683050c320754448451986220d7414182670cb20b4c0c78189111a044428e85190a36224a28ec3150312064c07182c3059607941fb86b10ce6189c06e81d5069a148228dc1d503a2187228cc3150312064c07182c3059607941fb83f30cd2187c06e810d0a32146c18b851c8cb319640198652912b127c213465985a60fdc1f983051122073419680330cb1103624f840c91270c04448c3fd037d223e43b8458911b0fd41f9823506e510f6246843c91170e1c2ab488988ee116c0e0488783a206fc440c8810339116e232845a910b07440df43fd88b60b441fe84768a1b0fdc1fa83f10a2a143419f84e0910706fc0d0888188aa21fe24f844890f70fd41f8887a90fb0924111803f00a121ee125839287f70fec239c47305a121e6124822686370c6c18e85ec90ef12642394875894210d2439c0330cad) (q (ReplayFast.packedGroup 6 0x171e0ae80f7032d16fe3118621032d16e632b8655032d16de0ea81d10e6116c608980aa8b5f11440ce4509836a14222d6c1b3047206ba2d2c1d10b4905c61e883cb02e2107a2d5c2490445169e23982d108b211440df8267044a08a40d0448d83d212322d2c5710b370b440f484510919166614382248b2f07a430d4595849206ba2bec233044912660d98498890b1214237457b84e609fc167457986ba089a10bc47305a21164228821686ef042c1bb4577806e1d7a2bac34d05ed0f3e0d881af03d206cc22343cd879e0b741e6444181760272212c085084a11022b8c1d1111d15be01b88128adb043405042178342085c0df4553873e0db20a7c087004105260a4814e894307a4447414f829e065a24fc02b001d126604881ac8927030404e4491817202ca246c1ad03660672236c1b308cb07a40d64447910206f2221c471092e0e321f7c0350f4d02460f481bc80cf0044033407b812201ea03cc09100f10e861f783a08843111c210442588da1092205c443081510462328410881311942044487891a124a23ec499090d103e24c840e88f7128423e44078942101a23bc49f092111a624f847a85a311dc16842b788d20ada233c467056d023e1f28303069502160478084883f0fc420f454f8022182a2a6c1350be1151e1a085988063026c018402d813600b2017c09b005d020604b808086a30fdc1a8434f87ee0d3a1d3c3f5074d0fae1f883ea874b0fd41d243a387ea0e8a046c09501190fa61f883e887c70fcc1f14545806e1f8a29ec0870045145605e80aa89170b4443b848a8a1307440ce4503860a0bf435744ff824e0ee227ec0e301a913ce1dd809c88df11bc168434386860ce42fa444581de009a213c1cb00da009a20dc3c904ce21f220cc0ef016d07160e2851887bb054406c43bd81ce145a1d8c22b033d07161f983f102a2109c1e741a78c3219c20d2c4430835004e23284188023064c0c7801105d20312008c2e9038a00440c9818301e6004a0cac39f0719004e1d881c500220b641fb83f507e206540d382e50d0e039c21d81a505da07b435983fb077a111400983dc89db02fc05541a7834e13b41bf818f0306049a276c3b104920e121fdc28503950e1e1b1854c8353012402341a786fe0b6406c81c5002206540c78183024e13b41a081a909aa0fec0a881a7088a014a0d4c1a5070e06a2276c0e7038913861f983f105060f2224dc48d0935129624684a4895300fc02742ed87ee0fd426d854705da15121eec5f50aae0bb427143b185d2064c0c780c505b2071400882e90306064c07980d909c20b940c182e9031e049c25481c50022064c07983dd047213541d844d9806e1a6226ac3f507e20d0407386870d120f942fa85dd05da13fa267c6870d0219fc344826907ca142a254c2e90326063c0d280c5038a00441748183032603cc1ee82e5070e039c21d4387831e060c34384d1070e049c2724427851214621eec2e90326063c06283dd038a00441748183032603cc21381a7068210ea213c3dd038a00441748183032603cc1fb83f1068213621eec2e90326063c06281c500220ba40c1819301e606a41ee81a707f712a41fb83f507f613420d4c1a50352109a1fdc4d507f6133a21dc3f508750fee19f83fa89ab0fdc1fa84d487630e141d844e987061b3a273c289079113860a8889b0a7913662a7833d0aa510ee27e851509c20bac26c442787ea10ec21344cb83a2224a21dc3f50a0610ec26541c585d20712213c5030b5a0bb427943bb85a2227421341c585b60b641f983f109d20b9416d82c3057e063c0c1812709f60eec1248227038a06ac0fc83b9052107160d281c4877722b417282d905860afc1dd81f903960a3c27383b105ca060c0c7812707ee0f94344869d022e13942b881a7070215bc2ba43bb915a0b941d883bb09ce0f9427a44e785ca060c0c7812709a2069c1dc43bb85860afc14582e507ea06240c1815307761b3c34c865d0ad615a40a0859705da13b21ddc1890306054c16182bf05160b940c7812707761a2432f86c30d6a1a74135811709cd0eee1728183031e049c2b583bb0a12142a2b5c56b1152195a2b5c26d04d2194a273c3f707ea15e42bb82ed09cd142e1fa83f10bea17bc176850a8a130fdc1fa8387070617942f58509034e0bbc2d843bb87e615b41dd83af0af515a61fb83f30bea17b41d7859489d30f2c0a8851909d1159e067832e8a1f134428784e489530fdc1f884a88acb126424543c186060f941e0455190ea112a2a1c31709f1128e22481a087f70bc42ec43c187820fec251447988f20c0c168453f916619ea283c3f707ea16bc2f582f10a0d14f6290867a89fb0fdc1fa84fc8a7702f404e45338bba151c19f85d887bb0fdc1f883dd0a8513ee27d86428a070fdc28145178c7a00dc31944c387ee0fd41f984c28a1f0fdc1f980a5067e143c1d685068a07140c21d85aa89a30fd41f885f50b72134417785bc8a2b0bb4177853e89fb155426f82f10a7913ee0c1818f024e18c4320863307ca22ba1dcc08700a50ece1d983b9008911d623a82d089cb0fdc1fa84e50afa15a4176856a89eb1a74278c0370d8513a632380330cf513961fb83f509d213ac17584e489df164405544d589f613f417584f089a30fd41f885b90a290e161fa83f10709133e1fb83f50a8e1514175853a87bb) (ReplayFast.packedGroup 6 0x72406181a70cea05642e88670834f099c06c813f034e0f0433c41a787ba0a0c0d340c385da0c2c01e801105be035419481c703f2036403383f507e2064c0c78183018618fc19d83930d960d0c31e81268687004405b838501ce1a1219dc2490b99030e0c982cb05da0c2c01e801105be035419481c703f200bc16382c3057e030c2f7833b0c390cfe07380a886770fdc16582c70326063c06681b70c0a134421d80c100560cfc25840c3807a0cec1a182c7007a0bb4185801105be0b2c0db818f0326033406a8329039202cc0d786030436030a1a1c2290b550cee176830b007a004416f80d50652072406c8067058e0b0c11b833a8187064c0c780c30686137219dc26701aa036c0088387045610f421780a1021611e41688345067617d223cc3f507e614a21c3c0d501b600441c3809d017202f40598680887b117c228822b06ca16b40cf438788620e1c23c86c2870f0f74439436584560862176c2ed031e064c008863c85db0bb41a0803d061a004416f8193031e031417083f707e60b2c16382c3057e078c19980db087a07fc1c38547099e0d9407385190c8618e42f7862d0c220a4413781d30b810d9633f86610d0a0c141b288a6899f0f742a784d509f510f61a0801107ea0fc40c78183087a0e4c27f801109be06bc0d984cf0a3219f433f830509c611ba267c01107e20fd41c982c3057e1364148822705860afc14884df0326063c06284cf09cb11bc44a853a887b0d040c9818f018a0fcc1f882cb05860afc4508031004210f4126804b0492137c146860307921434267850f09a213a4272443d83260b2c018814e85db00f4186801105be0b841658193087a035406d82ed03d200c401242ed8326063c062801107ea0fc421d82ed0366068c1c984df0a021acc33f86b1073e02f428645018a022254271853b0cf91406182846e89c7225443f809d033a02f40e9861689bf064c0c78189030619943348613060a136e0e9888e887b064c0c780c505960afc0ff843d0cd218bc0f682ec887b10f417680bd0cfe07b4318443d87ee0fc427184df067a136a213c449033d0e1e2aa83f707ea0fc429941c5873e0f940d4c38b0213126c23a403d802206a405980b9016e044c1c3803d07ee0fcc16b82dd065e036c33380d9013a04fc216868b087a043408441a9835200f41fb83f305ae0b7419682cb058e0b0c15f8189030619f407381e30bde07140fc80d9084e054a26cc30506061ad21c3c387007a0d5c2804387807a1a9a0d4c03d035214b435483e50d560d7428041a9802206a4059803d07ee0fcc16b82dd065e0fd41f880450aae0e1c02086a6870f0d841b2854d0a5506a601e83f507e20b1c16181a9008a155c26c815906a60e1a26cc03d0d5206a401e84d8870f1a9c11b838689b319f40c78183024e22bc34541a9807a0fdc1fa83f3058e0b0c0c7818309b20d541ae8359024e19f434586a9046e1a9c08b81a90a6e0d8c29c44d9807a063c0c184d9024e14b60ac85018b9e1a2a26cc3f707ea140426c85370a6a0cf429781a305d614b2280c03d07ea0fc41c283950d511366126824909b212e634484b90d9d136632083bd87ca13621a1c2cb058e064c0c780c3036e0fdc1fa84d1067e178428082f10b5106a62b9833f0a61020612681b0807b06a416b83f307ee0b741968637007a07341fa83f1010215241de853f072a10ec0d981a305da0d0c44f453f80220d7c28bc8a10b290ef600880b705ba03641ac81c5078e1a1c2ef8385034610ea040c011031e060c1de8359010202cc09343bd822618dc16b83f307ee0b74196832f007a036c0e68011031e060c2ae81b1035e07e40d983bd0166049c0ac85170a7e14742d78438877b004430a41a985ae0fcc1fb82dd065a18dc01e832f01b6073400883bd0a9606a42a486158aba06bc05c81b3033a1134229840f0862027430a862f093e18022aec39104920d7a0d4c3bd00220d642ae80b701030b0c163803d06ba08dc16b83f307ee0b74196832f0a9a02e406d81cd0022062406c8151010219140d981a9035d191632a864510e5195619b86728c8b08ac0cd8453086202742e8c0370cc515760c78183024e15222a5c1f9116a00921dec3410c6e00f416e801101660ef41ae83590a96071416182c7046e0fd434386850d0218c41cf822b03f217422a5c2c3058e08dc1fa818f0312039c33d86610d0e1a14340811107f704341cf822b0ab90ef600880b30c6e00f41fd854b03f205641de853e8a97004416582c7036e06b21fdc2dd06be0fd41f8818f0312060c08880d902a60fec0fc84fb01ce19ec33086890d0e1a14086839f07ca158a2a4c011016e22b2294c5490a960d9429446418d7e0f94361463787ee0fcc16b82dd065a18d616582c303c500f6020835505ba064c06c83530022063c01e86350c6e18f606680b28c6f0b2c1638193031e1a4c06181b709c918d60c1818902a6004416582c70326063c08980b7019a01340db808700da10ec27d833f01ce130c28383ad0d1118ce451809c8c4711c423d82f88c430eb443e455586820fdc1fa83f10aaa0cf42ab4603818202f4301460d81821832305c30b038d17de14e8290803f071c00f85f182e60232242c34d090a0c822f7c6350c6e0b3a2ccc35d0b31179607d80308bbb00cc42045d98eb200d43bc45d5822e02aa2e9c2870af1))) (q (ReplayFast.packedGroup 6 0x1b1a031c03b00c601ee35a81d10d55018e008807b03a221ec1aa835900c61a9a03dc01110f60d541ac86b100c70e7c25f403b807a0fdc1fa83f305960b0c15f83a903c617d41b482ff07120eb41eb803b00c607842e2828b00f6224434a86b080f70fdc16582c3007a0784237887f057e171414585f500220fd41f88229043a086c1c985c3070206843544063807a0fdc1fa82cb058607942e4403b86d20e241eb81e30bea0eb41d783a907ee0fd418e803b0bd6167429382c3057e0a2c008806307ee0fd410e83570126178201dc38903c617d41d683a905860afc0c481830076017414881530ad100ee0f1838906d20bfc2fa803b055201ec2fa86210d3d01ee094836880770da41c480850256094c10183d907da0adc01d841d00f504ae2fc81d10bf5021625a865280f70ea40f183690bea0e241d683d907b602141eb807b025306d40e8860680f70b0c15f828b0bea00441fb83f507e60fc434f86a703aa0d5c1b9807b04360e4c2638381097d02161fb84c900f607640ea869e80770da41c483d904a60fb41018467084610041eb81e30bea0eb41d483f705860afc01d8129051615a403484bf09a60f9c04241298712078c2fa83ad07ee04a4034806b09a60594042412986d20e241eb81e30bea0eb41d783a907ee0fd41f98569097e0e042c9821f04360dcc2c6809383321a9a01dc49d07520b0c15f837f074204ac094803b02b20a2a01dc3f7097600ec2af404987ee0fcc16183a9057e0a2c2f682990ad601742fa82a507ea17cc1f684bf07ce0e0c1c0857f0bd2012402584bd09ae024c201438983c606cc2c084c286d300f40f185f507ca1b1c0ac889883c7078c0d982eb069a0c1c01e8011035e08e4238849706760934363433b87ca0e22061c01108c9019e23b846e807b030c033803d03c71a7c0da8606807b0c1401e80c30326063c0c481830cca06d4300403d8596078c03382bf03fe00f407780e50676131433e83ff07090cee01e82cb03c6019c15f81ff01de030c0c9818f018a0da40d984d1061a07a42398459037a07040e681d3075a0cec3154385817a02a21b4c1b307ea0fcc26182ef05d6144a0f1c0c3036600440d640c380ce0fdc1f982cb0586030c18681e3065a0bb616b854e84370b0c15f821b0515030e17680c2833711240cd4365817a02741a5c43301510d0e1ff84828187030c1a583430d990d2e03382cb05860b840f184a6868719e4367839f06c20fd40c9818f0312060c34e8111021a0d0c34484b9018a049c05e84ea86870fd41fb856107e2158c033803d05960afc07781ff067a156a199c2e105bd0bb6184806705960b0c0f1833a818722841768067007a0fdc1fa83f307e2030c34f86b3073e16ec2de83af0756161c16880cf08a20d0c19940c385da0fd41f8834b01861aa21a5c30705da0d8401e83f707ea0fcc1f8818f03120d2c1cf85bb0b7a0b441d784510b0e033c1998111039a15641b4819a86970b44228819d03a618a2176c06705da1ac41838673098a11bc218887f0d4e0fdc1f9819d039a18341c3833285db0b841d48067007a00441f983f105860afc18684ab05be033c1ab828b06960ed4176434b87e60fc42c285b5075e16ca176c58b075a1622061c39f07ca16f2033c36506160bb435583030cce0fdc1f984c50862019c16b832f01b6124c302406786ca0bb4355830300ce00f4072834b07ca030a1a5c471092e1224008834b03d206c411c80c3073e0e221bec35d09c10bb61b2830b05da0a241418651006a1a8a1b2c30b00ce0044267837d035a06c40e385df036608e40e68267033a113c228845d06ca0b4426c828910e50df616182c700ce0d84267823706fa0c2c01e801107f6036c19480cf06760724133838509b208ac21e842f07660c0c33c438580220b44237843d112a0e121d9c0a10b1e0ecc26a43fb861600f416182c700ce0d84267823706fa0b5c1fb83f3066607340e182ed03d203942a784dd0aca063c1b08189022211e421d83f50d861b3c1fd869c8877023c181843b0d7d13762268473034208ac26cc3030d85133e008851688f319d4047867887f30c0c168437d80ce0df41fb83f306160cbc06d832d039a00441fc8479033a06840d9822b035a1b0c0e182ec88f311e4033830b07e60fdc19681cd065e036c1be83f908a610c4050810d09aa133c34844d58926183a267c30b05da0a24313447980ce0c2c1f983f7065a073419780db06fa06240c983f9031e060c338867705da0a2430c43f986060fe221dc22b09450fe6168846f08a222540d0822b070b19c42b6869086fb0fdc1f9830b065e036c19681cd00ce004416f835d049206bc0d983f90cf21a7408688a50339069e0d8821f0bbd019e03381a7007a0e1418181e901ca11cc2b2808f06fa1b2a1c2c067034e0c0c3538011070a182a1c3c0db01390e160e681ad0366227a1bec1590b99069e02083e5034d0d1616582c3057e064c0e5828f010e00c401141a7868a0d4c34c835706f9019e18581a70b3e019c1a2835709e90d1618582e100220b7a033c3f307e20d5403383ca834f069c3664343839a06720d3c30b05da0cec0e181a6867700f41fb83f307e20ccc19680cf05ae0f2a176c03d07ee0fcc1f883c911720b5c2b341a78bbe0a24141865b006a1aea061c54f0d5100f6176830b007a004416f80d50652) (q (ReplayFast.packedGroup 6 0x96615183e2846b0ba40d6421d84aa069e158804483470a0c0e4419b806203ec06a419784b20e920c9c24b06b6088a0c7c0bf05f20d0c055418984ca0e9a0c1c0d502d2035a0b2c29f05420892008c0110b8d0566008857a829300440a4408580220eda022c011059d01060088196807b0d441a780fd0077037c06a401f8022035405980b701be04bc0cb401180760044187837d0326063c0c48183003e00f434685b8807b00dc313801f802200ec1f983f1051205441e640118076007c16e8011007a07e40d38344807b007c16e81930306010407980d5007a0212020c04100220b2c1638045018b06dc0d74045803e063c00881930722033405a40418076007c16e803d0312060c06280d702a601041af88ab01850106020819b0c820ef402240c5807a22da042c18901c5007e01d801f0022018e18982de809307e40e5404580760c4c02281cd038e07a40e4803d0d920bf40c4818308e615941a480e501b21a740a9828509e1011601e86c900760c4c1a6801f00220b7c1fb83f505960b0c27a815906ae1b3c366839f03ce172201dc63502ca01140628165008a00ec0318048807700ec0228165036601263558085043a0122031c01f00c5059631a8165007a064c0c480e303460c4406b869102a214820d1c085003e004443d831101ae05441e381a30a42193a10fc56508fd00ee00f83f50076168a048c09108e1059600f816484370d6443d41e58622054406b4085803e011401e80850d91075e134889083470fdc1f981a30a3e149418b85228347036c1fb83f3063608d20cdc01f111901160eb8159007a0114363804905960b0c1f281e5034613e2022c1d702b2007c01d8049060e0fd41f9804504361aa436581d106ae066c1b941e1817e02a2022c3d7008a075c0ac8049060e0d341f2847308fa12fc18f41d780920c1c0eb8049034622420ebc03d05960b0c0f2804907ee0fcc0c9818f0312060c13486b90b7e075427c83ad069a172a024c69f0cd2007c01d803d0d5e0bf41fa83f3043e1ac402482d108a206740cf831d04520ddc4534049843e1ac416582c3007a0784357834d003e00ec17e83f707e6172c0eb842707e60fd41fb85f305960b0c01e81e10b961abc00f822904a20dcc1ab835306aa012435a421f807a1abc1a6801f00760bf41b082d108de1144234819f05e60d8c10f42a585fa122c1a4429986220f72129c24d024d08d61fb83f3063106ee180888e8347064c0c781890306068c0ea839903a2068e01e86a503a6189200fc581003d024e06e84f280f70eec04f401f81260d3403d825305ae00441fb83f507e60fc42ed801f03460e4a00fc2cb003e0fcc1fb807b04a6176c1fa85f3008a024c01e82c303c2172c25f83810bd2068e0d184c280f7024c1a6807b046a007c01e8253053101ee2fa82350596007c161803d03c2094c049850307ee0fd4152807b007a007c28183e5075a12fc0dd42a58586007c15f815905160b5c00883f107ea0e4c2fa82cb007a078428183f7054a0eb403dc6ab00f6172427b844905e20672152c3f70bae068c28342998a060fc41f982d705aa106a129c01f007a0fdc1f982cb0586078414c84f904a60cf42e54299846a146c049425381260b2c00f82c3007a0784129823503da0d040f4850300220fdc0c9818f0312060c27b8541035a06cc14c889f0cc90a6616582c3058e0afc05e8449033a17bc077867c84a70cf42a14235803e19a4049823501ba187a11ac01f0cd200f4281801f098a10c424986068253122c0474093807a024c364803d003e140c11a8472812700f417686c7003e1abc16b82c3057e0ea41f2812904a6024c145850a812700f417686c7003e0f9401e80110a22186c04980b284a700f41338269044e1ae211ac459007a007c357850305ae0b5400883f307e20b0c15f83c90796099c0a8828d0b2e0702084c1090675087e358869f07ee0fd41f982c7058617cc1cf86b302b21ab411b822b0bc506ee1fe81ba833708a40cd421d833a114418082d084070bbc04e401f843a036c00f820305fa0b541a6821f08e611f42d0831f039a035c0e4813f04ce0efa10fc01f04060d342fa83e5043a036c17e82d500220c7417686a908e611bc2b2887f033a03540d980e5035a07a41a4421d85ae153c00f8203034208741f286a903b218a210ec5f5062e011210dc3e5069a17d20d0c2fd0909007e00f8659003e068427a4203807a007c44c41e38b2214720d0c2d705aa0fcc1f884e68333004c00d40c3850a072200fc0110c36092400f40a5846a088a00fc2d7044e070c142822305aa00f415f8193031212a400f84fc812311ec2ba403b807600f405286c90d6a0c0406280c308e6116404880110c35031601e807b0d91030e01d84f5014b029406282fd02ca018c0d980c307ee0fd41a6801105860afc188847308e2159423d834905ea039405c83dd0166146414686470d0209ac2f540a5818a0bf403181b300220d3406181af047221ec1ac847308e21acc2b2847b092e0d2417a838d01ca02e405280b30cfd0596008812b86ba21ea094c249007a2262062c03d010b004443d835d1131018e01d8063007a004404240638252064c0c780c505e20bac01e83f705960b0c0f0806309ed04a60d98011035a064c0c7863d01270b2c15f80ef03fd0216364887b007a0d541ac86c5073e) (ReplayFast.packedGroup 6 0x174022404180ba01020c3c05d05a606c41568207044608f41d7413b85a6049405a839702760dc412e83a6830309a40df40d185c20cd204dc1e9084502661ac8396812f0b9421e409581ce04a2038c0bb013d017602e8097012a0264068868f009e013411c824d02261a5c01a864b00e20a2410e869a80bb025c02e864b01a20a2a02ec09b05820b1402e80d10519026e04b80710c96034422b409781a2026a038c095012e01c2088c019086e02a2071c3090579026e01b80950132026c089804c8137094c24480950132013c11c81110d7a063404d8095030e06440c085bf0c120a8c31d802b01c60a5424c40e3830206340c381910b7e19b4350809b059a0b1435b80e303ce076406e84b2893308743604489812a0264126804e88d70e7c0c7428b8582025404b82c500e201bc0a8828a88af00d4347438383a6220a0b8c30902e100c6081803082df05bc02842918176179a122c245044d070e14f81c305210a4e18980d4851f0a3c149437588ae1224047415f82be01ba147c28f053e0cca12ac38301c5072e16d82d90392089411382a104aa069a0b9c1d3037d04ce102846b039504b6096813306e903de07b8172892307e41ee43a586220e9221dc1b9087505961878164875b0b941d6442381ca00620b9c07502e603ca14ac35506120b8414a42a98552108a245c3df079112162a882b8887f0b8421f4483836a030418b448189260024002429b85520a6a15fc1f9057d11fe0fc81b0866b0f7c19a43f5861e0fd21eec30f07b90ef6182878c86a70bfc1de42ed86a60bb223ec42f0872068a23cc3ff034511de181881c874b0e9414c432d87be0cb21f5c3031011038618680e1028a035a1cec30b073905de0bb83ea86ff0d5443d421d86060dfa0b5c3df02d608721bdc3df06f5119608b851c88bb074c39a444f860620e221ec30d05790b264018307102108de181887082230b241628237022110ee18283030fa90e760f881f7008a077c13c81c886f3042c1ce83788867077c13c839286cb036c0728364870f0e1c06942bf835a0afc0d8437f88ea126c1bf434b861e222215fc34b03f20afc19e442583d2020206cc31101b104d609a801082d70f240b583ea884703bc0cd419786f60dcc09b8196883f06cc0d5441d85ae0b4c12683968407076406e820288370c0c437434985fa0d2220cc3050989104e0e8830107f50fce1f9877c881703c42ba4403848e06c2200c1fd03ea01121fdc45108b612640ce43f7860a07b443e43f5851207220d1c0bd03450fce170877a822302640c38097031a044402343a586760a241d243ed86960fb21f8c1f906960c7a042c1cb038e070c11a808507210fb619e81f9046a0afc1c843e984d60c0444243e790c20b8443143e385ae0b540f2815105320a241bb816107a1057e0af80d687bb0a240e5439d873a0be2158c0bd05aa10bc21c81a3813a068c1c2429b85aa0b4c077841906d20ac414d438981de0e22097c0b3016e04bc06643db817e1f8a1d0c0c107410cde0da80c1066d080e168847308de114423e889504060672190c0bd01821bf2101c20306410f6615685f687a706cc0f48234879b112415c43c7881210ba1dec3d7077d0c8e050832308fa10aa03dc0bd00f508f616b82d304790ede21880e50922027a11ec23d0686088a0d3c1cb040a069a175c11b05d602d21dac17507d10ece228838b860a0b4218dc39f07ca0e2a161c29d0542072211fc2c30edd08c611f823104450a0e05d84410152068e06d831a82cb0a0c0d1816503950ebe14e8044875b09340d743ab848e088a1d2c15107a50e8604f836705f10e6607283848307060c0a942c3806e1da215fc0850395007e186801e82130c0c084409185fa024212bc3010ae1066e15f8256816303b405841018202066a064c2c304ad031e064818b018d0b1e18882c683470c3c0d14393862607221c8c2e90361062617481ae827b04f40c4438d8626036215cc1b5033d0a5617482de85270a5415c829287130b9c09280b685db0b9c16f416387a20f341ac82ec8287058c212814282530c0c0944383861a03621c0c35b048e089a1bfc3e5071d0df61a1804486ef03dc07140c5840e03121b4c0ef01650cce18981c6820304040184207835e081c0d842bd86a60cca102c1c9040a072a10ec30906aa0f7c1e840f188f610a2075c0f101d60102030c2bb057a01820b2c20506ba05941ae8579043a08921b1c2fd08dd0d7e118823f04410d461aa831107be0f441e58175083d0d3e06e809c84a7063404a818101320134129804e869b0c0c21a434b813602540fc8022868b02ec1a5844081a3025404c80d0868304c405a401d8412007209ac135025a02d2065c1b5073e067c1a082f8815f04bc07c80af01950d0e12d8255035d0d062288480867b07e40e34121824202da017c2090061007607d801d005d0cee0ba82ec863f0c4c0e385df035a06c4042c2ab01090c760e9819c8637039406a4319836a067218bc02b00090bd6126805085e7102c22942ef880a104a176c2b307d50bae09c804c84af0ba405b415b81b2056c06a408584ae0212167c1ed03810b2e18682de858f03840a380d685870c4c15fc2e901b202cc158c0d502ce04bc15842b78626035a158c0ff02b60102058c0b301620b640b380d88553026c04a82a381de0082040c2e50101)))) (q (q (ReplayFast.packedGroup 6 0x1f5c3ee80d10fb1001606081b5080e21d424180050eb600a40fc83ed004a0e643d64059806e00cc02c809b08de21fc083819c813700dc01983050f9d00c601881ae80b300cc01b87cf03a61c8a018c04f00b206da004c0210062009a003c0390136001c004803700661f643d0810d0f42041406086ec820b0414083c1b50dd904163d0809f085e1144214840705aa0b4c0ce86ed000a1c8c0e9802b0f9e0afc3ad40f1820a027a04dc033006e001c01c87c4808702f408b8042808f06d402340858182027a034c1b50182027c07882f8808f045c23540439146027a003c039000d005e2cc828702a2010c0394007802e002401b80470136001c08688690ea2074c389833701b607940838870800f00dc00b809b010a001c034810b08621062085c2d505a6027c05080b90176036c085873280d3074c034410b816a046c06b80d5029605140114107860e041a042c007002e00dc36a81d307160b5c16a82d308a20fec0ce8301060e06cc3888717035a0eb40f2829902a20cec19383ca800f026c0238017001200dc434874b0e1a06d40608069013e02142148495080e120c003878900aa021c145804d04720934089819510d5041e16980af8b36223a04dc047002e00dc40182d3060a11bc43f872b03a61234447406d849a0494028813d072d017e17e841a808f005c0048037008e0b8c02f806d05a60c0c2378471112a125c04f80b901820c8405a871304c2044c18d871480db0b54169806d07ea1c5c15f80c10f261d5404f83c7090501b60e6832900d2079438b4069836a03042c1405f802e002417182d505a600dc15f86f50ec21cac015805f060620441fa832903c9017e0da82d505a611bc262840510fe0694002819d017202fc0e687e9038e026c0594047801200dc02f806d08a20b440238237021a0c0c408404780120b8c08582d705aa0b4c14483f503be0c941e883c9026601641218343009e01a4023405f801200dc02f406d802e002416a8037036a0ae40ce81cd03920fd4133806d101a1d44042823708dd02160608405112a1202036c1b5020a041c01b810d06ce20440c787e904c20f04407405f8dea0434389401780da00e416b82d505a600dc00b83e70ffe043438580c1013e10a444a887508de0afc3c2833f06062084432808504c20e9200bc039006e1ffc01c8009006e218c086870b002e208405d809f0852225443a846f01520bfc072829910c9005e01c803700da1c2c0048863021a0c543a480dd014210bc208805f10ca0bfc00b405f8e921c2c16a828907ea08140e681e7093e01fc44b8784802f00dc0048863021a0374050842d090e10ac2d0842f082210a420a82d507ae0c8c1b7836b039a076c128829b0392071c116878504ce07a4230802b06a61084006801702aa017a036c03900da00dc42e407986720bda036c039001200dc43187ff021a0c142378895013e0304385406b85ae092c09d819280a7010c44b4039849201e2011c0e90081002e033836c8013002c12480088017002c170803700661f5c3a7880b06c20f9c16a82d30046219c15f878f0e22120c203847107c6106a011c1d3071611440ce81b50e21002e01b80230e92002c3954023806e008c3ff870b01ba0ac2011c03703b2008c06e86f5036a01aa011c1d9034100260c380af00a600cc01b80a5001201b43ff83a70dea0d8c0ce844d081e1cac24f800f0ec200a4043828b0072008c02c82ad04f207cc022436383b21caa036c18700a600cc01b80a5001201b438582b1892622541b1406d814a061c01980370012014c1d3806d0182102c249406d806e01b436a40af80a600cc01b80a5030e00243e287a10e46076419b86ec80a7061c0198037014a002402987ff0dea1cac0da806d83b201ae0ce887f06c5014e0198037014a061c00480dd0e92061c0198037014a0024005c6d5018206d4048400985c20d841f3880b0fae0ebc06d836107ce0b8438881b51016030416a874f056e0354004819d0896114420382b1090620cc14d878e801307340058009038e072400e806d00d612b40578052875f1c440da80c1092610a42038005000e0154145878f00561d3a0c3c0a505c200dc1d78867060a02941708037075e219c1b083e70e9e074c0c343af814a00dc17e83af0ffe21741da80dd0e910ed601b84e510421d240ea82d108b606f40f48390875f029401b83af03a207643a543af913e0e9e16981b3035d00e61458039112d061e16983ce80f30b5c0c3822680bf017c03c439d855a07fa1cac377053102961ab80a486fb07f4030437584920882150c2a1041601121b8c037006a1ee219ac037006a1efa18fc31307ba0a240a881628063082401842c38396081412481f704420b0c10e42cd81820f6a0b7c56f104102360b7808c80df021c03742c5855a0182160c2e90722081c1568044851b06c416d82228517021c0274261824a093404c415f828a057a0f1c30303c502661728189016e031415d826101320ed41ca41c1860607b41ba81c084bb088c1ec822684a709a443e423d806e1eda09ac0bf0195017602e81348267017409941a780ba069a0e5c05d0395087602e837c837f01741ce408580ba02120cdc05d0801059602e816481d70174075419180ba0c7a064c05d0191063602e819a803f017400f401180ba00420acc05d02b1052602e8148808b) (q (ReplayFast.packedGroup 6 0xaa2005c2e7007a049402181150f9a0c1c3db81450492186c1ab81e90f9221f41cf810d04ce06dc005401f861a03bc090815b003d045609282e7087600f4127809680f7116c127807a80871e7402187a481c709cc2be40978492186c2ca8207073a06cc16a407b8eb2041c3904043849e1d5c1fc845b020e1c7201ec043007a0b0403d87ac80e30eec0424043807a01c40218125059610940d24071808600f409280710f3a1f143e6835b060e02f427781130326092c113829d073501c6021812500e20bdc07187d705a2114428486ec80e3010c01e812501c61e843ee8307012e1f6403887ba81c700f403dc35b0289010e021823d00f6010c0bd812506220ad4180847108de21d444a81a280f700f4021812501c60cd4182822b04a6109a021c043025501c6086807a808700f41ac8144807b00f402181250f521f2c3e683070f3a1edc08b82af0dd500f601e8071059d043e13484ca80e300f416082a7008600f409282cb060e09a4168845b02e609ac1ff846f0da22254136807081eb074c1fd407181760abc03884410baa10d408a811902ae043c07a864d0c9205e2165c0370f850a9e0bd803d8086049401e87e10f461ecc183809b0f8100f60218125007a1ed43d68799060e09ac15387af08621e643d382cb06ae1ec404286e68597001c165403d808604ac01e82ee85ef0c1c18087de85af0b84165403d824a10ec16b803c85df04943d2826b07fe1e6c16fc0f10dc90b5e08b861b03d2136c39042d5884e08a41ba413b849204ea101c1d30b4d04ae00287ba81a30b043d6406386020ad2021c043059e0b0411e812502f6018c01b87bd0602080c390406381a200dc3df822b026a1ba2021c04305ce1f6a021c0430f8a0d740314043824a0b5409580430f5e0c04153c2030e3d010e092831100860b7c1bf80390f761f5c08b8301007904ae3d082a702550b5618482d705aa1eb216bc0d105ae0c2416f804380861eec173c03902550b7e16a87d885af0c243d082d586ba00e416f42cf806e1f02160c0370f4d0ad601b87bc855f02ec27742658456032a126c4c508de109c218846904520de404f40d9877603620ecc42f069d06be172824d05ea03141328396824b0dc40d7406b85ce0d6c0c9812500d607641cd82df055e0f142fb42b1800e0b7a123c48509d904ee1ab813b117506be3e7879f0f7206bc17482e50f5609243e980a50fa2010e0868042835f1ee43e7879f04920ad43e8810d035e0e440f48247037a0ac43e942b5835e0d5c0de41af8f56092405e80a50fa2043404f8429112a00e40d7847b08de06cc17d82f905be0e7c1ad87d283c30ae42a881e0828b09240a242b385ba06f2158c35d0faa0c0c09483b70989091e1ad8246855b08a41338374854f001c3cd42a183da095a14fc0e70699073e0e7813283770fbc40b413783760acc09b429d855e17da14dc2ef003109e637e80bd0de907ce0c280f2816f07cc05b41ad838e0b640d64245867a0b6423f420d866608141c941df83be0c2c0df81c683bf0c2c0ef81dd041a069a0f8c333072607c40e1415986ba01140ac8244836321e412482db0361008e14c831102be008a0dec2e9044606f4113424785ce0e0412381bd0445087614281ca83ab087406081d484ef00cc3d64275800e1fca0e1c27d038509c60ef81dd00890976190809e84ab00d40bdc0370f3505b6396822b0e51059e0b6816702fe05ec12a80d2849f0c34154400180020272031c0390492186c095806304b901b60038727000e093c170806d0e8504f611482b880db09c412780070da61cec13a80c10e760ae4225887505c20b5c036813d0b621cba13ac2d7045208ac1d5873e84e3093c17080070e8a09c401c873e84e31cec3a1822b04b61b4a136c469112a06d406083a1019509ae18384c484b70304065413d85ea04f420e425383660eb2128c2390149093e0038740846f10bc21c828282c30584195837682670a9c127813283f706d418b41a9873e06a205bc1fb008900a6014800c816b02d405b80b901ca08da09cc139068108ee11d885904de212a11dc26b04da214a11bc2a508da0242119c0e5031908b6218847883af02fc19f41c384e20112042c10d010905761be815c837b0a741a182c080db0b9c03641778602221a0bac30703ad04de184813682d70ab40e1415d84b60a820a6c2b502ed04de1aa816a807703a401d40d981ba110201ec5910a2900461aa83df037a0b841b98137007a057418480df008205341e580d902ea0042106c29f05560112068c309087d00f617083df06120cbc068820d061200f210ec1d5017a1be2102c2ad04ee07c4022412384ea08cc110411d8246047402041e785ca100a0edc1b3012107661ad822683ab1bc405f87e4811b00dc37a404f811a013a0e4c7ef006e1ffa0dec35505c20dea0ddc3550612122a0c3c35b030d019e0338552836f08a411041a5860e094a0d0c1d50375065618286f2831f0c14167418785ca091c0a2c2270277088c0d88207055a0a7410e403b861a00ea099c46708c608ea085c39f0c45041e0f6830503a606f2082c2e9016903c608b84ec815707941b28298813702f402cc47108de21d444a80f1015500960e98446800b00cc01b87c5006600dc02c83130e461bb43d081b501820014214844b08e2124c04f819d05fa0c0c06d810d039a) (ReplayFast.packedGroup 6 0x42408c80af043a00cc068411982ca045c0f180af043a0462084c109030e04ec3f54109821204ec057821d039605043cc410982ca04ec3f64097830e009440387fd0492038c16d82e904461f9c1148117048e1bca032c09700ca0514073816b030e0674057821d02110676232887508e20bec12480af039e0b6c10e827d007f00fc111414581ce05140b5c303017a10d20a2c0e7004a217c12480e305b6088c11481e10e1d025e02780968283099c0a083c0809f059412480af05b608740e5822304fa013c12f81f1038605ac10581aa82770ba40574129819204a40c840af8492051410385950c360b740fb81cf050a02bc0e14097804a079c40f8249026a20c418183f908a2025c16d822304520ae437d412981ca07a4094413584920d742e98579044609fc01fc03f009d04ce10e81f4823300cc3d2410980661f82065c03300c5031e01987f0813f096c37d406183620a3403085f680cf0c14021c24903ae0b6c0218226804b0094033809b013e1fbc012806706ba06e401981350231027e012806701360d740dc8017023200cc1248879060a088c133822907061c9a04ac1b90265019e0958025018e0b6c1728067012a1dfc3c0875f0efa0e7c05e81090472088c11486d901961dd204ac0c700ce0c141728025013e1fe404a87fa813f009426283ff01ce0e12033c0c705ca00940338419013e1d943b18767060a045c0e2409f87fe10c401280bd013e04342ea879482670c1c1de40c78372038a04ac1ed0129009601281b903cd02be131804e810b074c237887f111e0f4c0ce406983a602ba012c02506ba0c1412488790446099c114846f10fa21fc0f481ab0366067c1fb876a804b061c01287690ee61d74183846f0492029444a8771010a1b5a012c133004a019e16d80c710f100f60868066804b04ec01287e510522094135803d0df100962ca861b036607a4034883d060e009439b406983ae0c1c3f6883b021a0e7c03486fe83eb0d5c16b41eb84da11ba0f3c2e901c7038c30d41d785a211442ca861b036607a40cf82ad10f900c61038030839f0b0c0d841b785560b120d4c30d031904ce3b4881d060e204c0f684db0e5d042e01987ee81c70924062c20703fe0aec06240ab81361fcc05580a7901e045c182866b0cde1cac3ff81d307161064238888f0946224422883ff092e07ac14b819d0266110c1c782f1068e029a055c09b05ca09d410d409b81c6026c0db80890156045403d40e381c6022400b803300f5026e04d80e38352073c03280bd060a075c071835d046205640fa824903ce06ac05287450366042c3a141d781c60d7405e830504620b9c124887903360b9411180a504ce06ac11481b30706211c08588448353073c0db83110e7e1c14420823703a606a20e7c1b70112212c1ae8249044608a4188822d08a620fc15c8702836f0224055813c829b05341e5419383a6085a0c7c875112a0a0a0abc033107d04f601a807a826b0a1c43c406581120194055807a81ef054414c80f703c9041e0a883510531031e13383f680cb019408380c706ba061c1248223014a08a40ab80330efa04d43bf40c780ca041c04480a30dba031c05e80e30bfa17fc1ae82150462061c43c824902b21b8c1338223014a080436d82290dc20e8c1cf83050946188c28281cf10f9019601981070112063c05d806506ba075c12484390446114409e883e831f063c05e8064831f00cc381406581ce07b419f84390026116c00d8065031d038e1ae80e282f7039c182843482c3028c05d8278822b00cc4254107820e00d42ee4107806600d439f8033006a02243bc8033006a212c083830507f9044624182f3063102260b28111011201d40c987a0822301d40b08111011204520b0c165000904560b287ba811301d40db808902f502fe05d8632811301d40db8089061e0cf40e680370f6e04543744089806e06dc04480750f6d02260db80bf00eb0a241fa81510532079403a816101120c7a05fc7590dd21c8405d833f0872102405f41b7842a064a0d4c4510631069617282be832700cc0c941a385ca0d2a05fc0bf03f5064e08880350fe5055e0198774822300d40b2830f02ae0cf40e381e900661cfc3bc80bd01ce0444015870482af00cc0ab417983ee0a042ef4157908207341878705022b0c64228847c81a30b943d1407b80c6002c17480d100f6002c0318125083210c41ff82d905060014374407b8f360014031c1250016045408c807b05d20c143d380630dcd0466092800b022a046404d87b68257092405241198232026e182809a82330b6c18282030e4104563cd82e505d21e8c3cc830508e221d416f407b85d21ea2031c46f112a0b6c1698085036a030412687b08087099c111887d045207a420f8426807b10c4042400b8016098401e400b8086002c031823c80d707b40d2406380c60494035807a816b0f04237813f112a0e1a03dc2f7022901ae0058063007a0494165803700f60fe2031c00b024a01ac03180370169045616883fb0826046205ac5a50f7901ae00582cf001600f414a8335045600dc12d86e8808705ec005c12b001600f4125806a801704ac173800b007a04943f0830700861f2a005c2e70016045409282f70f9a11c424b87c7007a02d41f2811303520e3c12887c88233074c3924115824a0b9c00582f7007a010e0a2809705ba))) (q (q (ReplayFast.packedGroup 6 0x8c3824015803a0ba418980c9032203940f48031003600541818129079a01b43a2822b05da1d0a00dc2e9032207a406480e5003500c6174812904c21c1a00ec2e90e761c04064819100560c0c07281e9003900b60058005005a214c3848747010a2122016c7471092032407282e9032207a4384801b890600ac14d40058016001400d8037004a00f43c4401b85d2009401b8793025209843c8400d85d204a2002c005004a002c01b803d00761c34071802506060b4420484830e9500160058037003600c400282e9004a1d3c3aa812906061d4c03880930ea100161748191019203a40768025005a0014006805e80630ba40c881e9019203941524015836a030400a402d85d206440f480c901ca008e015801d8032105c239401b804a0ba438b812904c21c52006c0e1037e0294020400b8016003400d87750db21ddc01287790ebe0ba400e836106fe0fcc0e88509066e113406d845903ca0fa403d401d8db206d401287790efa0ecc1d8401b801a009400d88410162212c38280850e7d006e130801b06aa003401a804500f5006e130800d006a01ec027801d0236041405c801b0fde1bbc3fb82650ff1006e027801d0532079406d80e50035007614c80e901da008c066804b0209006e17482eb0236020c08280b9013a10a444a841508f611bc00d81e9046a06cc03c400d804a01d400685d8802b0d2410f8574801b01d40bc80c90be203a407682e90322009400688410fe60bac02082c7003a1c14066873f10aa030401581b503b612ba006c07504aa003403a8179019217c4018400d80ea005406480e902f2068c17182c70132003200ac0350f7e1edc37480a30f81002e0058025002a009403f4015806e02c2006c2710419002e069800b006e00f403f874a8017034c0198037000e0ba41bf807f007a0ba41d4800b0e1a1e24434829903ca0544015810d01ca03b407480db00ba02840168429085e12dc20a84110032005400681ef02aa050a018c0c901d203b4174819106220bac01880410486051c1f0820502c5034e0198017802e059403d40cb88920c6201dc85d007a2102004c03b001102ce18282fd10cd028e115825a80fb0f7c1708355025a05240b8407380fa01ca004c00901460ba4065807b016a034c077836901720e2408a803d0165038e436803d10b1034e05180b101970ba41f840a38146002409e40a38012028a05ac305060621b2058c0b10fe502ce42c8857047602d2051c0ef06260e340ad80a2811f123c04740998482047404c40b1807a200a053c31303f201240db828e8013021c00440a585d204e4121811b00a1020604084cc800700ac001400981de11141518009041202cc16c81008147054c0be817f019a02c204fc2c70532021c0758057009901fe03a800480a70a14029889706be0884112807f05ba069a049c30b0579024601b87f08103179429e4067806e00f60dc8025003e001c39587ff03a600f4172821b01020b24250403d807a009400f80a6807b007c182803c803f007c012830502c2016201dc3110551007e01d8025003e019c410408583a60442033c1b5004a0e2c228831d0e65007e01c801f00cd00e617482a906d203bc1888121025e061407f810301a60a8c0438152803f00940028039003d019e0128785060a021438d403b804a1bf4033870a807300ec174830503da00e2033c067004a07b418284db0da9007e01288210ffe0ba418280910f0a0da400f80b910c2024c3a44091804a07b401d886103421d2201dc1ed05d20c34070803b031a08cc076804105d6020c0cc838a80cf0ba401286df0daa0da400f81d3060a02e438883fb03b101861828192808f074c0ba404582a20a640f28311020e0ddc0af83e10299010e01b87ac807b00943ff87e9010a1caa01cc2d104ae009407a874e804b0924012803903f211fc12281ab05b605741114039808600f401c812480870924012828b008e0ba41c88189040e07f41318123008900e60c3803d007204ac019885310a220fc3f8884f0e060c0c0f5403d80ce00f4051804700861edc01c884904de06e4124830510fa07a40304043807a028c0218047804a061c1248062808706e4065403d808e00f401c81b9017a010a031c28b077204c40b38126808f09240dc8039007a02f440986f90fca01c40528824807b092401282b3055100e60c3824902ca174c01c812502ae00f404d8063100e20143f880470de5018e01e809b004a061c0b2824906ba088c01c85d3024a055c114857904e608bc0cd81ab0366067c2258875100e1fc407886f2807b00e40b2824906ba06f4095882d030e20bc11185d3024a055c114809f0fcd00e60338249030e0d740de8223045200e401e809b0ba605940858062807b204c4138825060a00f43f24039804a09241ae82230af209cc17382d9037a00e41178159033606ac0d9821104160cb4071809b03aa024440040e39046075404840d18b6e1172062c30507d502f61828303106102be17e844e812f0c4c14982b702d207cc0c1406580660492027c2e9018a0e4201fc033102900960128065007e013c3bb403f812e00fc10e80ae807f025c05782db007d025e03280250fe2038c1748135102a02f414f8852807f072c13e8249007d01960328187009e00943c587830492038c16d82e904461db41148117048e1b72032c065012e) (ReplayFast.packedGroup 6 0x1cec3808041000a0c344214009862608b40194005800a0002003c04500010016017818f002900060028007000201ec01a8008800300242a28009000e009c005801101a2003400781e5005200dc02786f710320214000400f8016004c00840018e5e11540bb840d112a0004007401381b6001c01380d100ce0cdc37b400d8012001c013826704d200a40f2815100e600aa005c00b0052001c013800904d2004400c806708b600ec3974009800e003401340078012001401288170012001401282770012001403a8029004a0fe4204801d0022001c009873309061bf2004c017042a002200bc0390ade151401b872f0dee00bc20280170906004a01cc2b701b6151401b86f7005e2254166809c806314f40258081042606b2015c00b072900a640e8025007d005e09f831307e207e40d28049067a0b4c16d8267039a00e40298017006208a401481b3094a06ac0cb83d5078600dc015881c802300940b7400d804a00f440b400b800a0094008800b006e001401280110016026c00684910fde1fc4026c0610e4d0046012800500aa205c40986f7009a08a4115801110350036006800500aa204c0098003002a101c39784830ded002e04480ab00150156184805506b20b941584055800a0154033802680ab001401283090512012402a80290066000c218810d006e097202ac3dd051204da022c0bb0089001e40b807106260cf40e680070df9014e1158038800f001c0654051800e01a2026c0070799011600380588087001c1574041800e036201dc00702e500e600384a28067001c2624031800e11d2017c00708dd00ae00383be8053206c01280371069009e03c80251055008600384348033001c1684017800e227a00ac00708e1004e012823e801b026c001400b9056026c40140078026005404d800b060a0034005800700c90056003800b060a031c0924013800a005c005c00b000e00b4003800b000a025c06d80030062009402180bb0882004c2148875002a00cc01b8026802b039c0154013868a00c2005c089000e00140414007801601d400a800701be0384005802f0032036c009809d085221d405480e5071a052c02080290226015c0104019800e036c009802f013a10bc00c800b000a0154181803108220bec3b9849f039a030c41b803708ed00be00980c100610086028824303bd006600580530026001400380db002a0bec07080df0866008402280b700b6006401d811300520c0c01f4029817e00c2009c00b002a004c001400b802a001c06f8039006200a405d80db088210a443a80a901ca00bc04d833f001500a600a800701be038401c800501b60bec0018021005e031402680e5019e027c011826704f601bc089811f00fa01dc0568063087208e4121841108be066c10c853d005205b201cc005002f005c05e400785f6079406a80d70296001c0c58005002a03cc00c8013007100fe01b8836807300dc01280b480330054006801383f20112003c2fb01ae052c06a80e503ca001400a80e1006203ac020800301f203f407d800708ee08dc05d801300560c0c00c874680570c0c3c04007802a0bec00280e101aa079407280eb0006035c0a5804101f203f407d80390062001c1488237007e0434228802b06061e1c3cb82e10662073418c400785f6079400a80e1000e00dc197833104b204cc02e402b80620bec0158236807f005418a82fb00da0cbc198825902660c0c01b8754807300c417d80bd001608dc1828039005700c405d8013003300ac00c8339096100e6181874c805f1334017814e802b001400a803700720bf440c4015807e00e40358014807f00e400280ae8073009400a808900be00dc01c4015804a0052018c3030062009401f8716806300c401fc005007e022403f408590320374397408382ca010a03fc03f02ca01d4021403f80fe005e1828005102a00fc01b8017105501fe04d819480f300dc40a4043837600cc0214071804a00f4415406b82ca0bf4419405d860620da02ac3030e71013e1838180809b054426080f6808b0c2c02281c680970204107853c808b0774040403985fa00e2013c33f0eb5008607580410116009c0108209020100ee043804c802b02cc01b801480730c0c42d4031806e1c22016c025014d008e01280b0803b00243f4400580720012004c0090009000e001801d004a1d8200ec5770007009400e80050fd2000c04480b08007009400e80050fd2204418182d10812078c08986f50fe6045c40782f5075a1cac02a81b30005007600e8023000a00dc3fd802d053d008e011801a805b0b343774023806e001437782cd02f50076002854480370224048400b812a002a006c3050019005618282fd10990036181885280170c0c3c64005800a009400687f300161fec00a87f104d21d7c13087ef0ff2070415080e503521fd200ac005001a002c3fd875f0dde1c9c01582e90192064407281e900320984009808f0ff1003600a8025000a00dc0588261001a203a00ac025000a002c01b8810800b001400a8719000a00540058781003a1ddc3ba830705d2006a00ec78105d204a4130877e803703d41fc4015805a001400a801b004a0014382884b0e7e0094042884080370014016801500360074181806b018211bc39e840503f500760358702803701ac41f4015802a0c0c174819103d2032407280250e7e)) (q (ReplayFast.packedGroup 3 0x44208005000e1c2a000c037000600040058005804a0724001c02500060004002800d0e0a002438180470da5002600080090ddd00160128003011a00dc0128001007a002438640038022000c0308001001e026c0028011000e1d1c0878740800b003c1868004801f004401b804d0021000e0018001017600440178021112a039404e80db052600141868037109a010439e40038022000400d8003001e0244008c0130626001400840138022004c16e80048027009400080110026212c0218117022606bc4354013804a004400f800505b2014439f4011804600040018089001f00b40fc8030801b1bbc04d87088017) (ReplayFast.packedGroup 0 0x250006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15660 : (runProg 6 (evenMask 217) (s15660,get4 s15660 0) p15660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h55 h57 h69 h74 h75 h85 h89 h97 h99 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have good : Claims4 f s15660 := ⟨⟨⟨⟨⟨⟨Z160,(R (R Z7526 u82 82) u98 98),Z160,Z160⟩,Z2030,Z3337,(R (R Z5976 u68 68) u82 82)⟩,⟨(R Z721 u70 70),Z2335,Z3799,Z6424⟩,⟨(R u96 Z1241 96),(R u49 Z2687 49),Z5399,(R (R (R Z6829 u68 68) u89 89) u98 98)⟩,⟨(R u96 Z1646 96),Z3005,Z5704,(R Z7127 u89 89)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7590 u98 98),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z2131 u73 73) u97 97),Z3458,(R Z6074 u70 70)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2385 112),Z3868,(R Z6542 u98 98)⟩,⟨(R u75 Z1403 75),(R Z2757 u50 50),Z5477,(R (R Z6935 u70 70) u89 89)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3075,Z5752,(R Z7404 u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),(R (R Z7690 u89 89) u98 98),(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,(R u99 Z2223 99),Z3595,Z6164⟩,⟨(R u52 Z1005 52),(R u112 Z2476 112),Z5072,Z6650⟩,⟨Z1485,(R u55 Z2797 55),Z5555,(R (R Z6987 u70 70) u89 89)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z3131 u57 57),Z5791,(R Z7442 u89 89)⟩⟩,⟨⟨⟨Z622,(R Z7749 u98 98),Z622,Z622⟩,(R u112 Z2285 112),Z3715,(R Z6352 u82 82)⟩,⟨(R u85 Z1130 85),(R u113 Z2553 113),Z5337,(R Z6745 u68 68)⟩,⟨(R u96 Z1560 96),Z2946,Z5647,(R Z7088 u82 82)⟩,⟨(R Z1971 u98 98),Z3191,Z5847,Z7488⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z7545 u82 82),Z263,Z263⟩,(R u112 Z2065 112),Z3357,(R Z6002 u68 68)⟩,⟨(R u75 Z762 75),Z2341,Z3820,Z6448⟩,⟨(R (R Z1276 u17 17) u57 57),(R u113 Z2712 113),Z5409,(R (R Z6838 u68 68) u89 89)⟩,⟨(R u96 Z1651 96),(R (R Z3020 u51 51) u57 57),Z5715,Z7145⟩⟩,⟨⟨⟨Z353,(R Z7596 u98 98),Z353,Z353⟩,Z2136,Z3489,(R Z6096 u70 70)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2409 48),Z3878,(R Z6564 u98 98)⟩,⟨(R u32 Z1426 32),Z2779,Z5514,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩,⟨(R u99 Z1808 99),Z3105,Z5770,(R Z7413 u98 98)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R Z7696 u89 89) u98 98),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u99 (R u75 Z2230 75) 99),Z3632,(R Z6305 u89 89)⟩,⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R u112 Z2483 112),Z5183,Z6688⟩,⟨Z1502,(R u55 (R Z2810 u51 51) 55),Z5569,(R (R Z6994 u70 70) u98 98)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3152,Z5811,(R Z7450 u98 98)⟩⟩,⟨⟨⟨Z647,Z7800,Z647,Z647⟩,Z2312,Z3759,(R Z6372 u82 82)⟩,⟨(R u85 Z1175 85),(R u113 (R u99 Z2617 99) 113),Z5359,(R (R Z6782 u68 68) u89 89)⟩,⟨(R u96 Z1600 96),Z2965,Z5668,(R Z7096 u89 89)⟩,⟨Z1977,(R Z3261 u119 119),Z5858,(R Z7494 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z7551 u82 82),Z300,Z300⟩,(R u112 Z2073 112),Z3378,(R Z6032 u70 70)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2345,Z3842,(R Z6508 u89 89)⟩,⟨(R (R Z1355 u82 82) u89 89),(R u113 (R u85 Z2725 85) 113),Z5414,(R Z6864 u68 68)⟩,⟨(R u96 Z1655 96),Z3041,Z5736,Z7156⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z7611,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,(R u74 Z2166 74),Z3496,Z6120⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2432 112),Z4795,Z6620⟩,⟨(R u96 Z1445 96),Z2783,Z5525,(R (R Z6961 u70 70) u98 98)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z3113,Z5780,Z7420⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z7710 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u48 Z2254 48),Z3639,(R Z6312 u98 98)⟩,⟨(R u85 Z1077 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5267,(R (R Z6716 u68 68) u70 70)⟩,⟨(R u85 Z1512 85),(R (R Z2891 u116 116) u119 119),Z5574,(R Z7019 u70 70)⟩,⟨Z1930,Z3156,Z5820,Z7465⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),Z7831,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2326,Z3767,(R Z6376 u82 82)⟩,⟨(R u85 Z1188 85),(R u52 Z2648 52),Z5374,(R (R (R Z6796 u68 68) u82 82) u98 98)⟩,⟨(R u96 Z1605 96),Z2986,Z5684,Z7104⟩,⟨(R u99 Z2004 99),(R u112 (R u96 Z3300 96) 112),Z5868,(R (R Z7514 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7583 u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R (R Z2104 u33 33) u57 57),Z3388,(R (R Z6060 u70 70) u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2350 48),Z3854,(R Z6528 u89 89)⟩,⟨Z1378,Z2749,Z5434,(R (R Z6890 u70 70) u89 89)⟩,⟨Z1723,Z3050,Z5745,(R Z7398 u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z7626,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,Z2189,Z3505,Z6140⟩,⟨Z989,(R u112 Z2472 112),Z5020,Z6636⟩,⟨(R u96 Z1456 96),(R u55 Z2790 55),Z5530,(R Z6970 u70 70)⟩,⟨Z1871,Z3120,Z5785,(R Z7436 u89 89)⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),(R Z7717 u89 89),(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,(R u112 Z2274 112),Z3665,Z6332⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u113 Z2511 113),Z5330,(R (R Z6737 u68 68) u89 89)⟩,⟨(R u32 Z1535 32),(R u113 Z2930 113),Z5614,(R Z7071 u89 89)⟩,⟨Z1943,Z3166,Z5832,Z7471⟩⟩,⟨⟨(R Z694 u10 10),Z2330,Z3774,(R Z6400 u82 82)⟩,⟨(R u96 Z1232 96),(R u52 (R (R Z2652 u50 50) u51 51) 52),Z5389,(R (R Z6808 u68 68) u98 98)⟩,⟨(R u32 Z1642 32),Z2996,Z5699,(R Z7121 u89 89)⟩,⟨(R u99 Z2016 99),Z3318,(R Z5914 u98 98),(R (R Z7520 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z7539 u82 82),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u48 Z2041 48),Z3341,(R Z5980 u68 68)⟩,⟨Z724,Z2338,Z3800,Z6432⟩,⟨(R u96 Z1244 96),(R u55 (R u49 Z2692 49) 55),Z5404,(R (R Z6831 u68 68) u89 89)⟩,⟨(R u96 Z1647 96),Z3006,Z5706,(R Z7129 u98 98)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7592 u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z2133 u73 73) u97 97),Z3460,(R Z6076 u70 70)⟩,⟨Z936,(R u112 Z2388 112),Z3869,(R Z6544 u98 98)⟩,⟨Z1404,(R Z2759 u50 50),Z5499,(R Z6939 u70 70)⟩,⟨(R u99 Z1796 99),(R Z3099 u116 116),Z5758,(R Z7409 u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),(R (R Z7692 u89 89) u98 98),(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,(R u99 (R u75 Z2224 75) 99),Z3613,Z6168⟩,⟨(R (R Z1036 u68 68) u82 82),(R u112 Z2479 112),Z5147,Z6652⟩,⟨(R Z1490 u21 21),(R u55 Z2801 55),Z5560,(R (R Z6989 u70 70) u89 89)⟩,⟨Z1899,Z3141,Z5803,(R Z7443 u89 89)⟩⟩,⟨⟨⟨Z628,(R Z7751 u98 98),Z628,Z628⟩,(R u112 Z2286 112),Z3716,(R (R Z6360 u82 82) u89 89)⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z2574 u82 82) u98 98) u116 116),Z5339,(R Z6746 u68 68)⟩,⟨(R u32 Z1575 32),Z2958,Z5651,(R Z7092 u82 82)⟩,⟨(R (R Z1972 u70 70) u98 98),Z3207,Z5848,(R (R Z7490 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z7547 u82 82),Z267,Z267⟩,(R u112 Z2067 112),Z3359,(R Z6012 u68 68)⟩,⟨(R u75 Z767 75),Z2342,Z3821,(R (R Z6496 u89 89) u98 98)⟩,⟨Z1307,(R u113 Z2713 113),Z5411,(R (R Z6841 u68 68) u98 98)⟩,⟨(R u96 Z1652 96),(R (R Z3021 u51 51) u57 57),Z5716,Z7150⟩⟩,⟨⟨⟨Z354,Z7605,Z354,Z354⟩,Z2144,Z3491,(R Z6100 u70 70)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2428 112),Z3881,(R Z6568 u98 98)⟩,⟨(R u32 Z1432 32),Z2780,Z5520,(R (R Z6952 u70 70) u82 82)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z3107,Z5775,Z7415⟩⟩,⟨⟨⟨(R u75 Z557 75),(R Z7705 u89 89),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u75 Z2231 75),Z3633,(R Z6306 u89 89)⟩,⟨(R (R Z1040 u68 68) u116 116),(R u112 Z2484 112),Z5186,Z6704⟩,⟨(R u85 Z1506 85),(R u55 (R Z2813 u51 51) 55),Z5570,(R Z7009 u70 70)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3153,Z5812,(R Z7451 u98 98)⟩⟩,⟨⟨⟨Z654,Z7801,Z654,Z654⟩,Z2313,Z3762,(R Z6373 u82 82)⟩,⟨(R u85 Z1177 85),(R u52 Z2645 52),Z5360,(R (R Z6783 u68 68) u98 98)⟩,⟨(R u96 Z1602 96),(R (R Z2968 u50 50) u57 57),Z5669,(R Z7097 u98 98)⟩,⟨(R u55 Z1980 55),(R Z3262 u119 119),Z5863,(R Z7499 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z309,(R (R Z7578 u89 89) u98 98),Z309,Z309⟩,(R u112 Z2074 112),Z3382,(R (R Z6046 u70 70) u82 82)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2346,Z3847,(R Z6516 u89 89)⟩,⟨Z1360,(R u113 (R u85 Z2726 85) 113),Z5415,(R Z6866 u68 68)⟩,⟨(R u96 Z1656 96),Z3046,Z5739,Z7157⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z7613,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R u74 Z2169 74),Z3498,(R Z6128 u89 89)⟩,⟨(R (R Z985 u67 67) u81 81),(R u112 Z2435 112),Z4804,Z6624⟩,⟨(R u96 Z1446 96),Z2784,Z5526,(R Z6964 u70 70)⟩,⟨Z1818,Z3114,Z5781,Z7421⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z7711 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u48 Z2259 48),Z3641,Z6320⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u113 Z2506 113),Z5303,(R (R (R Z6720 u68 68) u70 70) u89 89)⟩,⟨(R Z1515 u89 89),(R u113 Z2921 113),Z5576,(R Z7020 u70 70)⟩,⟨Z1931,Z3157,Z5824,Z7466⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2327,Z3769,(R Z6392 u82 82)⟩,⟨(R Z1199 u119 119),(R u52 (R (R Z2649 u50 50) u51 51) 52),Z5376,(R (R Z6798 u68 68) u82 82)⟩,⟨(R u96 Z1606 96),Z2993,Z5689,Z7106⟩,⟨Z2007,(R u112 (R u96 Z3306 96) 112),Z5869,(R (R Z7515 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7585 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z2110,Z3390,(R (R Z6062 u70 70) u98 98)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2364 48),Z3855,(R Z6530 u89 89)⟩,⟨(R u75 Z1394 75),Z2750,Z5439,(R Z6894 u70 70)⟩,⟨(R (R Z1733 u33 33) u50 50),Z3051,Z5746,(R (R Z7400 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u74 Z497 74),Z7631,(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R Z2211 u11 11) u35 35),Z3506,Z6142⟩,⟨Z992,(R u112 Z2473 112),Z5047,Z6644⟩,⟨(R u96 Z1457 96),(R u55 Z2791 55),Z5543,(R (R (R Z6982 u70 70) u89 89) u98 98)⟩,⟨(R Z1892 u33 33),Z3121,Z5786,(R Z7437 u89 89)⟩⟩,⟨⟨⟨(R u75 Z601 75),(R Z7726 u89 89),(R u75 Z601 75),(R u75 Z601 75)⟩,(R u112 Z2279 112),Z3668,Z6340⟩,⟨Z1095,(R u113 Z2512 113),Z5332,(R (R Z6738 u68 68) u98 98)⟩,⟨(R u96 Z1547 96),(R u113 Z2933 113),Z5629,Z7075⟩,⟨Z1944,Z3167,Z5833,Z7472⟩⟩,⟨⟨Z695,Z2331,Z3793,(R Z6408 u89 89)⟩,⟨(R u96 Z1235 96),Z2681,Z5393,(R Z6810 u68 68)⟩,⟨(R u96 Z1643 96),Z2997,Z5700,(R Z7123 u89 89)⟩,⟨Z2018,Z3322,Z5922,(R (R Z7521 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7543 u82 82),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u112 Z2058 112),Z3351,(R (R Z5992 u68 68) u98 98)⟩,⟨(R Z747 u11 11),Z2339,Z3810,Z6440⟩,⟨(R u9 Z1257 9),(R u55 (R u49 Z2693 49) 55),Z5405,(R (R Z6832 u68 68) u89 89)⟩,⟨(R u96 Z1649 96),Z3009,Z5712,(R Z7130 u98 98)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7594 u98 98),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z2134 u73 73) u97 97),Z3465,(R Z6084 u70 70)⟩,⟨Z941,(R u48 Z2404 48),Z3870,(R Z6552 u98 98)⟩,⟨(R u75 Z1406 75),Z2777,Z5501,(R Z6941 u70 70)⟩,⟨(R u99 Z1797 99),(R Z3103 u116 116),Z5764,(R Z7410 u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R (R Z7694 u89 89) u98 98),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,(R u75 Z2228 75),Z3615,(R Z6296 u82 82)⟩,⟨(R (R Z1037 u82 82) u116 116),(R u112 Z2480 112),Z5156,Z6680⟩,⟨(R u85 Z1500 85),(R u55 Z2802 55),Z5562,(R (R Z6990 u70 70) u89 89)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3145,Z5807,(R Z7446 u98 98)⟩⟩,⟨⟨⟨(R u9 Z631 9),(R Z7753 u98 98),(R u9 Z631 9),(R u9 Z631 9)⟩,(R u112 Z2287 112),Z3756,(R (R Z6362 u82 82) u98 98)⟩,⟨Z1148,(R u113 (R u99 Z2615 99) 113),Z5353,(R (R Z6779 u68 68) u82 82)⟩,⟨(R u32 Z1582 32),Z2959,Z5658,(R Z7093 u82 82)⟩,⟨(R Z1974 u70 70),(R u55 Z3222 55),Z5854,(R (R Z7491 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z7549 u82 82),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u112 Z2070 112),Z3372,(R Z6020 u68 68)⟩,⟨Z774,Z2343,Z3823,(R Z6504 u89 89)⟩,⟨Z1316,(R u113 (R u85 Z2714 85) 113),Z5412,(R Z6856 u68 68)⟩,⟨(R u96 Z1653 96),(R (R Z3023 u51 51) u57 57),Z5734,Z7151⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z7609,(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,(R Z2158 u10 10),Z3493,Z6112⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2429 112),Z4752,Z6604⟩,⟨(R u96 Z1440 96),Z2781,Z5522,(R (R Z6956 u70 70) u82 82)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z3108,Z5776,Z7416⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z7707 u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u99 (R u75 Z2235 75) 99),Z3635,(R Z6307 u89 89)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R u112 Z2485 112),Z5191,Z6708⟩,⟨(R u85 Z1507 85),(R u55 (R u52 Z2841 52) 55),Z5571,(R Z7015 u70 70)⟩,⟨Z1924,Z3154,Z5813,(R Z7452 u98 98)⟩⟩,⟨⟨⟨Z660,Z7802,Z660,Z660⟩,Z2314,Z3763,(R Z6374 u82 82)⟩,⟨(R u85 Z1185 85),(R u52 Z2646 52),Z5368,(R Z6786 u68 68)⟩,⟨(R u96 Z1603 96),(R (R Z2970 u50 50) u57 57),Z5671,Z7099⟩,⟨(R u55 Z1993 55),Z3264,Z5864,(R Z7500 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z7580 u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z2083,Z3384,(R (R Z6048 u70 70) u82 82)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2347,Z3850,(R Z6524 u89 89)⟩,⟨Z1369,Z2734,Z5416,(R Z6867 u68 68)⟩,⟨(R u96 Z1657 96),Z3048,Z5743,Z7170⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z7615,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u74 Z2172 74),Z3500,(R Z6130 u98 98)⟩,⟨(R (R Z986 u67 67) u81 81),(R u112 Z2437 112),Z4822,Z6628⟩,⟨(R u96 Z1450 96),Z2785,Z5528,(R Z6966 u70 70)⟩,⟨(R u52 Z1834 52),Z3115,Z5782,Z7422⟩⟩,⟨⟨⟨Z565,(R Z7713 u89 89),Z565,Z565⟩,(R u112 Z2269 112),Z3661,Z6322⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u113 Z2507 113),Z5306,(R (R Z6724 u68 68) u70 70)⟩,⟨(R u32 Z1522 32),(R u113 Z2924 113),Z5581,(R Z7021 u70 70)⟩,⟨Z1934,Z3158,Z5827,Z7467⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2328,Z3771,(R Z6396 u82 82)⟩,⟨(R u32 Z1203 32),(R u52 (R (R Z2650 u50 50) u51 51) 52),Z5381,(R (R Z6799 u68 68) u82 82)⟩,⟨(R u96 Z1607 96),Z2994,Z5694,(R (R Z7118 u89 89) u98 98)⟩,⟨(R u99 Z2010 99),(R u112 (R u96 Z3309 96) 112),Z5870,(R (R Z7517 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z336,(R Z7587 u89 89),Z336,Z336⟩,Z2115,Z3452,(R (R Z6064 u70 70) u98 98)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2375 112),Z3863,(R Z6532 u89 89)⟩,⟨Z1395,Z2754,Z5441,(R (R Z6932 u70 70) u82 82)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3052,Z5747,(R (R Z7401 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z7632,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,(R u99 Z2217 99),Z3559,Z6144⟩,⟨(R u52 Z993 52),(R u112 Z2474 112),Z5052,Z6646⟩,⟨(R u96 Z1458 96),(R u55 Z2795 55),Z5547,(R (R Z6984 u70 70) u89 89)⟩,⟨(R (R Z1894 u5 5) u33 33),Z3125,Z5787,(R Z7439 u89 89)⟩⟩,⟨⟨⟨Z618,(R Z7741 u98 98),Z618,Z618⟩,(R u112 Z2280 112),Z3703,Z6344⟩,⟨Z1114,(R u113 Z2515 113),Z5333,(R Z6740 u68 68)⟩,⟨(R u96 Z1556 96),(R u113 Z2936 113),Z5635,(R Z7082 u82 82)⟩,⟨Z1953,Z3184,Z5836,Z7473⟩⟩,⟨⟨(R u74 Z703 74),Z2332,Z3794,(R Z6412 u98 98)⟩,⟨(R u96 Z1236 96),(R u55 (R u49 Z2682 49) 55),Z5394,(R Z6811 u68 68)⟩,⟨(R u96 Z1644 96),Z2998,Z5702,(R Z7125 u89 89)⟩,⟨(R u99 Z2021 99),Z3326,(R Z5957 u68 68),(R (R Z7523 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7544 u82 82),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u112 Z2061 112),Z3352,(R Z6000 u68 68)⟩,⟨(R u75 Z761 75),Z2340,Z3813,Z6444⟩,⟨(R u9 Z1260 9),(R u49 Z2698 49),Z5408,(R (R Z6837 u68 68) u89 89)⟩,⟨(R u96 Z1650 96),Z3018,Z5714,(R Z7136 u98 98)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7595 u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R Z2135 u73 73) u97 97),Z3488,(R Z6092 u70 70)⟩,⟨(R (R Z958 u17 17) u51 51),(R u48 Z2406 48),Z3875,(R Z6560 u98 98)⟩,⟨(R Z1408 u89 89),Z2778,Z5503,(R (R (R Z6948 u70 70) u82 82) u89 89)⟩,⟨(R u99 Z1799 99),(R Z3104 u116 116),Z5767,(R Z7412 u89 89)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z7695 u89 89) u98 98),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u99 Z2229 99),Z3620,Z6300⟩,⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R u112 Z2482 112),Z5179,Z6684⟩,⟨(R u85 Z1501 85),(R u55 Z2807 55),Z5563,(R (R Z6991 u70 70) u89 89)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3150,Z5809,(R Z7448 u98 98)⟩⟩,⟨⟨⟨Z634,Z7798,Z634,Z634⟩,Z2295,Z3758,(R (R Z6364 u82 82) u98 98)⟩,⟨(R u55 Z1167 55),(R u113 Z2616 113),Z5358,(R Z6780 u68 68)⟩,⟨(R u96 Z1599 96),Z2962,Z5661,(R Z7094 u82 82)⟩,⟨(R (R Z1976 u70 70) u98 98),Z3224,Z5857,(R Z7493 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7550 u82 82),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u112 Z2071 112),Z3375,(R Z6028 u68 68)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2344,Z3824,(R Z6506 u89 89)⟩,⟨(R Z1330 u10 10),(R u113 Z2724 113),Z5413,(R Z6862 u68 68)⟩,⟨(R u96 Z1654 96),(R (R Z3025 u51 51) u57 57),Z5735,Z7153⟩⟩,⟨⟨⟨(R Z403 u70 70),Z7610,(R Z403 u70 70),(R Z403 u70 70)⟩,Z2165,Z3495,(R Z6116 u82 82)⟩,⟨Z967,(R u112 Z2430 112),Z4789,Z6612⟩,⟨(R u96 Z1444 96),Z2782,Z5524,(R (R Z6960 u70 70) u89 89)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z3109,Z5779,Z7418⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7709 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u48 Z2247 48),Z3637,(R Z6308 u89 89)⟩,⟨(R u85 Z1070 85),(R u112 Z2487 112),Z5231,Z6712⟩,⟨Z1508,(R (R Z2887 u116 116) u119 119),Z5573,(R Z7017 u70 70)⟩,⟨Z1929,Z3155,Z5815,Z7461⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),Z7826,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z2315,Z3765,(R Z6375 u82 82)⟩,⟨(R u85 Z1186 85),(R u52 Z2647 52),Z5372,(R (R (R Z6795 u68 68) u82 82) u89 89)⟩,⟨(R u96 Z1604 96),(R (R Z2971 u50 50) u57 57),Z5681,Z7100⟩,⟨(R u55 Z1997 55),(R u48 (R u32 Z3283 32) 48),Z5867,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z7581 u89 89),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u9 Z2090 9),Z3385,(R Z6052 u70 70)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2349 48),Z3852,(R Z6526 u89 89)⟩,⟨Z1375,Z2748,Z5417,(R Z6868 u68 68)⟩,⟨(R u96 Z1658 96),Z3049,Z5744,Z7171⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z7617,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R Z2183 u98 98),Z3501,(R Z6132 u98 98)⟩,⟨(R (R Z988 u67 67) u81 81),(R u48 Z2471 48),Z4827,Z6634⟩,⟨(R u96 Z1452 96),Z2786,Z5529,(R Z6969 u70 70)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z3119,Z5784,(R (R Z7434 u89 89) u98 98)⟩⟩,⟨⟨⟨(R u75 (R u74 Z594 74) 75),(R Z7716 u89 89),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,(R u112 Z2273 112),Z3663,Z6324⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u113 Z2508 113),Z5308,(R Z6735 u68 68)⟩,⟨(R u32 Z1530 32),(R u113 Z2927 113),Z5585,(R Z7068 u82 82)⟩,⟨Z1936,Z3163,Z5828,Z7469⟩⟩,⟨⟨Z671,Z2329,Z3773,(R Z6398 u82 82)⟩,⟨(R u96 Z1229 96),(R u52 (R (R Z2651 u50 50) u51 51) 52),Z5386,(R (R Z6807 u68 68) u89 89)⟩,⟨(R u96 Z1608 96),Z2995,Z5698,(R Z7120 u89 89)⟩,⟨(R u99 Z2014 99),(R u112 (R u96 Z3310 96) 112),Z5872,(R (R Z7519 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z346,(R Z7589 u98 98),Z346,Z346⟩,Z2121,Z3456,(R Z6072 u70 70)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2376 112),Z3866,(R Z6540 u98 98)⟩,⟨(R u75 Z1396 75),(R Z2755 u50 50),Z5476,(R Z6933 u70 70)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R u52 Z3054 52),Z5751,(R Z7403 u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R (R Z7689 u89 89) u98 98),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,(R u75 Z2219 75),Z3564,Z6160⟩,⟨(R u52 Z999 52),(R u112 Z2475 112),Z5055,Z6648⟩,⟨Z1466,(R u55 Z2796 55),Z5548,(R (R Z6985 u70 70) u89 89)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z3130 u57 57),Z5788,(R Z7441 u89 89)⟩⟩,⟨⟨⟨Z621,(R Z7747 u98 98),Z621,Z621⟩,(R u112 Z2281 112),Z3704,Z6348⟩,⟨(R u85 Z1125 85),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5336,(R Z6741 u68 68)⟩,⟨(R u96 Z1559 96),(R Z2942 u89 89),Z5643,(R (R Z7084 u82 82) u89 89)⟩,⟨Z1958,Z3189,Z5837,Z7482⟩⟩,⟨⟨(R u74 Z704 74),Z2333,Z3795,Z6420⟩,⟨(R u96 Z1238 96),(R u49 Z2686 49),Z5396,(R Z6817 u68 68)⟩,⟨(R u96 Z1645 96),Z2999,Z5703,(R Z7126 u89 89)⟩,⟨(R Z2027 u119 119),Z3328,(R Z5959 u68 68),(R (R Z7524 u82 82) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15660 ok15660)
