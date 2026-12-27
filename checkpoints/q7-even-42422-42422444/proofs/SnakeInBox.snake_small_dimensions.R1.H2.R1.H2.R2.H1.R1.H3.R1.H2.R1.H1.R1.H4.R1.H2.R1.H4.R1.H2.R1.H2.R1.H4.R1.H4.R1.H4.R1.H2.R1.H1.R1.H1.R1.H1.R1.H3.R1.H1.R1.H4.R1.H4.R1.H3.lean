import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s31191 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9150287705672744402968) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 5682236762817187397644) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 7748515298953851863062) (lf 1695823) (lf 1695823)) (lf 1974385)) (node (node (lf 43433863667727) (lf 6862945487022662680606) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508503) (lf 7748515293456293724172) (lf 65424767508503) (lf 65424767508503)) (node (lf 990910679573217476) (lf 9224470999834437779482) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905775554793)) (node (node (lf 31337759301653) (lf 9371900848231422787630) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548445) (lf 7453232281387094294542) (lf 1548445) (lf 1548445)) (node (lf 104576584825608357357895706) (lf 8560235097389424853030) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3490077)) (node (node (lf 270365) (lf 115459526115348) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 909818389160312852) (lf 1646665) (lf 1646665)) (lf 1777825) (lf 927848737299611694))) (node (node (node (lf 1368199) (lf 6198817663272125448220) (lf 1368199) (lf 1368199)) (node (lf 855780697969049742) (lf 945832893064839180) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 8560235088593331830806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880275)) (node (node (lf 7600842263877932630150) (lf 7600878300367170224158) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 9002956940865608237068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9002893903664964468772) (lf 135804250415303) (lf 135804250415303)) (lf 16846250171)) (node (node (lf 49481915809819) (lf 9150566947541339553850) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325167) (lf 8560181040999756775438) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 9002902928456405270596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506497)) (node (node (lf 29689901285415) (lf 891801247240732698) (lf 29689901285415) (lf 29689901285415)) (node (lf 15638012101) (lf 945864778902454292) (lf 15638012101) (lf 15638012101)) (lf 1108013067185733798) (lf 1144034165206794330))) (node (node (node (lf 109962438312070) (lf 8043537106642709839900) (lf 109962438312070) (lf 109962438312070)) (node (lf 11879686313) (lf 9224047653772882788364) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 7748380193164053757978) (lf 16174948553) (lf 16174948553)) (lf 1117027414004367540)) (node (node (lf 10403111059) (lf 8043708244528061857822) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 1098956382188765198) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061472918) (lf 8707809048879858073636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523833463)) (node (node (lf 85837127663781805736280076) (lf 725164211797442572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855787295642878112) (lf 738672804676943892) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1810637) (lf 9076861041537218084932) (lf 1810637) (lf 1810637)) (lf 3473761)) (node (node (lf 10920724719606218145828) (lf 909817295487451172) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058124478226456770) (lf 1126035154961088532) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1117024664621465768) (lf 7895918111459421437968))) (node (node (node (lf 5167620109) (lf 7896026204447548293148) (lf 5167620109) (lf 5167620109)) (node (lf 133053390684306) (lf 8560027917512914272268) (lf 133053390684306) (lf 133053390684306)) (node (lf 48933972369477) (lf 9002902905366661087258) (lf 48933972369477) (lf 48933972369477)) (lf 140204310323415)) (node (node (lf 47832447000599) (lf 9371783753541599313964) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261210) (lf 7453178238191565750286) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 9002893904764476096550) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 747686058359308302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 1062934181702746132) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 9076861042636729712710) (lf 14966972575) (lf 14966972575)) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 909834887673495620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 7748371183765775745046) (lf 114912724082829) (lf 114912724082829)) (lf 132507057873069) (lf 8043591143241168617488)))) (node (node (node (node (lf 1597579) (lf 7600770210677578252312) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 7305550241306580729868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 9076680872263355498518) (lf 6375989323) (lf 6375989323)) (lf 132507057856721)) (node (node (lf 96216999387275) (lf 8043555122140730982430) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639127) (lf 9224254819355742208012) (lf 12416639127) (lf 12416639127)) (node (lf 1098999269854716100) (lf 7453232293481722200100) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1121531563521933496)) (node (node (lf 10330573028833030774806) (lf 9372026949020989390894) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 9002758783581515202574) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 9224317884044176670758) (lf 138003542139083) (lf 138003542139083)) (lf 3424553)) (node (node (lf 1319069) (lf 882794047717539862) (lf 1319069) (lf 1319069)) (node (lf 12101532535098593321028) (lf 1098969576328445972) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1990887) (lf 954870335869190202))) (node (node (node (lf 13355835527) (lf 6715326497336932417564) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 1107962482066096140) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 7231862351899992031258) (lf 999912930287337614) (lf 999912930287337614)) (lf 1990867)) (node (node (lf 1187857) (lf 7600896314765679738910) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9224416948942327840780) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 7748524313849688014884) (lf 122609976631447) (lf 122609976631447)) (lf 140204578660539)) (node (node (lf 6862900449933387776138) (lf 9372026971011221946454) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499761) (lf 9224263827654508593166) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 8560199085085080240196) (lf 6241869909) (lf 6241869909)) (lf 3424585)) (node (node (lf 100617059377319) (lf 1062938033081122842) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1107994367903711252) (lf 1663051) (lf 1663051)) (lf 65978214719560) (lf 8043465042451602014224))) (node (node (node (lf 13624254603) (lf 7600833263271384809500) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 7305604284502109274124) (lf 16174686377) (lf 16174686377)) (node (lf 49483795300435) (lf 9076545766473557393434) (lf 49483795300435) (lf 49483795300435)) (lf 69826975031351)) (node (node (lf 14161240211) (lf 8043744273325080887326) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232283) (lf 6051207674188580175886) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385289) (lf 9003056033251550101540) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186634616894)) (node (node (lf 990879889489084556) (lf 882794047046451212) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 909809593067159572) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 8560199086184591867974) (lf 8523604059) (lf 8523604059)) (lf 3457393)) (node (node (lf 101716168335525) (lf 1044925280483049505) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634058124478159274122) (lf 7305604289999667413014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846266603) (lf 6420241635954756255760))) (node (node (node (lf 112711552835723) (lf 7822257242551085383708) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 9224110704167666089996) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 8560199061995336056858) (lf 46734814781461) (lf 46734814781461)) (lf 9372063017957968363734)) (node (node (lf 100615582834835) (lf 9371927868729675431980) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124061) (lf 9076491716680959082510) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 7748524314949199642662) (lf 1794139) (lf 1794139)) (lf 3457297)) (node (node (lf 122606218076303) (lf 945844441963970574) (lf 122606218076303) (lf 122606218076303)) (node (lf 5771952199) (lf 747687700647411732) (lf 5771952199) (lf 5771952199)) (node (lf 761945) (lf 8707908148962381332554) (lf 761945) (lf 761945)) (lf 954870333587488792)) (node (node (lf 475180) (lf 909835987185123398) (lf 475180) (lf 475180)) (node (lf 130306960629963) (lf 9224110709665224228886) (lf 130306960629963) (lf 130306960629963)) (lf 16175177901) (lf 7600977371862391160848)))) (node (node (node (node (lf 303117) (lf 9371729699350954491928) (lf 303117) (lf 303117)) (node (lf 1433647) (lf 9224011624975863758860) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 8707754997987748134934) (lf 114912858300615) (lf 114912858300615)) (lf 132506990543024)) (node (node (lf 113810124972175) (lf 7600842271570151194654) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292327) (lf 8707754992490189996044) (lf 12819292327) (lf 12819292327)) (node (lf 65427317907539) (lf 9002758795676143108132) (lf 65427317907539) (lf 65427317907539)) (lf 2056315)) (node (node (lf 14564139161) (lf 8043744286519220420662) (lf 14564139161) (lf 14564139161)) (node (lf 12819325111) (lf 7453367389375915655182) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 9003074048749571244070) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 3020234789) (lf 1107974029086474262) (lf 3020234789) (lf 3020234789)) (node (lf 13490512069) (lf 909834881834975252) (lf 13490512069) (lf 13490512069)) (lf 1990851) (lf 954875284275494988))) (node (node (node (lf 11342585991) (lf 7600770212876601507868) (lf 11342585991) (lf 11342585991)) (node (lf 7583703087) (lf 6124994649384040972300) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 8560027925209495666714) (lf 7583965201) (lf 7583965201)) (lf 65978550091828)) (node (node (lf 9731956877) (lf 8855274911780210950174) (lf 9731956877) (lf 9731956877)) (node (lf 12416639145) (lf 693632409685622798) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 9076689887159191650340) (lf 135804653068487) (lf 135804653068487)) (lf 16846266557)) (node (node (lf 8043618171440365453450) (lf 88520082333708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564849) (lf 8707809036785230168078) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 9224281871739832057924) (lf 6241755165) (lf 6241755165)) (lf 3391821)) (node (node (lf 127005875364007) (lf 747687700647411745) (lf 127005875364007) (lf 127005875364007)) (node (lf 6040420427) (lf 1098989367538040852) (lf 6040420427) (lf 6040420427)) (lf 132506789404873) (lf 6862891436130552741904))) (node (node (node (lf 909811796654784651) (lf 9371720694350722990108) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16308953269) (lf 8707556834106585333772) (lf 16308953269) (lf 16308953269)) (node (lf 120410953392339) (lf 7748515301152875118618) (lf 120410953392339) (lf 120410953392339)) (lf 140204444672243)) (node (node (lf 46731190542357) (lf 9372026940224896368670) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751533025091610) (lf 7748308128972945932302) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 9224434976534976888868) (lf 5973286937) (lf 5973286937)) (lf 140204243140798)) (node (node (lf 17044242358287) (lf 1044923633632083980) (lf 17044242358287) (lf 17044242358287)) (node (lf 5704851525) (lf 1125982378402168852) (lf 5704851525) (lf 5704851525)) (node (lf 14967070935) (lf 9224281872839343685702) (lf 14967070935) (lf 14967070935)) (lf 3375481)) (node (node (lf 128104984289447) (lf 882796797234806822) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 8707556839604143472662) (lf 42336231399437) (lf 42336231399437)) (lf 1941613) (lf 7822194185559232315408))) (node (node (node (lf 918820095555379338) (lf 9150422815860589019164) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058213) (lf 7748380185467472363532) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 8707809043382299934746) (lf 119311307530437) (lf 119311307530437)) (lf 9372063017957162926262)) (node (node (lf 118209782210711) (lf 7896044228741662457902) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 7453223274187839537166) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 9076689888258703278118) (lf 52232909905995) (lf 52232909905995)) (lf 3408153)) (node (node (lf 122608365592719) (lf 88520752545812) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023060679) (lf 945846087204503572) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827037) (lf 9076843034835289964626) (lf 1827037) (lf 1827037)) (lf 954870333855924252)) (node (node (lf 3020201997) (lf 945866983227408458) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 7748380190965030502422) (lf 114912724033677) (lf 114912724033677)) (lf 8523751503) (lf 9371927853336512643088)))) (node (node (node (node (lf 565285) (lf 7896161310237346398232) (lf 565285) (lf 565285)) (node (lf 385039) (lf 747674506507747340) (lf 385039) (lf 385039)) (node (lf 113813078204559) (lf 8560199059796312801302) (lf 113813078204559) (lf 113813078204559)) (lf 16846332147)) (node (node (lf 113810124955783) (lf 6862999530218191224862) (lf 113810124955783) (lf 113810124955783)) (node (lf 16577388711) (lf 9076707888363561631756) (lf 16577388711) (lf 16577388711)) (node (lf 65426780905495) (lf 7453367401470543560740) (lf 65426780905495) (lf 65426780905495)) (lf 8255127610)) (node (node (lf 50029859676187) (lf 8043708259921224646714) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 9076680867865308987406) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 7453376426261984362564) (lf 138003407855771) (lf 138003407855771)) (lf 3375425)) (node (node (lf 11544101029) (lf 882790193923629082) (lf 11544101029) (lf 11544101029)) (node (lf 128107132035269) (lf 1098986069003108372) (lf 128107132035269) (lf 128107132035269)) (lf 15638257831) (lf 963886881576763476))) (node (node (node (lf 13490266257) (lf 8855148809891132719132) (lf 13490266257) (lf 13490266257)) (node (lf 11879702701) (lf 7748308127873434304524) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 9224110711864247484442) (lf 14027448465) (lf 14027448465)) (lf 16712114389)) (node (node (lf 14026940559) (lf 7600977379558972555294) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 891790796242714638) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 9002920925262728740900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 137455329837244)) (node (node (lf 33537051025429) (lf 137449759055994) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 9003074035555431710734) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 9224317900536851087428) (lf 14832853149) (lf 14832853149)) (lf 3539291)) (node (node (lf 1035927981128999046) (lf 882795697723179044) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113813212455051) (lf 1062964968028782612) (lf 113813212455051) (lf 113813212455051)) (lf 136905372803241) (lf 6346391609265000529936))) (node (node (node (lf 5167521805) (lf 8043564128240474112028) (lf 5167521805) (lf 5167521805)) (node (lf 16308986003) (lf 7231862344203410636812) (lf 16308986003) (lf 16308986003)) (node (lf 8929188018558074372242) (lf 7453376403172240179226) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204444672183)) (node (node (lf 5704491029) (lf 7527055302971760164908) (lf 5704491029) (lf 5704491029)) (node (lf 12819325083) (lf 6051225688587089690638) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 7453367402570055188518) (lf 16711885015) (lf 16711885015)) (lf 3449251)) (node (node (lf 52228882915343) (lf 88520215658510) (lf 52228882915343) (lf 52228882915343)) (node (lf 954875284611965122) (lf 891797393312530452) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 9076743949046417866822) (lf 14967038159) (lf 14967038159)) (lf 3506553)) (node (node (lf 128104984289445) (lf 1125991177113255974) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 6125057705276382412822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 61579966644268) (lf 7600842263873569800208))) (node (node (node (lf 1171471) (lf 8043744272225569259548) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9076545758776975998988) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 9076843004048964386842) (lf 134704470319301) (lf 134704470319301)) (lf 66528440295513)) (node (node (lf 7896026205551489900690) (lf 7896134300734210031662) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 9076536752677232869390) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 8707773021182350671910) (lf 67626072694859) (lf 67626072694859)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 91270269943828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7896134315035445444742) (lf 1107975676205760532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 9224435013918372233320) (lf 1810649) (lf 1810649)) (lf 963877533244899358)) (node (node (lf 90673421238059478307602444) (lf 1044950573076250706) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 9076545764274534137878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8456634446) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 1204359) (lf 6420178589958019465240) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 6051171644292049518604) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 8560172038198548529174) (lf 5436465227) (lf 5436465227)) (lf 7584194665)) (node (node (lf 42884040622095) (lf 8043537107742221467678) (lf 42884040622095) (lf 42884040622095)) (node (lf 65425170161703) (lf 8560172032700990390284) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716114) (lf 9224480007033692536858) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775554777)) (node (node (lf 48929945346069) (lf 9371909855430677545006) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341815) (lf 7748380186566983991310) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 8707809049979369701414) (lf 121510733439179) (lf 121510733439179)) (lf 3359007)) (node (node (lf 270361) (lf 134151224066068) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 945847186716147732) (lf 57729259987013) (lf 57729259987013)) (lf 1712289) (lf 954870335063883822))) (node (node (node (lf 1630343) (lf 6346391615862070296604) (lf 1630343) (lf 1630343)) (node (lf 104465417232550) (lf 1044912086343385100) (lf 104465417232550) (lf 104465417232550)) (node (lf 936862535504150670) (lf 8707809041183276679190) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023667)) (node (node (lf 7600842271574581174410) (lf 8043600158137004769310) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655833) (lf 9076743917160580661260) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 9076680879959936892964) (lf 119311441649815) (lf 119311441649815)) (lf 16846119099)) (node (node (lf 87421711769747) (lf 9371927876426256826426) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 8707754993589701623822) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 9076689904751377694788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522881)) (node (node (lf 3087335463) (lf 909815645750247450) (lf 3087335463) (lf 3087335463)) (node (lf 15638077641) (lf 1044943972181000212) (lf 15638077641) (lf 15638077641)) (lf 1908841) (lf 6420151563962208682000))) (node (node (node (lf 109962438312080) (lf 6420241642551826022428) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879686289) (lf 6051225687487578062860) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 8560036932408750424090) (lf 14027399313) (lf 14027399313)) (lf 2023543)) (node (node (lf 1237139) (lf 8855364983772758523934) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 1107963581577723918) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 9002956954059747770404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523833407)) (node (node (lf 85837127663781805736230924) (lf 738667307118895116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 747680004065902612) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 9224434994127162933316) (lf 14832738461) (lf 14832738461)) (lf 3490145)) (node (node (lf 10920940896786848227366) (lf 945846087204503585) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8043708269824413548682) (lf 6051225692985136201750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1080992019110232232) (lf 8043492064049366286352))) (node (node (node (lf 42334217805837) (lf 8043600157037493141532) (lf 42334217805837) (lf 42334217805837)) (node (lf 133053390700690) (lf 8707601870102859120652) (lf 133053390700690) (lf 133053390700690)) (node (lf 48933972369429) (lf 9076689881661633511450) (lf 48933972369429) (lf 48933972369429)) (lf 140204310323383)) (node (node (lf 47832447049751) (lf 8043681230626878980140) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 7748326143371455447054) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 9076680881059448520742) (lf 16711885001) (lf 16711885001)) (lf 3375377)) (node (node (lf 87421577519247) (lf 882794047180668942) (lf 87421577519247) (lf 87421577519247)) (node (lf 47284235075655) (lf 1098962979258581012) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587295) (lf 9076897071433748742214) (lf 17114587295) (lf 17114587295)) (lf 3539327)) (node (node (lf 3959808045) (lf 945863679390810145) (lf 3959808045) (lf 3959808045)) (node (lf 121509793849541) (lf 8560027923010472411158) (lf 121509793849541) (lf 121509793849541)) (lf 15906726093) (lf 7600896307069098344464)))) (node (node (node (node (lf 1597587) (lf 8043492068447412797464) (lf 1597587) (lf 1597587)) (node (lf 1062952877965025420) (lf 8559928838321111941132) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302214671) (lf 9224254824853300346902) (lf 5302214671) (lf 5302214671)) (lf 132507057660081)) (node (node (lf 113809185431691) (lf 8855211861385427648542) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577405111) (lf 7453376395475658784780) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 7748380198661611896868) (lf 1761367) (lf 1761367)) (lf 1121531563521802424)) (node (node (lf 10330573028833030774804) (lf 9372062977818008420398) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228309023) (lf 9076545759876487626766) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 8707908129171172032550) (lf 121510733373595) (lf 121510733373595)) (lf 3457321)) (node (node (lf 1319065) (lf 909815645481811990) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 1107976775717404692) (lf 114912455614661) (lf 114912455614661)) (lf 1892547) (lf 981891933633462330))) (node (node (node (lf 11208417415) (lf 6862900449926877265948) (lf 11208417415) (lf 11208417415)) (node (lf 104465350049934) (lf 1125976880844013580) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436448785) (lf 7305649328194964455450) (lf 5436448785) (lf 5436448785)) (lf 2007157)) (node (node (lf 82209907429036952849072140) (lf 7822257243650597011486) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9076861010750892507148) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 8560181053094384680996) (lf 135804116164807) (lf 135804116164807)) (lf 9372076526007534436538)) (node (node (lf 8043492070650799079562) (lf 9372062999808240975958) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96718788214909369626001440) (lf 8560199055398266290190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 8707773037675025088580) (lf 6241869901) (lf 6241869901)) (lf 3457353)) (node (node (lf 127005338443943) (lf 1098966830100152346) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033081294923) (lf 1126008766681628692) (lf 50033081294923) (lf 50033081294923)) (lf 65978214719528) (lf 5829873768000938803216))) (node (node (node (lf 10403045515) (lf 7895981168451274506268) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 7453178237092054122508) (lf 16174686353) (lf 16174686353)) (node (lf 5772050515) (lf 9224119719063502241818) (lf 5772050515) (lf 5772050515)) (lf 69277286588502)) (node (node (lf 1728659) (lf 8855419026968287068190) (lf 1728659) (lf 1728659)) (node (lf 4228341787) (lf 6124994650483552600078) (lf 4228341787) (lf 4228341787)) (node (lf 8120901717) (lf 9076843009546522525732) (lf 8120901717) (lf 8120901717)) (lf 140204511772894)) (node (node (lf 990895282853224602) (lf 891801246301208588) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 945838390622994452) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 8707773038774536716358) (lf 6376087583) (lf 6376087583)) (lf 3482023)) (node (node (lf 11342766245) (lf 1098968476816801825) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 7453178242589612261398) (lf 1679437) (lf 1679437)) (lf 15906726091) (lf 6862963493724590800912))) (node (node (node (lf 95118293082253) (lf 7896044218846057807900) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136852) (lf 7231871351402665394188) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135158293) (lf 8707773014585280905242) (lf 64327135158293) (lf 64327135158293)) (lf 9372063017957968363702)) (node (node (lf 118207768879251) (lf 7600878309163263246382) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 6125057700878335901710) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 8560181054193896308774) (lf 51133398278219) (lf 51133398278219)) (lf 3490065)) (node (node (lf 105014031999119) (lf 1044923633766301710) (lf 105014031999119) (lf 105014031999119)) (node (lf 5772001351) (lf 882795691481792532) (lf 5772001351) (lf 5772001351)) (node (lf 761937) (lf 9076843030437243453514) (lf 761937) (lf 761937)) (lf 963877532842246168)) (node (node (lf 475182) (lf 1098987171535028294) (lf 475182) (lf 475182)) (node (lf 121509793849485) (lf 7231871356900223533078) (lf 121509793849485) (lf 121509793849485)) (lf 132507057627309) (lf 7896134284241535614992)))) (node (node (node (node (lf 565261) (lf 7896017195049270280216) (lf 565261) (lf 565261)) (node (lf 3154436111) (lf 675616911396077580) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 9002902903167637831702) (lf 114912858300559) (lf 114912858300559)) (lf 132506722107568)) (node (node (lf 113811198713999) (lf 8043564129339985739806) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292311) (lf 9076689873965052117004) (lf 12819292311) (lf 12819292311)) (node (lf 65426781003847) (lf 9076545771971115532324) (lf 65426781003847) (lf 65426781003847)) (lf 69827243499579)) (node (node (lf 972878685320454294) (lf 9371927874227233570870) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325103) (lf 7748515294555805351950) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 9076897053841562697766) (lf 138003676356811) (lf 138003676356811)) (lf 3359035)) (node (node (lf 28590255439909) (lf 1125988427595989014) (lf 28590255439909) (lf 28590255439909)) (node (lf 14027399367) (lf 945863679390810132) (lf 14027399367) (lf 14027399367)) (lf 133056612319426) (lf 954876383787122766))) (node (node (node (lf 13490266247) (lf 7822131141761518780444) (lf 13490266247) (lf 13490266247)) (node (lf 3288702993) (lf 7231799293808627335180) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 8707601877799440515098) (lf 14027448525) (lf 14027448525)) (lf 7852425268)) (node (node (lf 97316511015053) (lf 9150422816960100646942) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 738668406630416398) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 9224263839749136498724) (lf 122609976533143) (lf 122609976533143)) (lf 16443613373)) (node (node (lf 8043618172539877081226) (lf 10805583892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564833) (lf 9002956941965119864846) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 8560235113882099269700) (lf 14832853205) (lf 14832853205)) (lf 3457357)) (node (node (lf 819750800968704134) (lf 747687708901818404) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6040436811) (lf 1107996566926999572) (lf 6040436811) (lf 6040436811)) (lf 132506789404841) (lf 7600761199080276983824))) (node (node (node (lf 1155085) (lf 6862972507520915324956) (lf 1155085) (lf 1155085)) (node (lf 12550840467) (lf 9002704739286475030540) (lf 12550840467) (lf 12550840467)) (node (lf 118211795902611) (lf 8560172040397571784730) (lf 118211795902611) (lf 118211795902611)) (lf 136905775538359)) (node (node (lf 3556974613) (lf 8043618178033072422952) (lf 3556974613) (lf 3556974613)) (node (lf 12685107355) (lf 9002686725987477143566) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 9076897052742051069988) (lf 8120901657) (lf 8120901657)) (lf 1056895)) (node (node (lf 34636696870935) (lf 1098966829160628236) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704884293) (lf 738675003700232212) (lf 5704884293) (lf 5704884293)) (node (lf 14967070927) (lf 8560235114981610897478) (lf 14967070927) (lf 14967070927)) (lf 3424633)) (node (node (lf 12416524455) (lf 882796795087323174) (lf 12416524455) (lf 12416524455)) (node (lf 59929625469003) (lf 9002704744784033169430) (lf 59929625469003) (lf 59929625469003)) (lf 62129722466349) (lf 8043555114444149587984))) (node (node (node (lf 918828891648401546) (lf 9371783744745506291740) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443220149) (lf 8560036924712169029644) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 9076743924857162055706) (lf 134704738771155) (lf 134704738771155)) (lf 9372058511608756486326)) (node (node (lf 118209782145159) (lf 8043618181331607306286) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107357) (lf 7748371179367729233934) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 9224263840848648126502) (lf 67626341195859) (lf 67626341195859)) (lf 3424537)) (node (node (lf 7010483411371519295630) (lf 88521021014036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007083520135) (lf 1044925280483049492) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827033) (lf 9003074072938827055186) (lf 1827033) (lf 1827033)) (lf 981891931620196380)) (node (node (lf 7315234853) (lf 1044946175029739594) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629957) (lf 8560036930209727168534) (lf 130306960629957) (lf 130306960629957)) (lf 8523751471) (lf 9372026932528314974224)))) (node (node (node (node (lf 1170973288927756300) (lf 8043744270026546003992) (lf 1170973288927756300) (lf 1170973288927756300)) (node (lf 3154436111) (lf 882782497342128140) (lf 3154436111) (lf 3154436111)) (node (lf 122609439694991) (lf 8707773012386257649686) (lf 122609439694991) (lf 122609439694991)) (lf 16443662547)) (node (node (lf 113811198828687) (lf 7896017198347805163550) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 9224281840953506480140) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 7748515306650433257508) (lf 119311441748167) (lf 119311441748167)) (lf 69277487677498)) (node (node (lf 50031738724379) (lf 8043735281518988918842) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 9224254820455253835790) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 7748524331441874059332) (lf 138003407790235) (lf 138003407790235)) (lf 3408193)) (node (node (lf 12080971941) (lf 882794047985975322) (lf 12080971941) (lf 12080971941)) (node (lf 14027399365) (lf 1107993268392067092) (lf 14027399365) (lf 14027399365)) (lf 16577781959) (lf 1117009268907638868))) (node (node (node (lf 92369178460294) (lf 9150296715071022415900) (lf 92369178460294) (lf 92369178460294)) (node (lf 11879702697) (lf 8559964867118130970636) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 7231871359099246788634) (lf 14027432137) (lf 14027432137)) (lf 16712114357)) (node (node (lf 11879456909) (lf 8043699237328807100446) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 909805195020632078) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 9076707901557701165092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 137454792966332)) (node (node (lf 51129237069845) (lf 725157614727577612) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515697) (lf 9076897040647423164430) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 9076843027138708570180) (lf 14832804045) (lf 14832804045)) (lf 3375457)) (node (node (lf 1035927981531652230) (lf 882795695575695396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221707) (lf 1108000964973576212) (lf 120410282221707) (lf 120410282221707)) (lf 132506789159081) (lf 6862900443329807499280))) (node (node (node (lf 24740957921293) (lf 6862999529118679597084) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266796671122) (lf 7305649320498383061004) (lf 102266796671122) (lf 102266796671122)) (node (lf 8929206032956583854226) (lf 7748524308352129875994) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905775440055)) (node (node (lf 1237015) (lf 7600842279266732589100) (lf 1237015) (lf 1237015)) (node (lf 16845889723) (lf 6125012664882062114830) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 7748515307749944885286) (lf 14564384921) (lf 14564384921)) (lf 3457285)) (node (node (lf 52231030431771) (lf 725162012908371982) (lf 52231030431771) (lf 52231030431771)) (node (lf 112163609419970) (lf 909811792090447892) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587351) (lf 9224317901636362715206) (lf 17114587351) (lf 17114587351)) (lf 3539321)) (node (node (lf 12416524453) (lf 891820483057057825) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 7231862349700968775702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315488812) (lf 8043564121643404345360))) (node (node (node (lf 25840603766799) (lf 8855419025868775440412) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 9224119711366920847372) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 9224416956638909235226) (lf 134704738771141) (lf 134704738771141)) (lf 66528440295481)) (node (node (lf 7896026202252887867526) (lf 8043708253324154880046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548469) (lf 9224110705267177717774) (lf 1548469) (lf 1548469)) (node (lf 50033349713947) (lf 9002920926362240368678) (lf 50033349713947) (lf 50033349713947)) (lf 3375389)) (node (node (lf 8191210140627843072142) (lf 107762944606228) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 1125990074983677972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 9224480052113669275756) (lf 1810641) (lf 1810641)) (lf 981891931754414110)) (node (node (lf 97318390243469) (lf 1108000967859552338) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 9224119716864478986262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8456634414) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 1597575) (lf 6641539518842936737816) (lf 1597575) (lf 1597575)) (node (lf 846773498580074636) (lf 6124958620587021942796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 8707745990788493377558) (lf 5302214727) (lf 5302214727)) (lf 7584194641)) (node (node (lf 42884040736783) (lf 6862963501421172195358) (lf 42884040736783) (lf 42884040736783)) (node (lf 65424633159703) (lf 8707745985290935238668) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109380) (lf 7231871364596804927524) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136905775456473)) (node (node (lf 10330428900450345598996) (lf 8855419035764380090414) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228341807) (lf 8560036925811680657422) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 9002956955159259398182) (lf 138003542139091) (lf 138003542139091)) (lf 3473695)) (node (node (lf 270353) (lf 137449758998548) (lf 270353) (lf 270353)) (node (lf 12101460473106039095364) (lf 1044926379994693652) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 999920078052524192) (lf 981891932828155950))) (node (node (node (lf 10134610055) (lf 6420178592157042720796) (lf 10134610055) (lf 10134610055)) (node (lf 96768768655502) (lf 1062926485121302540) (lf 96768768655502) (lf 96768768655502)) (node (lf 999913480378728590) (lf 9002956946363166375958) (lf 999913480378728590) (lf 999913480378728590)) (lf 16846315731)) (node (node (lf 7600842271574581174406) (lf 7379535385880762466334) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639543) (lf 8707908114877520871436) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 9224254832549881741348) (lf 122609976631495) (lf 122609976631495)) (lf 140204578791643)) (node (node (lf 120407060603027) (lf 9371927886321861476428) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 9002902898769591320590) (lf 516145) (lf 516145)) (node (lf 9224362949183415074970) (lf 9224263857341322543172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 3624206375) (lf 945844442769276954) (lf 3624206375) (lf 3624206375)) (node (lf 15638143177) (lf 1062958370958917652) (lf 15638143177) (lf 15638143177)) (lf 66528037642313) (lf 7600743184681767469072))) (node (node (node (lf 9597722763) (lf 6862963500321660567580) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 6125012663782550487052) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 8707610884998695272474) (lf 16174948497) (lf 16174948497)) (lf 69827109511255)) (node (node (lf 14161207443) (lf 9371873817837565493278) (lf 14161207443) (lf 14161207443)) (node (lf 4094124059) (lf 1125977980355641358) (lf 4094124059) (lf 4094124059)) (node (lf 1777753) (lf 9076743930354720194596) (lf 1777753) (lf 1777753)) (lf 8523800671)) (node (node (lf 121506572230797) (lf 738678858970333196) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 882787994900283412) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 9224480030123436720196) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 10920940896786848227364) (lf 945846092506480676) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8634004080183119200394) (lf 6125012669280108625942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1117020816129196200) (lf 8855148803294062952464))) (node (node (node (lf 95117487743115) (lf 7379535384781250838556) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 9002749775282748817420) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 9224263834251578359834) (lf 51132995624981) (lf 51132995624981)) (lf 140204310192311)) (node (node (lf 387339256781275159) (lf 8855401020266358947884) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 4094124085) (lf 8559982882616152113166) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9224254833649393369126) (lf 14564270233) (lf 14564270233)) (lf 3408145)) (node (node (lf 105014032031895) (lf 891801246435426318) (lf 105014032031895) (lf 105014032031895)) (node (lf 47284235075655) (lf 1107970178647539732) (lf 47284235075655) (lf 47284235075655)) (node (lf 778333) (lf 9224471024023693590598) (lf 778333) (lf 778333)) (lf 927848735286345744)) (node (node (lf 3892690988) (lf 945863684692525124) (lf 3892690988) (lf 3892690988)) (node (lf 130305886871749) (lf 8707601875600417259542) (lf 130305886871749) (lf 130305886871749)) (lf 15906726061) (lf 7896044212248988041232)))) (node (node (node (node (lf 106662426919046) (lf 7600842268271616311320) (lf 106662426919046) (lf 106662426919046)) (node (lf 1062952877763625100) (lf 8707502790911056789516) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5302181903) (lf 7453376400973216923670) (lf 5302181903) (lf 5302181903)) (lf 132506990739664)) (node (node (lf 113809185431687) (lf 9371720695450234617886) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107859607) (lf 7748524300655548481548) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 8560036937906308562980) (lf 48934106587207) (lf 48934106587207)) (lf 1121531562716496056)) (node (node (lf 12416393367) (lf 8043618184630142189620) (lf 12416393367) (lf 12416393367)) (node (lf 4228243487) (lf 9224119712466432475150) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 9003056034351061729318) (lf 122610245066955) (lf 122610245066955)) (lf 3522857)) (node (node (lf 1319057) (lf 1044923634303172630) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 1125991174495322132) (lf 119310502125765) (lf 119310502125765)) (lf 1990891) (lf 927851487487967304))) (node (node (node (lf 13355901063) (lf 7379409283991684235292) (lf 13355901063) (lf 13355901063)) (node (lf 3288719405) (lf 5682272791614206427148) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 7453223280784909303834) (lf 7583965257) (lf 7583965257)) (lf 8054022228)) (node (node (lf 10035389090458612408334) (lf 7896044219945569435678) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 9224479999337111142412) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 8707755005684329529380) (lf 118211661586583) (lf 118211661586583)) (lf 16846332141)) (node (node (lf 8043618172539944263826) (lf 9372026973210245202010) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564861) (lf 9002920913168100835342) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 9002920942854914785348) (lf 6241869853) (lf 6241869853)) (lf 3490121)) (node (node (lf 127005875314855) (lf 1107974029354909722) (lf 127005875314855) (lf 127005875314855)) (node (lf 49483258363979) (lf 945866977925742612) (lf 49483258363979) (lf 49483258363979)) (lf 61579698176040) (lf 6346382602065745772560))) (node (node (node (lf 13624270987) (lf 8043555121041219354652) (lf 13624270987) (lf 13624270987)) (node (lf 12550856885) (lf 7748326142271943819276) (lf 12550856885) (lf 12550856885)) (node (lf 6040485971) (lf 7305793443383040573466) (lf 6040485971) (lf 6040485971)) (lf 65978684325942)) (node (node (lf 1946361877) (lf 9150566932148176764958) (lf 1946361877) (lf 1946361877)) (node (lf 8254906427) (lf 7231799294908138962958) (lf 8254906427) (lf 8254906427)) (node (lf 5973385241) (lf 9224416962136467374116) (lf 5973385241) (lf 5973385241)) (lf 140204511772862)) (node (node (lf 990895282853224588) (lf 909815644810723340) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 46734412161093) (lf 1098960780235292692) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 9002920943954426413126) (lf 8523604055) (lf 8523604055)) (lf 3506545)) (node (node (lf 128104447402149) (lf 1098968477689872420) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 7748326147769501958166) (lf 59928820162635) (lf 59928820162635)) (lf 16846250187) (lf 7527046280379342618640))) (node (node (node (lf 112711552868493) (lf 8043618171436002656284) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 7305658327697637818380) (lf 12416622757) (lf 12416622757)) (node (lf 64327135043605) (lf 9002920919765170602010) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957968232630)) (node (node (lf 118209782161559) (lf 9371765740242601426990) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 7231862345302922264590) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978131) (lf 8707755006783841157158) (lf 67626206978131) (lf 67626206978131)) (lf 3522833)) (node (node (lf 122606218043535) (lf 1098966829294845966) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 891802890870751252) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 9224416983027188301898) (lf 1056857) (lf 1056857)) (lf 878288799225069596)) (node (node (lf 1417261) (lf 1107994370789785670) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 7305658333195195957270) (lf 130305886871693) (lf 130305886871693)) (lf 15906480301) (lf 8043708236831480463376)))) (node (node (node (node (lf 303125) (lf 7896026202248525037592) (lf 303125) (lf 303125)) (node (lf 385063) (lf 693631310173995020) (lf 385063) (lf 385063)) (node (lf 114912858267791) (lf 9076689879462610255894) (lf 114912858267791) (lf 114912858267791)) (lf 1085497268139327664)) (node (node (lf 113810124955787) (lf 8855220868584682405918) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 9224263826554996965388) (lf 16577454263) (lf 16577454263)) (node (lf 47834326425623) (lf 9224119724561060380708) (lf 47834326425623) (lf 47834326425623)) (lf 8456724570)) (node (node (lf 1269787) (lf 8043681238323460374586) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 8560172033800502018062) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 9224471006431507546150) (lf 138003407855819) (lf 138003407855819)) (lf 3506491)) (node (node (lf 99517413531813) (lf 738678859909857306) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 1044942872669356052) (lf 14564270279) (lf 14564270279)) (lf 16577798375) (lf 963883583041880142))) (node (node (node (lf 11342651537) (lf 7895918118056491204636) (lf 11342651537) (lf 11342651537)) (node (lf 3288670225) (lf 7305586270103599759372) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 9002749782979330211866) (lf 14027448521) (lf 14027448521)) (lf 16443662549)) (node (node (lf 114908697059469) (lf 9371783745845017919518) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 747675606019375118) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068439) (lf 7748542328248197529636) (lf 135804653068439) (lf 135804653068439)) (lf 137455329968348)) (node (node (lf 1286173) (lf 88521021857818) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9224317870850037137422) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 8707809066472044118084) (lf 14832853197) (lf 14832853197)) (lf 3539285)) (node (node (lf 1035927981531660455) (lf 747687706754334756) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 1126010965704917012) (lf 120410416455883) (lf 120410416455883)) (lf 128108608430249) (lf 8043483056850111528976))) (node (node (node (lf 1946296333) (lf 7527055294175667142684) (lf 1946296333) (lf 1946296333)) (node (lf 12550856851) (lf 9076491715581447454732) (lf 12550856851) (lf 12550856851)) (node (lf 8929206034056162730178) (lf 9076680874462378754074) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140204444672231)) (node (node (lf 46732801155093) (lf 9371927866530652176424) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 9076473702282449567758) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 9224480012531250675748) (lf 14564384981) (lf 14564384981)) (lf 1056889)) (node (node (lf 52228882915351) (lf 1107974028415385612) (lf 52228882915351) (lf 52228882915351)) (node (lf 46184589230149) (lf 747682203089190932) (lf 46184589230149) (lf 46184589230149)) (node (lf 17114587355) (lf 8707809067571555745862) (lf 17114587355) (lf 17114587355)) (lf 3449251)) (node (node (lf 15637749927) (lf 909818394999078950) (lf 15637749927) (lf 15637749927)) (node (lf 59928551710733) (lf 9076491721079005593622) (lf 59928551710733) (lf 59928551710733)) (lf 7517085772) (lf 9371720687753653223440))) (node (node (node (lf 918828892453707914) (lf 8043699236229295472668) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443154597) (lf 8707610877302113878028) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 8707908122574102265882) (lf 121510330785989) (lf 121510330785989)) (lf 2039929)) (node (node (lf 6715326495144419672198) (lf 8855274920576303972398) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548475) (lf 8560027918612425900046) (lf 1548475) (lf 1548475)) (node (lf 52232909905947) (lf 7748542329347709157414) (lf 52232909905947) (lf 52232909905947)) (lf 3473689)) (node (node (lf 8191075032088930599054) (lf 90162369667092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127008023109831) (lf 1062939679260966932) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 9076861049233799479378) (lf 1827025) (lf 1827025)) (lf 878304192522305566)) (node (node (lf 7315365933) (lf 1062960573539254346) (lf 7315365933) (lf 7315365933)) (node (lf 121509793800333) (lf 8707610882799672016918) (lf 121509793800333) (lf 121509793800333)) (lf 7583948847) (lf 5829873772398985314328)))) (node (node (node (node (lf 1171591) (lf 9371909843336049639448) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 891789696731086860) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 9076707893861119770646) (lf 122609439662223) (lf 122609439662223)) (lf 2007283)) (node (node (lf 6420178585566483398790) (lf 8043591150937750011934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322663) (lf 8560235083095773691916) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 8560172045895129923620) (lf 135804250415315) (lf 135804250415315)) (lf 17114816755)) (node (node (lf 50031738740763) (lf 9371909862027747311674) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 7453376396575170412558) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 8560181070686570725444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440961)) (node (node (lf 12081004709) (lf 882790198017556506) (lf 12081004709) (lf 12081004709)) (node (lf 128107668906181) (lf 1126007667169984532) (lf 128107668906181) (lf 128107668906181)) (lf 16577781927) (lf 981902379597906006))) (node (node (node (lf 109961364504710) (lf 9371657643955939688476) (lf 109961364504710) (lf 109961364504710)) (node (lf 11879702673) (lf 8707538819708075819020) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 7305658335394219212826) (lf 16174948557) (lf 16174948557)) (lf 136905641074869)) (node (node (lf 14026940557) (lf 8855355976573503766558) (lf 14026940557) (lf 14026940557)) (node (lf 12416524441) (lf 945833992576466958) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571222) (lf 9224281854147646013476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 134156258083004)) (node (node (lf 33537051025421) (lf 88520081440780) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 9224470993237368012814) (lf 1515681) (lf 1515681)) (node (lf 1810645) (lf 9224416979728653418564) (lf 1810645) (lf 1810645)) (lf 3408225)) (node (node (lf 1384489) (lf 891802890870751265) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 1126015363751493652) (lf 129207314800843) (lf 129207314800843)) (lf 136904835670185) (lf 7526983229984559317008))) (node (node (node (lf 42333143965709) (lf 8043591149838238384156) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053390700724) (lf 7453223273088327909388) (lf 133053390700724) (lf 133053390700724)) (node (lf 8929206034056095482002) (lf 8560181047596826542106) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775308983)) (node (node (lf 30238650343447) (lf 8855220876281263800364) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610971) (lf 7231817309306648477710) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 8560172046994641551398) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 725164211931660302) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561655931074) (lf 945840589646282772) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038111) (lf 8707908146763358076998) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 15637749925) (lf 891820489163980868) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 7305649325995941199894) (lf 114912724082885) (lf 114912724082885)) (lf 16175177963) (lf 8855220860888101011472))) (node (node (node (lf 43432789811215) (lf 9150566931048665137180) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 7305793435686459179020) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 9076861018447473901594) (lf 134705007206597) (lf 134705007206597)) (lf 113643749955258445950812216)) (node (node (lf 7896026205551489900678) (lf 9150512897748741242926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 7231871352502177021966) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 9076707902657212792870) (lf 67626072694811) (lf 67626072694811)) (lf 3391773)) (node (node (lf 1318945) (lf 108862456250388) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 882796790993436692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1810593) (lf 954870334661230632)) (node (node (lf 130304007577765) (lf 1126015366369067090) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 7305793441184017317910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7516831790) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 1204363) (lf 6862900447727854010392) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025444) (lf 7231763265011608305676) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 43435743043599) (lf 9002893895968383074326) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279994892218925104)) (node (node (lf 87420906365067) (lf 7527046288075924013086) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639143) (lf 9076680866765797359628) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269653364932) (lf 7305658340891777351716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775456441)) (node (node (lf 84628054252200188107210772) (lf 9371927869829187059758) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 8707610878401625505806) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 9076743931454231822374) (lf 121510733439131) (lf 121510733439131)) (lf 3490079)) (node (node (lf 1319071) (lf 725164212468531222) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321030) (lf 1062940778772611092) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1925351) (lf 963877534855512118))) (node (node (node (lf 11208351879) (lf 6641539521041959993372) (lf 11208351879) (lf 11208351879)) (node (lf 104465417232526) (lf 1098955282677137420) (lf 104465417232526) (lf 104465417232526)) (node (lf 999913480378695822) (lf 6125057707475405668378) (lf 999913480378695822) (lf 999913480378695822)) (lf 2056435)) (node (node (lf 7600842271574514024582) (lf 7527109338470707314718) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639449) (lf 9076842996352382992396) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 7453376408669798318116) (lf 135804653068499) (lf 135804653068499)) (lf 140204578791611)) (node (node (lf 120409073901723) (lf 9150548944137946316878) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 9076689875064563744782) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 7748542345840383574084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375433)) (node (node (lf 3624255527) (lf 1044923634571608090) (lf 3624255527) (lf 3624255527)) (node (lf 8560262142083443769540) (lf 1098987168514752532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 66528037642281) (lf 7895891089861657165840))) (node (node (node (lf 10403029131) (lf 7527046286976412385308) (lf 10403029131) (lf 10403029131)) (node (lf 11879653521) (lf 7231817308207136849932) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 9002758790178584969242) (lf 1728595) (lf 1728595)) (lf 69827109511223)) (node (node (lf 1269907) (lf 8043735266125826129950) (lf 1269907) (lf 1269907)) (node (lf 8254890043) (lf 5682272792713718054926) (lf 8254890043) (lf 8254890043)) (node (lf 5973401625) (lf 9224317882944665042980) (lf 5973401625) (lf 5973401625)) (lf 8523800639)) (node (node (lf 846764701413228684) (lf 747686058225090572) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663171) (lf 891795194289242132) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 7748542346939895201862) (lf 6376087631) (lf 6376087631)) (lf 3539297)) (node (node (lf 97318121824421) (lf 945846090358997028) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058123378647646346) (lf 7231817313704694988822) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1117024664621220008) (lf 9371657637358869921808))) (node (node (node (lf 112709673787531) (lf 7527109337371195686940) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661720085) (lf 9076536751577721241612) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158341) (lf 7748542322750639390746) (lf 64327135158341) (lf 64327135158341)) (lf 135805189939383)) (node (node (lf 47282624118807) (lf 9150548925446248644652) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094124077) (lf 9002704740385986658318) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 7453376409769309945894) (lf 16711884953) (lf 16711884953)) (lf 3440913)) (node (node (lf 105014032031887) (lf 909815644944941070) (lf 105014032031887) (lf 105014032031887)) (node (lf 5235081287) (lf 1125984577425457172) (lf 5235081287) (lf 5235081287)) (node (lf 778329) (lf 9224480031222948347974) (lf 778329) (lf 778329)) (lf 981891930814890000)) (node (node (lf 376876) (lf 945863682545041476) (lf 376876) (lf 376876)) (node (lf 112713566560397) (lf 9076536757075279380502) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933) (lf 8043618164838932889616)))) (node (node (node (node (lf 172045) (lf 8855220865286147522584) (lf 172045) (lf 172045)) (node (lf 8707709976289488437388) (lf 9002650696090946486284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989263) (lf 8560181045397803286550) (lf 6375989263) (lf 6375989263)) (lf 132506990739632)) (node (node (lf 96217938927759) (lf 6862972508620426952734) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 8560181039900245147660) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254355) (lf 8707610890496253411364) (lf 65426915254355) (lf 65426915254355)) (lf 1121530463204868280)) (node (node (lf 14563877015) (lf 8043618185729653817398) (lf 14563877015) (lf 14563877015)) (node (lf 8523341855) (lf 7305793436785970806798) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 9076843010646034153510) (lf 138003676356819) (lf 138003676356819)) (lf 3391789)) (node (node (lf 1351717) (lf 1062938032812687382) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 891820483057057812) (lf 128106595147973) (lf 128106595147973)) (lf 1925315) (lf 927853686511222860))) (node (node (node (lf 13356032135) (lf 7526983236581629083676) (lf 13356032135) (lf 13356032135)) (node (lf 3288719377) (lf 6051207673089068548108) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 7748371185964799000602) (lf 5436416017) (lf 5436416017)) (lf 8054022196)) (node (node (lf 10035389090458612408332) (lf 8043618172535514284062) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639157) (lf 675618010907705358) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 9002902910864219226148) (lf 135804116164759) (lf 135804116164759)) (lf 16846266589)) (node (node (lf 8043618172539944263818) (lf 9372063002007264231514) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564857) (lf 8560235084195285319694) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 9076707919149887209540) (lf 6241820701) (lf 6241820701)) (lf 3539273)) (node (node (lf 100617059360903) (lf 1125988427864424474) (lf 100617059360903) (lf 100617059360903)) (node (lf 5235114059) (lf 1062960569982205972) (lf 5235114059) (lf 5235114059)) (lf 65977744687144) (lf 6420169578360718196752))) (node (node (node (lf 13624369291) (lf 8855211860285916020764) (lf 13624369291) (lf 13624369291)) (node (lf 12282405011) (lf 8559982881516640485388) (lf 12282405011) (lf 12282405011)) (node (lf 6040502355) (lf 7453367395972985421850) (lf 6040502355) (lf 6040502355)) (lf 69277219209270)) (node (node (lf 29139004497941) (lf 9371927861033094037534) (lf 29139004497941) (lf 29139004497941)) (node (lf 8254873627) (lf 7305586271203111387150) (lf 8254873627) (lf 8254873627)) (node (lf 8120901705) (lf 9076861023945032040484) (lf 8120901705) (lf 8120901705)) (lf 140204511576254)) (node (node (lf 1302559) (lf 945844441829752844) (lf 1302559) (lf 1302559)) (node (lf 5167980613) (lf 1107967979624251412) (lf 5167980613) (lf 5167980613)) (node (lf 8523603999) (lf 9076707920249398837318) (lf 8523603999) (lf 8523603999)) (lf 3539313)) (node (node (lf 11879653543) (lf 882796790993436705) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710789) (lf 8559982887014198624278) (lf 59928551710789) (lf 59928551710789)) (lf 137454793089226) (lf 7600833256674315042832))) (node (node (node (lf 774704907479523466) (lf 8855274910680699322396) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443187381) (lf 7453232280287582666764) (lf 16443187381) (lf 16443187381)) (node (lf 102762974726248130400632852) (lf 9076707896060143026202) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9150697582724241866934)) (node (node (lf 100615985488007) (lf 7600896323561772761134) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685107381) (lf 7305649321597894688782) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 9002902911963730853926) (lf 67626206978075) (lf 67626206978075)) (lf 3375385)) (node (node (lf 122608365592727) (lf 1107974028549603342) (lf 122608365592727) (lf 122608365592727)) (node (lf 127007486189767) (lf 909817289648668692) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 9076861044835752968266) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 878304192388087836)) (node (node (lf 7315267629) (lf 1126008769299300422) (lf 7315267629) (lf 7315267629)) (node (lf 130306155323589) (lf 7453232285785140805654) (lf 130306155323589) (lf 130306155323589)) (lf 1080994218401956012) (lf 8043735258429244735504)))) (node (node (node (node (lf 565269) (lf 8043618169236979400728) (lf 565269) (lf 565269)) (node (lf 516143) (lf 738667307118788620) (lf 516143) (lf 516143)) (node (lf 122609439695047) (lf 9224263832052555104278) (lf 122609439695047) (lf 122609439695047)) (lf 16577896691)) (node (node (lf 113811198697611) (lf 9371729702649489375262) (lf 113811198697611) (lf 113811198697611)) (node (lf 12282290327) (lf 8560199054298754662412) (lf 12282290327) (lf 12282290327)) (node (lf 65426781003799) (lf 7305793448880598712356) (lf 65426781003799) (lf 65426781003799)) (lf 8456724538)) (node (node (lf 32437673631771) (lf 8043699252721969889338) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 9002893891570336563214) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 9224480013630762303526) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 98967590600869) (lf 747686059164614682) (lf 98967590600869) (lf 98967590600869)) (node (lf 15638012103) (lf 1062957271447273492) (lf 15638012103) (lf 15638012103)) (lf 15638257863) (lf 981897981551394894))) (node (node (node (lf 13490135185) (lf 8043492070646436053020) (lf 13490135185) (lf 13490135185)) (node (lf 7583703057) (lf 7453160222693544607756) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9076536759274302636058) (lf 16174948559) (lf 16174948559)) (lf 16443662517)) (node (node (lf 11879456911) (lf 8043681222930297585694) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 882783596853755918) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 8560199067492894195748) (lf 135804116066455) (lf 135804116066455)) (lf 137455329968316)) (node (node (lf 15944730714125) (lf 134151224172660) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 9003056021156922195982) (lf 1548465) (lf 1548465)) (node (lf 1810651) (lf 9076743947946906239044) (lf 1810651) (lf 1810651)) (lf 3359067)) (node (node (lf 1035923583082487942) (lf 882795691481792545) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129206509478091) (lf 1044950569250865172) (lf 129206509478091) (lf 129206509478091)) (lf 136905372803273) (lf 9371648630159615164432))) (node (node (node (lf 3020038157) (lf 7600842270470639566876) (lf 3020038157) (lf 3020038157)) (node (lf 16308986039) (lf 6125057699778824273932) (lf 16308986039) (lf 16308986039)) (node (lf 8043744303020015894674) (lf 9224254827052323602458) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204444672215)) (node (node (lf 3557007381) (lf 6862972516317008347180) (lf 3557007381) (lf 3557007381)) (node (lf 138001394393243) (lf 9224047654872394416142) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 7305793449980110340134) (lf 14564384969) (lf 14564384969)) (lf 1056881)) (node (node (lf 34636696870927) (lf 1125988426924900364) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 882790193923571732) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 9002956972751445442630) (lf 14967070879) (lf 14967070879)) (lf 3473785)) (node (node (lf 11879653541) (lf 945847192018108454) (lf 11879653541) (lf 11879653541)) (node (lf 59928551661581) (lf 9224065673668950442006) (lf 59928551661581) (lf 59928551661581)) (lf 7517085740) (lf 7527055287578597376016))) (node (node (node (lf 918828892453732493) (lf 8043735265026314502172) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025317) (lf 9002758782482003574796) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 9003056027753991962650) (lf 134705007206611) (lf 134705007206611)) (lf 66528440393833)) (node (node (lf 7895918115861830975622) (lf 9371783754641110941742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 8707601871202370748430) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 8560199068592405823526) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 90170758299668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489772093634) (lf 1098968476816801812) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 9076861061328427384936) (lf 1826977) (lf 1826977)) (lf 927848736225869854)) (node (node (lf 7315234829) (lf 1107996569813041226) (lf 7315234829) (lf 7315234829)) (node (lf 130305886822541) (lf 9002758787979561713686) (lf 130305886822541) (lf 130305886822541)) (lf 8523472943) (lf 6420169582758764707864)))) (node (node (node (node (lf 1237127) (lf 9371927857734559154200) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 909804095509004300) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728646) (lf 9224281846451064619030) (lf 999913480378728646) (lf 999913480378728646)) (lf 16846348531)) (node (node (lf 7600770206283894702214) (lf 6863008537417445982238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135801968320663) (lf 8707809035685718540300) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8707745998485074772004) (lf 119311441748119) (lf 119311441748119)) (lf 17114816747)) (node (node (lf 49481915793435) (lf 8855419042361449857082) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819226783) (lf 7748524301755060109326) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 8707755023276515573828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473729)) (node (node (lf 1368103) (lf 891797393312587802) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 909835981346619412) (lf 14564270277) (lf 14564270277)) (lf 15503777959) (lf 1080983770423492698))) (node (node (node (lf 109962438246534) (lf 6862945485923151052828) (lf 109962438246534) (lf 109962438246534)) (node (lf 16174686383) (lf 9002686724887965515788) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 7453232287984164061210) (lf 14027432081) (lf 14027432081)) (lf 16443416757)) (node (node (lf 7674638256168252850316) (lf 7896134291938117009438) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 1044913185855012878) (lf 16711622825) (lf 16711622825)) (node (lf 9076770979996205891734) (lf 8560235096289913225252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 51129237069837) (lf 725162012774154252) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 693636807732150292) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 9003074065242245660740) (lf 14832803997) (lf 14832803997)) (lf 3440993)) (node (node (lf 57727112241189) (lf 891802894830452772) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 1099008059235991572) (lf 120410416439435) (lf 120410416439435)) (lf 1117024664621465800) (lf 7600770206279531741200))) (node (node (node (lf 42334217707533) (lf 6863008536317934354460) (lf 42334217707533) (lf 42334217707533)) (node (lf 133053122248850) (lf 7748371178268217606156) (lf 133053122248850) (lf 133053122248850)) (node (lf 1744981) (lf 8707755000186771390490) (lf 1744981) (lf 1744981)) (lf 140204310421719)) (node (node (lf 47830836387863) (lf 8043618180232095678508) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845856923) (lf 7305604285601620901902) (lf 16845856923) (lf 16845856923)) (node (lf 16711885013) (lf 8707745999584586399782) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 738678859104550926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924366530) (lf 1044919782924828692) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587343) (lf 9076843028238220197958) (lf 17114587343) (lf 17114587343)) (lf 3359103)) (node (node (lf 15637815465) (lf 891820487016497220) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323595) (lf 7453223278585886048278) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873101) (lf 9371729694952907980816))) (node (node (node (lf 43433863553039) (lf 9371927859933582409756) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 7453367388276404027404) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 9076897047244492931098) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643749955257345633878072)) (node (node (lf 7896026205551422750854) (lf 9371873826633658515502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548461) (lf 7305658328797149446158) (lf 1548461) (lf 1548461)) (node (lf 67626072629275) (lf 9224281855247157641254) (lf 67626072629275) (lf 67626072629275)) (lf 3473693)) (node (node (lf 270367) (lf 111061479538708) (lf 270367) (lf 270367)) (node (lf 8486466157489704943750) (lf 891803990382395412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1777873) (lf 954870334929666092)) (node (node (lf 103915460010125) (lf 639588114242846732) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 7453367393773962166294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8456355886) (lf 8855139800492854706200))))))
set_option maxRecDepth 524288 in
private def p31191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcae390832a8db71c7c195401b8db6006a0bfc3431b0505760bf815c82bf05fc0af40ad830a02b20b0c17f02c139ee0c68e829cdf063473d4e6b869239ba732c18b1cc937fe1788dfe9cb3061472c4e238dae388a6fdc3431bf50d6e1a1835a817f063405f4149831205220a3c189028d0f161a383c482f7061c0bd4177830e05da1afc34306bd11661a4845888af0d2422b4455869211521acc34306b10df61a2837c86f30d141bc437b868a0dea22dc34908b511761a4845c87830d1c1e043c9868e0f22089c18b02250f0e1a383c2878f0d1c1e34d81818a36020bac18702e905e60c381788ddb0d0c3764753831639aa092c53902491c263aa87088e470cac2b787530e453bae0f981e69dd313ec1d947198e320caa773c32b0e4a1c8a772c163013d3b8e014837e9dc3011405880729dbf2f746158edd8182058c70e4ea18162027a214c0b10139108e0258ea0845710a42ba8422844b0894198822a9db705444484ed98c36164a76bc40d06d53b5624a836a9da710346da4ed18c4a164a75ac02b1d6903fe01580fe9d9f007c7214ecd87060d52765c02300193b26010800c9d8f19dc3264ec58a2e0f22761c02d00193b060de81a29d7f13a42274ebd88020daa75dc6c10d353ae627f83b29d6f13f42274eb1804a3ac275ac29701fd240e25c849312053ace24c836a9d6303040b180fe9d5f03046c44ead89fa3aae24a844e9d5317cc0f54ea7842a069a752c493089d3a8e36085fe9d4300940b180a69d3f0b0c0f54e9d89d20eca091c0710246027274dc2cf03d53a662c5835a9d2f08640f54e958432384a749c27d1b451f762f887dd00fa2252748c4e91d1f102c1d94e8d8b3e107a745c3cb075d1fa610881e68faf1f5c3f480810f791f6e74487c301021f6a744c07d00fe224a743c4ff07613a160c080d10552042a31ac6350b253a0e12180be9d0315543684e7f8ab612e2381c15f0e061d8437186fb01560ca40a04e7d887614d42c24e7b888602fa73cc63f1cef14f435c4e75857618ec345414d83120532739c243041539c600f80fe9cdf188c065845c9cdb187c2ca8dd89cd703b41598e649cd315c42ba83fc8fe7135c2ac87df886a1612118c025013908be11787df04621fca117c237045e2422733c18105da016c0a14e6589b6044a731c01d016e075c01f42ab85560712730c3e71cbf01240384e5d8192390272dc74d0dd71d143754e59846e10c40554e3780963612216c42d0b4a133c71b4e578c2e39562ca85928b6b16d42c94e53895a03da728c1cb0331393e1a2839106b51c063a287009c9b185c2c94e4987220102439ce4910fe21cc08e883c9c93392445a81191245392e1ab83fe9b9337243034e498236045c46747d5859e07a23dbce490f6e018c3ea4e4980ba017c4284e47868a0e441ae4e45872200f20e0c1c10dea1c2e3a5870a8de3060c3784e4381823906023800c8e3b0cac084871d0de71d54379470f8e3a0caa372c70f0eba1b9271fc183021602bc71ec6f30eaa1b9a6f7c1810232152c6f781408def1d1437b4e35809a38d2374c56f0de61d5439f46dd8dba1ba271dc7610e051bc608586f1028538e60e5819a8dfb019400646ed87420d6a370c6e10dd91bc637e875d0de11d2636e87489c6f19fc1c487570e571d2c39540318062003271ac027001938c671883889c67063c13d4e3186961222386c6e10e1938be0ee81989c5b06541034e2b818636a2714c04f0019389e063800c9c4b01a40064e23846e10c43034e21858607a237cc6e10df1387e31382df018e098a70ec04b0265386e16f81289c3300b41bf4e1781923856025800c9c2707b40f34e118abe1612707c5b90d1d0dfe1a2837e9c1b011c0394e0b85f2052e0c4814a824b0be40c48125029538261a484ba9c0f06a41144e059bea147a701c07f00fa200a700c6190b2537fe11c820a825f1374241412d825e001c0964671868610d42a98dfb0ce216141da84dd06bd37f62bb83409bf714cc29a835e9bf3202403d880c8e371c6c1954df78c0617f2338c4350ce216126fac45708b218942914df386860d72338c38d084119b633685890ce137c6023806e8ea71b843a346d98db21d4a6f7c56f0dfa1d7439e47438d46148a36fc6df0e8615ba3afc7610ebd37b666384fb19791c463ae87109bd70b6c313829104b937a616d82911bcf189c1314de58b7a1a3a6f1c5c90bdd37864a283409bbf090417b81950409377630f85929bb716642c94dd98b92164a6ebc979068137562a086bc9ba70f2c03b4dd18b3e164a0ffc31305c107ee0ff81fb068105ce0c3831502e5373e1a185929b9b12541b447138ec21c4a6e5c0cb16e10dde1a283769b930cac3a4874b0e3d371e36b85d69b8b0d0c1c783769b87188c2c94dc18426079a6dfc21303d536f600e809e9b7710041d94db9880e0eca6dbc38106cd36d6249836a9b67119c2264db18c4e164a6d7c34707ce0d7a6d6c137023d36ae245844e9b53007c0064da7871e16fa6d2c21503cd368e10d81a69b4306fc0d24d9f816200746cec0450141366e1e583b09b2f01146cb4d99880a0eca6cbc02900193656065800c9b27011405880a09b23032c1314d8f880a17f26c6c2850349362e0618d89804a00326c3c0451b0b00740064d83808a00326c0c58f0b1a12b422e4d7f880a0daa6bec21503d5) (ReplayFast.packedGroup 6 0x35fc5c74f998422167c0178f83837609f47dc4f0b83e6079c2fa83cf0422122c2498f0b1f4e3472785c59f005e0df40db8381037a3ed400a8f0a9e7f07cc0f385f507961bb40f981e70bea0f2c79f81f303ce07a41618f99069617d41ea83cb0432371c2788493091e125c010835f08be113427484fb1f7a3e0c2eb8603181d3ef662e899f0d8d3e66108859f005e06ec13e8f9909163ee632785f30bad3ed630185ac9f1700842cc81d5036d26d60e881b692eb04ac0c481450b091cae235844a8e27166401789b088c30e846f9438589f61132141c02f1f0109fe4da838508c21cac34882151f6e3ed43ae83af03ce07ac0f781f50baa1b5c2f8864f050609fc16887131f161c6400b89749f6b125c24582151f72008c1d883af03d613a427d840108160b0c1bf85971f5526d623083850e563e1c1e789b71376122c249848f092e124464b86c717b63274016859713630e5c1be473b850a039a395cf8d08c30e147da89b1136a32141e78f770812100c39583b117b213ac24b844b08c2119c39d86d90baa180c2f8864f0c960a0433f4fb5870a07cc0f38fb50be93eee2498f7a9f6b0f3c302c01516f90e161c28f8d0c0a3ed47c38fb9842a0ebc2028f8f1dbd3ed630282150926125c7da8edf875e0ec40f5840b09d213ec1618edf15dd3ede30185d49f6b124c4df89bd0922123c1a583cb0d8e1bb46554fb388be391a7d8c2ad0e453ebe1c5837a8c0b181410a875d03d60b0c7c383af0762100420584e90baa180c2f8864f050a3e5c7d58fad8b2e0e3c1bd4fab98622f8c76e8af49f0f08540f385d31ef217f2302c6910c091c5632485fa8c0b125c245821503ce07ac0f781f50c0a165c1c78f8106ee3e5c20087148c0b12442478fab0dae180c30285d313923e1c1d84fab8bf619240d34fa9871e0dec2008fa59d060eba7c6c1f31b490e161c28fa51f1a008c6bf8c869f4b07cc01181e71f4a08646bf801d15fd3e96249849704322fb40128afe9f4308640f343859f420e146438493080a3b147d144c988660d6a1c2cfa11f520d841a58385191a165c7d2438589e226d44d88603042e13247d386c703de07d41d783b1080613ac1c244f189e210241d944c98cf216a4264844a9f530d844da89b10696122c247849709222f647c08c8d0d8e1caa7c0c5971f011b1e3018fa7042e07bc0fa86c68e570ebc1d88401081613a427d8aeb1dee309a363c3d30e55085e10b86c70bf53e9e30185d68e570f341c2c7230e7a19ec39583850b513e7e0f38493092e086457f8f9f14da0f542fa4f9f9f3e2fb27d1c40506c93e867d08fa29f4b0e3c798837a9f4707cc0f38f410beb0ebc2fa85d89f4307cc249849703ce3d6c7cd8f9d17da29b410c8aff1f3f030c0bf4f9d8796393a7cdc1f30bb53e661c8837c9f2f00a40168ac89f0f13ac7c381a69f2b005c5b44f938032335a7c8c2131f1f0a140d34f8d8926125c643802d17b13e2e4dd89b70e311c561d984fb0e291c1e383832a9f13189c6e74715810a069c1d9830b050a13c4168815d0e0e1c527c3c28304fe1c8a7c2cc4d161e2ff476e87dd08453e0e76e80c11df628227c0c38f06f93dfe225835106d13df67908f5c9ef73ddc1b58cd69ef30eac2274f77879e0eba798c4011e613dd66f9835b09aa14ec2c24f738b8616fc15f8f7189b21a2a798c3af07963cc41ac4f6f8ec2321a7b6c01114d93dae27d8c3a9ed30e047b3c45f1be53d966148f63802e2d4a7b0c2c31ebf09f41314f5d9e6237ca7adc1f707aa176a7acc4e907613d5e6188f55802a2d7a7a9c38306d13d4622783ab06d53d3e13a819c9e9b0bec6ea4f4b89f63d261d8844d1e8f0f2c22f835e9e8b0ebc7a1c40107220dea7a0c3cb1e7f3cc41af4f3b83da3cec79ec1bd03313cee1e585d306b60e042d64f3987960d7c22f8ef09e6f19dc3184f35880e0eba794c2751e5237ac0fd819c9e6707b47284f3188be112a797c2d504c13cb668e8c5d1e570f3c16ec4fb07610b5e16b82dc9e5309dc0e4819a85bb0b741a04f278d3a164a792c31b02f53c8e2038eb29e430e041b44f1f818e390278ec493092e2f7278dc64d04fa06e40de85af0b560e042e98eef06f53c66233846b16d52dde650846916ed3c5e64b8f15802e2db2789c27d03753c4613e8e1e9e1f1d74786c3b3091610041bf4f0b879e2e52601ceaf18053c261e5845f06b13c1e00b8b729e0b0b0c781c6271e03030c14b82629dff2f8c77ec2971c3d3bee023834300193be677985da9def108c76e82111d3d3bd613a8eec9de707b40ce4ef18cee18b2777c401075d3bb631382df018e0982757c04b1d5d3b161d78e8587023a0e1e5835a9c070e44011803c9bf30f541d74df58c4e37be06182628fbb13a46dd4761802a2dfa3aec4fb089d1d56203836a8e9700545c347038e921cf20c0c1810e051d1e2fb87dc8e8b14b46f74741869237d2216c6d508591cfe7018df88e4b013c76246c9899a3a1233fc6d50cfd05060c08140828706040a1467d8da61b220c2c6d50cf902be0c280ae8157061405546078dae181a085c1830215041e0c18106820b060c08241098306042238bc7250e2d1cb63a2872c8e0f1d14383401b8e96006a399c74b0e651ca63aa87288e631d7439847378ec21cda2b7c7470add1cf63a0856e8e771cfc2b747218e7a15ba38fc73b0add)) (q (ReplayFast.packedGroup 6 0x17f420583cf07aa3f9a05ac42d016a07ac1618491075e3edc2008fad191a069c13e82851bea2f8a248c0b503ce07dc211842d0ba20f2c2e985fd0bf61004204840b07561b4c24880cb1f5a10b40bf8a61085a1744211817f128625141a5836107521b1c26286790fba16ac1c58fc6892308944af8491071e0e341c5860d1ea224123eecfe308ea3f82248ce9906f502d62118625085a084410a821915d626cc0658491075e0ec42fa840109d207dc22d8a5708ea11c46ce80b51fc112461ea817f14ad108e21680e5084632a42028f771d8a326a211c42d01ca1f74645859f0922326c1e78f770802108c7db8cbe892310b407287dd1916167c1b089c3138e0d2c2488fa9197e180c7db85fd080210241bd86c7070219e42d44491869610b407287dd1916167c1b089c3138e08440db81bb037a09f47c1848b0c9a193c2fb86c5075e3ea42488cbe9f073e041be8cbf1ef70e047da47dd885a03943ee8c9b079e3ddc7db8401197e3d062cb84228fbb10b4072821503ce07dc52f81eb05861f74579804503da0e44058807307960ebc7db8401197e165c1bd47dd80f2368c7c18fc0885b03940f981e7042a086421680030fba008c7fa80210ec11f763ee8f41004e00ac58f8ff915a13d063ee8b0319d200942028eb317e11f760178029160510b67f580cb1fd63e743ee8625069207cc0f385f5079e0f5410c81e9058617443218f410b0e3dec20283b309d2116c08086ab09161afc2ad86d10a7a3e8c2fc864b0c9e0cb415286bd0c5610b27bdcb0f1b0629f27a0cfdf0fba07cc0f385f5079e0f5410a8a6b19ae3d04202810109163dea3eec0cb03e6079c2fa83cf042a1f743024f9d9fd63e740658ff69ff72ae42148a1c9ff310147594ff783e6079c2fa83d504323fb400a8ab902fe28727fac405076613a40808ff3891635fa7e5c3911f96114c1be47dd8b3e3bfc24587dd06fd3fae0f981e70bea0f3c0728feb1fe63fd468d84051d66030c6004ff583e6079c2fa83cf01ca08547f98cdb0422167c77f81b7091606f41be8381072e3ed46994ff381ca3e747f68ff1802a2e827f7cce9080a3acc0618bf09fd707cc0f385f5079e0f5410c821503d20b0c0728feb19b62c4c54080451fde346c2028eb31e0630027f7c34500193fae0f981e70bea0f5410c80e51f3a3fac7f6c4051d893fae58f817f15193fa6581817f14e13e760f981e71f3a17d27f3ca591b062bb27f2c21103d53f8e312845b08b2126c7a84fe19ea2161425281009fbf07cc0f3821103d20b0c31281b7037a064c1328fd69fbb1aac17a86bc9fb707540204fd9856a1a2a7e2cfc500e13f5e06582609fab326c7e9c01716e13c8e013802f00562bcc6548f2317c13f462038ec49f9f00647e6c01517253f2e1c8837b08020ebc1e583589d8b3b141b34fc988b60d642748d9a9f8f25140de8041007e0d6c6f984e1017214ec73485849f8b0bf41034fc3823a02127e0caf31f222f823eec7dd02013efe23a835e9f7b005455a4fb9819e042a7d5c2bf0d153d060f981e7042213a47a04f8384fa37d27a8c5050a1e16127a0c3b31b7210046c98afc9e7f00545c14f1b871e0d6a783c6bd065a1b42389c62504fd0a0e23c835e84ff032c22e41018c4a1172072c27f004204040728f77080a100400b871304fe0a0c2cc8b6d08470e5c1bd42839f6e3c1a140c38106f5040607282830e2609fc0808027005e2bb479a8c9682030a0c389827f01ca0ebc2008405192e167c1bd8fb71e7d03963898283079e039464b84231ea10396211875d05060f3c389827f084626ec4db802f0b3e2dac78d8bdb079a0f4c77f81ef03ea174c27882170896113c23183ab0e3e1c8c2fe8e3b0502040410c815f01c93c6e14183cf0e2630a43898283079e0f5452c834504fe00bc7214edf805e167c1b083cf1dfe13c478d84918cf21b1a211c2830e2609fc2458493092e12447a08c971e3a3ddc76f84010816084457783b1084613ec6154f418b3e00bc777837e89231244247849309160a0c389827f079e26ec4db8c970b3e00bc1be86c71e7f0e5c64e428384fe008479f8283139b10141d742839e7e3d043ae827f0e2627341418f831f3307dc2ed4f839856031c7c14f419e7e09fc38989cd0506124c24b8f1d05ba00ac61580c11f0607dc2fa8ede9e7f3cfc7a04f838686296c7208c2a9e7f0f541e5827f0e262734141834309263c7452d802b1c860d7c615845f07093cc62df8ef7886e18424e6c27f00421c4c1a589cd1dee3cfc3ae85db03ee3edc7984f3f8e260d2c4e68ef71e813cc61a18cab186229842028eb31c862f8a77bc493091e125c2488f1d195626f44df86c71dbe08641d783b115de100427484fb1dee30aa4e6cf8303ee2734798875d04fe00bc3898fb71e7d3e0e79885da9e7f30c41a18f1f14c13cc64e68f409dff079c1088f82939b09fc017859f09160dfc20083af04fe00bc2cf848b06fa0e041bf8401092e1c4c4e685d3076617e427d86450b523bfc61849cd805e167c245837d07020dfc2008497005e167c0f381e90766084410c82c309d213ec0db8fab037a3ed24e5ccc91396273436342838b3200bc1c7828306f6122c7984f0b8d7e193a389c27f03e6079c0f485f51e7e0f3c7858f990586122c24984970e263c0c5fe4f0b83e6079c2fa83cf1e7e3c2c7cccf99002a) (ReplayFast.packedGroup 6 0x8442fa82c30b0e16242c583cf091e10141d58f850e2b125c227448f876613a435586bf0bf2180c68e8b151d66300a1c3cff703ce07a477f82110bea0b0c2498497079e3e120e8c1a103de02d4799859f068a3fdc0f38eff042217d42458497036e0f3c1be81bd07023ed46018b14834307bc0e88387042a07ac16181e703da02d40cc819d037a068413e848f07623edc27d8c771bcd123e10a81e70ba61c547c34387870e10144e384f109f61d741d8848f079e273c4e986c719b90e1e7bb8f6b076507460f781d1042a3d7a0e8c1d1070e3ddc7dd8cd683a33fdc05a8361068a07444fc81ed03ee06640de8f391c4d07461d780c703a10e1e20283869543005c5a149f989e2079c6e385f5079e0eac4e78cdd133f113c24786c68e5f157c20f4217931a0d020fac619098907be05a81ef03ea3e0c10b467b892635fa10bc1e7042208542fa87dd07960d7c1ad845f071e3fbc7cf844a83eb07bc7fb80b5068600340fa821703da07dc0cc81bd039a19ec2758a71008a2c0a33dcf4b09d616ae522804515b5085e1a1800d03ea3fdc0f38211042a17d43ee83cb07aa0d6c1c0838f1fd23e7c7a58fa3187907d67fb8047009607d40f681f7033206f40e684eb140907d60f38211042a17d43ee83d5140907be05a872f13f207b40f781f5033a06640de80c7042e16ac79d8fb68b5706f40e58d0109d708540d1421786863d2c2788aa1075e0ec4202840309d631dc3018fb50b56085c1c086d50cf619e41ae872308be133c4cf4c77818609d45e78b5f084631da4fcc72f016a079c10a85f507960f541af835b018e2a847d38a9d1a0227e4794853d025d2a861e5835b07020d7c22f8f4b0896113424b83ab2002030c5e7472f9fee02d41a1800d0e5e07b40fb819d033206f479c8ffd008a3ffc7a58a9d0c0616ac13a867715413ffe7ff82750c0616ac33b8a529ffb3ff47a58b2f0c0616ac13a867716653ff657282750c0616ac33b8ae69e730454023804b1ffe180c2d58ef50cee283a397c0b5068600347fb81e70bea0f547fe9005008a401c7a58a9d1e72189c39782751541401e7ff86270e5e3ce413a8a52a00b079c2fa8ff7016a40145978f390c4e1cbc13a8b32a00b0f2c1ad838106be117c7fb8f4b0896113457283ab20013ff60238ffca007125c22550018c0616a432285f89fff282c0258a4e9ffb079c2fa83d51fee012c7d38a0a9fef102c7fac2191fd7132c0f34fe783ba0e5c072819906f6091477b4fe383ee07a27f0c48b08be11627efc1ed033a09947e5c3cb06be3f2622f86329f8f005c5604fc18a3203240804f3d83da3cf2779cef303d139761a48e5c9c2f0d2470b4fa985ee08e41a04f9d834e09f41428df518013e5e00b8b82934b26941a04f8383da38ba317c6770c5d3df67608f449ebf3b0405a8f459c2606627a1c57d0b0606240c683f900e13cc62338b889e5f0f541e78a6a9e47189c1388f2e9e1f13840894ec5848a18426cec2650335363e0ee819a9397124c7be49c98096389a3eec5990fb9271e61d801716a9270e57e89bf802e2ad24decf77076613ec62649bb887e00fa4dbcb0f002e2ae239dc4970e75251624983689287165c1cb80e51cc6184421b837a8fbb07340db472f833a09840f68e20899f0ebc225840109160de2262c27504bd10b627d8f0e8847125c395438786aa335a13bc27703350d5600b8b7e854b10fc73d41d187aa0f3c5358d8315f903960ee83970b8502d605a8003085a03940e88ff506aa079c265840b054a2bbc0138025190e3e3c5ee42a5854a3e3c7cb4355842a08641528aef004e321a152c02f00522baa0e8cf23191608540d381eb04fa0a141618df517c102d605a8423085a074426281e703d607bc0fa87dd1f6e0ebc1d88405080613a44de89bf192e17542f880cb0c4a040422d848b08be193c325835506060a942678ee70e5e0e1a3eec3cf0ba6363c64b44c5816a10b41088219098a0ebc2fa8401080a07dc5778d9314b513160e880b5084610b41e780cb1fea325a0e8c0b5084610b40e881e703ee1314265c3af0ba617f20e8c0b5084610b410c84cb075e17d420281f703a1132e21180cb07aa086405a8423085a132c0bf8ff514b5132e7fa8aee898b101420581d195de296c065817e816b13140e880b50b3e108c21681e703d607bc0fa87dd1f6e0ebc1d884010812100c1bd837f0baa0e0424586d70be2193c325827d06060a940dc81d5193a27241aa8ee70a52132c2b747dd83ce07dc1a483cf0ba6032c2fe840b1fcd131605a859f042206ec13e84c5016a167c10881b7037a074421683cf137626dc36281d519391b161e783610c063ed42d58381099e0dec36384010d8a17e20e8c0b50b3e3d140e881e7016a167c2e98f430bf9074605a859f042206ec13e81d1098b0ebc248c4010bee0dfc245864e83a3190c21180b50b3e08440db81bb1f9606f410c834b06c2189421685d107aa07442d186031f6a16ac1c084cf0cee0dec20083b30bf213a4362845b08f2272a0e8c62509220e3c7c08fad1f9211442cf862508b60404238847906da3f6424881d11e61124657a817f14c102d6211842d016a0ebc1d884e9092207ac16185d50be2032c312810109163d7c3274491875e102c2008211042a17d457581f71b26295a05ac0b508460d2421683cf190a032c10a81e70ba6))) (q (q (ReplayFast.packedGroup 6 0x1e9e3e080dd0f4d08364ea828513150826104833704194246020803b09ae110c2c24e3d881a364a261c2ad09a6042471e80ac897f130c2b984bea11f0d241a283470ab210842bf84b8a11b135c25c430d80f60c340b0508b86860d1c2a086ad07f140c6156818482e7032c314903104c605cc18a81790952422a818c62901960c6c81881792117155c22e508989fa113274cc3e71d31421e0dd81b904be098c189823b056e09cc1a0508589ba13541be50838b3e00bc29285230aa612941bf50818ae215ec2124201840207f41a0507f863a156c33286d0a0fb0bec73c505f809a10641e2435d868a0db482f835b0a760d7283dc59d1bb941e624a844aa0ef090c0cc50758aa6109a839c4370c1941c61f6820300e541be0e580210b321f74836c19b1ca206e418c82af1f513ca60108f290572066a794c03b1cde3ca2835c6b70d7a15c429b90698da21aaa833c5370d7541960e682bb033541061909040a0c71aac30c86bca0c315442c284d709aa0d7282fc7f30ab20d7426a85848fbf0d7c1e3835b09ba154c29987dea0bb0dec1bf90378aa240da82dc4f9089941662a1814ca0af14fc0a6505583b60662829c1db0335414626a84c0a04b00bc812504f8882184a826c1cb05ef066417b819aa09707340cc5049805e0dfa823c2ef03394116335867309b21a3a821c55f0d9d41062af86d0a07f0af407a503d8042074c0d945f58b3e17d281dc4f9076540e628a8100a06f135c73e503587c60e342c25033856240ba818c31b01e215740bd502f84820bc41a0502d839a16642e2502b831a062c010902a9f3b061c0c58f9ca057072c01d50298c521162813c5ef05f6150435c50258b3e0dea811c43d0c2540862c380230722393c6f9837d06f60fd4219901f89aa40762ac8584a03714541e350198c4e098280bc3150aae049c0bb501584ea0972809c62704bd404602280b11dc2403e038900d85fa052a7ecc04d0b9a0f1a329cfd90ca6196c6ec465d8cba3f62805c2f705e23f5c25e4de5857e37924cfc3e5133d139e30e827304b903f6273811281f303e400180fca0130fdc1ad50078a6a14ec22d4f3d804a043c7f4436589260d92760c06d007d23de10a88f68bb3085476045ad8b5a3cf42ec500587ce1bb2800c41907913ffe235844c9ffb17c47bb47fb906a03743fd488988023ba243ac8751176045c48b48859046222408d88849fdf01f41d74fe9816200f27f3c0b100e13eee0a08e590dba1bfa229c453090536ae1e58ee0875b0eb42008dab06fd3e9e4f18e511f4708447094ee580963b927cfc4ad08b93e7614b80f49f0f17c41d74f85805e06e27c1c14f0422029a7bec04f0a2e0f1a7bcc04900193dae02483e707893d7e103806e9e8b101c1b34f418926112a1b1c64506c53cee017837c9e5300847944f398196116a799c3cb13993cb600e817e9e53072c0204f1380460dea788c01d1c2d192e360864a9dff057c05686dd0e093b7e0df81a29c2b009c70a4e5b84fa099412f4e2788be3cda702c6770c95371e0a880849b270e0c1b34d1b88ce112a63bc21b0345300e011837c976f02c40374b2f868a272258ac0291c2d2c4e0238eca9503388c72d8e5893f313e422749e7880a0d9a4f1c1cb13b50f6e39883da93bf172c02483ed0789276e01081b6937b007401f499f8b960f124cec001017e091c02049998af215cc27084db1c09250e29985228d8f013400646c585fa082a33cc23f0c2117d601781ba8bab0894113802f047606e2265c4dd09aa0dda1c3c6030bb107be31285190192116a0d0c0b503420e1c0f7448f8702170a1c3c1cd0fba08447a241ef816a06847fb838703de3ddc202848f092308547be448f8ba22c0c4a18ce883df0e1c0f78cdb042a07ac1618f9c870f02d40d08387079e3ddc00b8405091e175430080e5016a3df45bf40e58b2e0392247c3871eee101400b81a1042a2dfc2008f40870f02d40f7838703ce132c202848f1efa335a247c38703ce132c20080b5034207bc2cb837f09161d742478f7d1875123e0f384cb1ef217542f88f110c9d0e1e0d081ef016a08541c38401080a335c2cb849106fe09f4245875d1c3e30ea1c3c3871b6a335a1c3c5d103a3165c7f341a1816a06847fb8387091e0f3c7bb840503a23edc0f38d53165e07b40fb83450b3e2a7402281cb001a06e4278c24f032d07467bb840508020f3c7fb82110bea07dc0e88b1f1b262a32247c38703de068405a8d3313ce278c30184f113c6279c108848f1a36101475981cb1802174e14b81b289e317f47db8401080a10243638d1b0cf2167c14085a8891f08442cf81bb036e09f40de84910d8a0eba1c3c1ef03420e1c1e78fb7002e2eda1c3cff71a66336c58982151f6e079c1e583d503da3b8454041d18b3e12441088f12834307bc0d081d1070e123c1d784051f6e3cb2247c48f079e13c420283ab1e5a276c4ef899e891f19ec4de4387870e167c24784cb08020dfc245875d0ba63edc629801716bd174e1e78c531332267476f448f8b3e08440db81bb037a09f424883af0ba60f3c1d985f909f61b4c62989990d890e1e0f381e90bea0b0c1e78387091e10147d38f2c891f26f41d98eb309f63c0c5e3438783ce17d41e7859f1dfe122c1bf837d08020e041d9900109f6314a0e8c1a103de02d40e88f33022a3fdc0f381e9070e) (ReplayFast.packedGroup 6 0xccc36886cf042e190c87c84d3030a1af434f862b041e40c433086630ea221ac42f8e3b01c60c320a9c15302b6152c08c87f90aee062419c857d067e0ccc36886cf0c86085c87c84d3030a1af434f862b041e40c433090e10cc61d44435807910be38ec0718160830b056c3fc84d3055a06340c481190f6210c436b854b02fa0ce42be86df0eb2061431586bc842f15dc19986d1031204643fc833d030e0ce42be833f0316196432b885f01f203744c78603042e1a0435e420f83121dbc19c857d0a5221a431a86bc82a706340c4815b02321ec43fc8187064a0c3c0ab8153061621cc42f90ff0cb221bc87c84310985056e1078583067e14bc0c5820f102e0c0c49084d3055a23340c4886d031a1f9c0c388af02fa08dc218815b020e04e409e8e3e82b7062c40b818d0fce061c457813f82ae054c261410782b610c411b8723065604ec09f86eb0dee39640a8810682b708dc0ad815902aa0cac37586f721ed0c0e466820f0316205c19c857d06060a9c43e48cd841e160c19f86d70a5f184448f4303841e245446683030316205c0c4886d02fa0ce42be832b0dee14bc46986c9123618e435e452f841e24544668303031a1f9c878852f0862247a48ac187115e0624187830b10e6196448748cd8312083c43683390afa0bac43ed109121914be0c58817031221b40c687e7030e22bc2c0817d06561bdc3ab89151bca18e448d852f099a03443918155020d1d5e37b86eb09a24282181c18d0fce08d411b88d321e2247a107d0ef031a061c0be818921e61d5c08b82e90f86083c2b3856d099a131c26884d3118e232445b88cd0606195c43986d90e163b9c11a823711064404465470b8b02061c15482a71106227431e8de48db3160419e87630cfa190c31c868a8caf15dc19986570da10c0e0c3818906060c2445182ab8cb221ca107c1870eae045c0c687c305d243cc19e817d03120ce443e8883046a0aa47dc887321fe232c36b843112660c0c4518659119a169c1078e3f015e033c373889d0db21c2433f82ab0c5638ca107c2a9046a061c0c48339067e014c02d8137110a042c10786f5031e1c2c1554933855208d419589f50dd624ca7dcd0f3055206340c381170f8608d4174817d0b060cfc369830913ea0cac09b86eb015e10c47dc487d830e1d5c08b90f3067215f443e82ad054e233444e91098c761af232cc57706661964368487d8eae045c0c3887d060a0c0c44988a30352441e19f8333044521f63ab8117031a061c3e18583067e21f411b8fb98c22232a43ec757022e061c7dc889d21e605f443e82e90e1e1bcc19c857d0d7a18fc88288c69f7305f43ab811710fa0ba438786f31f7243ca882c0d1021544062c1833f0b761852850c42f1c5b042c499c137015d21f60c386d70daa232c87888cc8eaf43cc0c6818702fa062419c857d106e1ed418386bd0eae18ec31c885d10ee0b9415380d5099a24cc4fa884121e221ec11b887c93eb08d443ed0a102151d5e2be833903121af43158187106e0c1c0c687b521e6160c19f887d055a134c882861510f608dc21889f522020b9c172884d10ba38b442085a70cfe1d5c13a86dd041e014c0574e2d86720cfc7165101831206343da823709a60ab436a862b0aee05f41998ee70eb644024fac189031a1ed419f858321e621f415684d3220a185443d82370daa15f419c86bb0d7a18643158187106e0c1c0be86ab10e617341628ee70eb619fc30185f1076627d2882c18910fa1b542be83390d761af430c862b030e20dc183818d0f6a1dcc0be8583067e168c33f86110eb621ec11b8ee705ce0b94426885d22061aac2c38e2d0b81440e2bb83330d3e395c3685101a062190c36850ff8b060cfc30850fd8196098c3328e6aa1f706340c387bb046e22c287cc187031222cc08c88708ff3061c0c4818b0ff2046440350f79cb204dc08350f590fa045c46650f3830e06240c5880b022e1ff2878c583067e16e430a50ef8afa0ce434886baa1db02b436e86da8e0f0374151870702c143ae4d1894107aa26a2874c3e71ed60f1c82f867106b5439e313826320320c7415782a0a1cb124c39550e3a10a16127afc33f067206240c68f5ea1c30c8411490df8b3a1b4286ec53902952dde78c8b76a1b714e480650d9818e0b4c1304e378b1638da86bc2190bf903c6078855d02ed435615d863d0d1d434e23d847d0b0943461f283c6a19f0df421a837ea19b187c865c5c90d5543261e384330791431e1ea83b0a18b10dc3094c038722300a861c4671e6d418629a8df308764182860c34701921c9428b858d08b942fe13082af04c542f61f383c2a17717347ee503386220674819819aa03f10cc31290070c4a040480f845aa17311c46f950b788d2113285ac2db052a3642859c99f0aa60f1a858c5951b9d42be2cb838f0b85386e0638e1a9b6f36dc1ad50ad831a062403850ab84ea066a854c1870316202407088bea14f0e040de85c49b7b06340c38dbca14b06340c380290832027a1dac18d030e06240018071076a027a729c1870316031472950a3830e062c000804701ee261a850c6f30e1d427e2c085770b3a167c260509d8c3a097a84dc6a70d9d426615b82af03710296101819c8147028c00080a4a12f012c0b18edd01824256094853902993c4e1cb8f12a12700ec02084431cf51f06559815116a5)) (q (ReplayFast.packedGroup 6 0x62409682d106720cfc107820709ee0f2c856804913460eac4d483cf07a60f340c780530616025c49a818d0316040c3d987a500361f8a081c4f705a20f2c8568049008a15dc2c1842480370c1c2a582e902821d1437d86ff1c760574081801a8a0315dc19986ce89ef03e40c38189025a176c4d4420f85a2014c18580f90312025c0c680770f961f4c3d683cb060e152c107852d05d2050434886fb1c761cdc0af82c50a010b4618580f9030e062409689a9031a0ce42c1857d067e250410581f705a20ff487587cc85a3061c0c4812d01f20c2c19f8339041626a44a081f7031a1f2c3e9820f0d221eb4174852d012e152c18383a90a021ce438b82d0861703e40c38189025a025c4d4830b09ee268c2978049009a25044ae81f70a8d14be1e583390afa0f1c2e686ba89ef0f2c0c68189075243ac03b81ed00e201142a3895c8617061c0c4812d01f226a404b818d061607b40fb894109ee01ba185c0f9030e062409680970b0615f429785bd13460ff47f7830b12b917e60c4818d1cc216042c1818b214a00747f4803b03ba0e9a27ac18d031213d22dec187031204b407c85bd12ba079c2f9c04d031a061c108809d004e08544cb45bd812e151e03d81e68a5f03e40c38189025a025c19c833f0a5e25041058055108d14be85684f7808a01244ae8fef13450c9634085be861b265400a8972860713e41d8415b864a265204bc0f9030e06240968097041e056c1818347061913d6024806e864b00644cd430d8afa0ce435e89a90c06440c4d3430382b6083c04b8187031204b407c869d0d3e15f419c86bd0c0226a42bb818d0312160c19986d10c06269c2ca86810b7e0c3418181ed03ee2504700908b00ed0c364d189a9079e373c4cd43039346160c162830312ba01146de8f43071e1cba185c0451dde36f2181c1870672160c2be833f07fa082c44342c588160eba0adc20f012e03e40c38189025a0ce42be90630b9a056c45a85f30616223a0adc187031204b407c89a9012e083c30189a7067215f483185cd02b6063419f833305d20c0c29682c50f8e0c3411380791f76014c02d820b11190c360c38339067e225c10c821503c625744cb888d004e1f7410342c593460b144d4430b93460cfc1998227061636f402290eb1f0d0c2e19f8333044626a430189a70afa0ce435e858d0b0e18042bb8583083e0c2c1c790af0b7e06a431d825c8617268c4d48ffd13350c0e4d489a3030e233c162c5f30be23faa107c57d06721aea0e1c9a509f2268a0c2c0a312b9025e19c857d012e1aea0a9c0d112e5025e04b81530d7e17e20b0c0771281025e0a980f9030e06240968577031a0ce42c1857d067e418c30885cd1162230c20f84250052025c44a809d03c60114105888a812f268c0c68189012e0ebc1e5807121d5054e07c8187031204b419c85830afa0cfc199840102a6418c30885cd119623442fb89a3112a0eac11381611179054e2c1833f0c2210040c681870f8a061444a80a302a5061635f82110bf5033e067897282c30ff40228dbc82b7061c0c48583067e056c308883882b7061c0c4812d01f226a430189a70eda0ce42be86bb0d7a440c41e90630be617c42e68feb1345054e03f895c81f3061c0c4815b02a6047408d90ff10721db40c587f50aee0ccc0b08587030a070c36886611cae198c07c8835105203844c786031319070e0b08587067215f483186ba830b0ce42be86bc82c30ce42be86bd02c206240ad8153023a06340c3811b0f5643fc41c8431046e1b5c3b6818b0fea05f419c857d0d7618640c2863b0c7e20ec4198593055a134c294869f0dbe21cc18482c5065506162be83390d7606240ad8153023a06340c3811b0f5643fc41c82370dae062c3fa817d0b060cfc199882705ca0a9c0c2887320c60c242e6832b0dd617cc412822700f2396402983fd041620bc02f8884830b06240c3857d06721aec30c876d0d3e164a0b0c15b02a604740c4818702361db42bb83330a8a152427b84f50a8e20d443981851061054e0c681870b060cfc0a987bb02c210c430888b082c3160c19f861102b61fe40b090f909a605f40c3818902a620ac29681c3041e21cc2a4830a841f056c3fc816121f2134c15681c3030e06240a9882b0a5a06343dd817d0b060cfc107856f0c220c0a185c56f055a06343dd8303a1f6085e37c86e11c59083e0ad818702a6151427b84f50a8e22b445481870eea15dc19981858da21b3c330865f030a17342c941858aee160c20f84ab13e105860e1818702a6056c0c4820f030a05842a28549115a195c43941c3830e054c3ba90ef03120ce42c1857d067e1b5c3698939116221cc30a91030d7906160c381530312056c3fc8581067a133426384d1115622b4452865710e6085c0c286390d1d06160c290fb030e22c4107818d0f760cfc19985a30b7a220415480af0dce1c240e1819f0be6088c4474217830e06343dd81891056160c2be805300ba392c45341858b060cfc0c2420f830e06343dd8583067e10c421788b1114a06162db861482c3056c0c3818902a620ac296817d0ade1be40ad81530ff2061c0c4882b067215f435e86390c7622ac44c82a72209054e0c4815b023243fc437818702a63aa443941538312056c08c8583067e054c308886e82a7056c08c818902a6214c0c687b10a961fe42bb83390afa) (ReplayFast.packedGroup 6 0xb320adc18d031200240ad42cd86660ce419e833f134a187c2e4847f059a13b40c681890b26080c2cd806f1342125485142cd8b92187c2c9859b059913b619e833904f6406223fc66504c50c2e080848b09560b366bf89a08283006c04b85c90aee0ccc0a0862520d10b1e0c68189000e056e03785ed00e1050619e801b012e1ab40c38189025a26b44d58339067e0ccc4d2814102b6261c24b847f0895056e0c38189025a06144a0801b031a036c163806f00e2080c1fb815a858f001c85141c380920f1a0a0c5810aee12e40c38189025a006c0c2894102820fdc7274185830a0b1c04b81c30b0615f402983fb0686189c27641c3830e062409682c71346006c04b86ad0b0215f40e1830b0c4a0b34241835e88ff11ac4b942cd830e062409682cc838726ac2c0857d06860d244cd847f07a2070c3c8430b812e006c2e486ab0aee0ccc368809700361724185818489db006c2e486ab0aee0ccc86f83d38b923c9a185c59d0b2506160c282c7830e0624096801b012e17240c6818b0026266c86883e500020f041ad84010702391416342cd8026266a0e1c46d12e506160c38189025a268c0e183af030e062409689a3031a0cfc19984010446102c0c241c3830e062409689a3132e0f2c1e8899b03860b341ad838f080a2682166c3cb06b60e041c782c786ce26820e1c1c3045f07b46d241c38036025c1e585c90b060cfc30985ee82c31a746e7415f831a061c46087ed00f623ea081c6210956117204bc3390afa140404b86b8819f002c2c940978c3a040c04b8187031204b44d78161019e08440e140cf830e062409685770b06033c03c8e890432241c47d86c1084e166c4d640cf819e06340c38189025a257405182cd058e224c483822f0dba153c382815e858f15dc2c182150be63a344cb422f830e0624096818d12ba028c2c3801b0b0215dc2c1833f0d8226b42ce85950b36265c4d386131342107c10a8905009a434442c8e59078e266c1d3805b0bda0e0c47141c3830e062409689af012e040c0b080cf058e0b3418581c3079a01e411785650a9e21fc4968fbb00b6079a1e6c33f0666089a0e1c187031204b44d781c3119d08be117830b8b060cfc19986130b32088a117c187031204b449a817d067e0ccc0c5822f103e24b411b8707122606c4111422f830e062409689af03870cfc19986c1044616744d640cf830e22bc491854f061e033c48f823708623bfc0c0c187115e0cfc199807900f6089c47940cf8036033c2f488de819f062400d8187025a179c06741618206025c0c38189025a26bc0c38189025a060400d8583067e0ccc3608161135a184c340866b0532265c11182150f0a17742c941818f42164c00d8187031204b40c685e30bca249403b87b7128105862bb858302c2164c1a383450f3e107c2f8879682c3061c0c4812d0036172c4d1818d07620ecc1e585f110f6179402e81608207006c04b8187031204b44d7833d06720cfc199861d020608bc1858549038613b41e681810b26172c4d184f907a50f364cb833f0666088c10a83cc8303161c0c38189025a265c04b89af003615dc2c1833f0666088c10a86c30d8223d44478853135a10c42f8859b11de107c2138079009a06041e3805b0bda235a276c187031204b44d7833d06720cfc19984ed07a703e44d241c3867a0ce419f8333068e0d240e143cd8bd2179c06788d68617265c19f8333044623da117c187031204b40818997135e025c30e801b126a16042bb833d06720cfc19982cd058e1a4c1e689a509da13e427989a3068e172c2c98223042a08bc72b8597135a240c4d0422f831620442c0833d031a05f42c1833f0c26242411784310616242c31d868d0cb609721e6c61d067203e2081c187031204b44d780970c3a006c19c8103059a0b1c34980f9126a16042bb833d02fa0ce42c1833f0666062c4d284ed09f213cc4d183470b96164c2ce85990b3e26b43468613134212e424989291256207411b84310617134c7d841038c3a006c0c38189025a0cf419c833f06660c2c2e589a309f226940818fd68617061c0c4812d0b0215dc19e8339067e0ccc16889a509f2268c1a385930b3a167c4d689a109721b04249891c85a30d240658d910b26117414b909e841f1b04327415d8b96054e02483ed078d05064cd801712e5033e0f6818d031201dc4a0805f00b6219a04bc3390afa1ae430e83390afa061c0c4812d135e063406780970036160419e833f0666050407c8261134a001c27c89731346172c1e390d10bda266c24084690fa1050619c857d030e062409686b9020709d418640cf830e0624096818d0672062c3da87a9019e39e40a987ee819f062c0c687a903121ed40c3812d019e1f8204bc1ed030e062409689af00360cf40c683390afa0cfc19986b9012e26540f8894100ee0fb44d184f9134a186c07cc0cb1fae39e422d409783da025c0c38189025a25cc0078940812f006c19c857d0d72061c0c4812d135e0cf40c6833f066601dc05283ed1cf218dc03789a3000e13e422d89a48037025c0c4801b03da0b440c68187025a03e4037804913463a2c03b4097830e062409680f905a2006c0f6818d00de01144ae80490816268a00dc2d10616061c0c4812d01f226a40c684f7079642b40248045134625741e7899b0036040c3f684071c9e268200dc0f9030e)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc00983888273061c0c490f9023a20ea083c0ab0b020cf40c4810710e2035470741078156025c2c0833d030e062408e883b0616383a055c0ab09ee041a08bc15102b21ba40844107830e0624055883703161ff40c687b510da1dcc04b801b022e01e40a8807b10b2055409c832705ca217409d814109a6042400d818901561dcc08b8079030e20dc0c687b500f621640aa886d02720b9442e813b0282025c173884d0bd20b34439814302b2041c18385d10dde1bd43af874902a6181c2d382c68273061c0c48097003602ac3b9811700f220dc0c687b500f621640aa88730da6050c0ac815110da0c1c0c587fd0b020cf40be813d028204e438c870f0ebe1bcc33e81090c861334345863910ed05562bb833f0666438409f415383120cfc199867d0c8e381c4314143831202ac0c38837022e025c0a8886d060e062c3fe817d067215f434882c90d72140443986d304d6050409ec4d3055a1c7208bc107031202ac4368097030e20dc183818b0ffa06343da817d067215f409e869105921ae428088730da609ac08b413d820e0624055886d030e20dc183818d0f6a006c2c0833d02fa02b4375813d0286050434581391cea1ab442e893905ca0caa0a1c189031a02ac3da8107015a1bac4368187106e0c1c0c587fd003616042bb833d02fa0ccc36a82ad09860cac06d80dd01be0b9c172886310f2213442e82a1097a179412882d0827b06240c680ab0f6a041c05686e30ebe1bac4368187106e0c1c0c587fd012e190c09e81410986037406f815510c621e433e866510e504f60c480ab10da061c41b83070ee6006c0be813902860cac17382e5109a21742f2813b0ca204f20a1c18901561dcc04b801b030e1b4c49c88730b921a7409ec6550b2504e60c5818901561ff415182a710c604f442e411782820ab48764107831202ac4368187031a1ed404b8139003502ae04b81070286045c16580aa822f06340c38097020e045c3e1801b03121b5c16685e70bd222ec03b805d1261050e0c68187012e041c08b87c300360624119823709e62212055c187012e041c08b82e921e605f40c483390afa02ac2b384c7099a134c26888c9118e050445b86570e1621cc77386d90d2218e435c40ab830e025c083811721e602ac15182ad054e228c0a0889d027b196409dc01b0b020ce42be8e750c76433435c40ab831a061c04b8107022e1f0c17490f302fa0cac37b8757027a02ac0a187230276042a0a1c097020e045c0c388b700f2061c04b8107022e1dec00d85770312160c199840f1182109c1b6836f11921534439813f87a61b3a055c17d020e0ba409e86db0dba06340c38097022e1f0c00d81890156016c02e88850bda21d209ec18d030e025c08381170f86006c0c48139885610c443a85e70599041e0c5881702a6050426986d5028604e40c687e7030e22bc04b817d027a247c11b8431027e041a09ec187115e1e2c04b801b0aee06242c1833f066604f418788730c261b3c73686d082b7187c6ec413d8316205c0a9814109a6050c09e8139031a1f9c00d817d0b060cfc0ad85a30c25056e36a867f0eb617a4773823311bd054e0a1813d027206343f3818b012e006c2e88581067a05f448a8153126e1a3c2d1852f123e383c0c24153812e24540a18139031a1f9c0c58817030e22bc00d817d03121ab428088730da6056c48f8107099a18e448d41438316205c15682a70282243431d818b102e0ab40a082a3025a1e2c00d8581067215f432986b8827b062c40b878b0036160419c857d0c561ae409e82a3055a04b43298140827b006c19c857d0c561ae42e4818b102e1e2c2c08577066604f4068891b0906032c3128d910202164c35586670da104f60c687e7027a237c11981390316205c04b817d028615b42b484d31cce050438089150655050e0c687e7027a237c02d82330316205c0a1856b1c7d050e0c687e70316205c09e88df00b604e4378413d8c5604e40c687e70316205c00d83390afa17a42f285ed0d72247c48b823708620174298813d0dfe050c068891b0afa1604241818d0fce062c40b86270d56054c16880cb21fa06040a090e701b6130a09ec18d0fce10c400d85d10aee160c36e87331cb20f6403c840b0752109448c4139812e006c193832905da04f4175813911be24342f4891f031a1f9c218818b102e006c2e88581015e38fc37584cd09a61d3448d81410c0e168c86a452f846e10c46e444f7831206343da886d012e006c1198237109a13ce2f482cc89db10c43818e2288ff10ac02e87210e620f62237c187012e006c356830b01aa046429687f90c5618e431d88ab1132133406882a708dd035604b830b0ff2006c356862b031218e431d886910b614a426682a701aa11be4c284fd08de1cd437c810a8617006c3568097030e062408d811d0a0221cc3498187031606243fa86390c7620cc41380d5130909ae0c38189012e20dc18390f30c5605f416486390c7621dc42e82a701aa1c6c388826a859b061c0c4887b022e232a163c1870312210408b888282b7056c2c0833d0d1a06340c585b9030b16dc021415b8b060cfc34086128283025c0a0892082a70cf42c0868b0c4239ac32e8d908283061c0c490f4825b025c0c38189121e227c08c885e812f006c0c38189025a06144a080970b9205040ad82c7219a054c4d186ad0616) (ReplayFast.packedGroup 6 0x50a00dc1870312025c0698873015602b408e811b003603542a2883501f21db41e9850081f315dc19986610da1035604b80ad0596061c0c4809701a621cc06a80ab015a046c0c5811d0fea0ab4269818d0f561db436a801b0ba216042bb817d0b060ccc0828107110a0b9c07c852b0a5220bc41985e7107214bc2d185a5105a1b3c368835707a6166c1d340f982fa03e42b74107831206340c387ab02fa041c2b7842b086220bc2f58838820f061c0c48108820b035404b80ab015a046c0c3818b031204743fa82ad031a1eac36a801b02fa04144428107021314ac2f6882e820f025c0c48187015602b408e817d01aa1b5408d818d0f56062c3fa82ad020a2214069887309a61db400d85d10aee0cf419f833301f21cf43a485e50bd220e411b84ed027e1c8c2d1882105ca1b3c36888270d3a06542c9859d03c1041617382331dcd034e05683090156152434980d5012e046c0c3818b031204743fa82ad031a1eac36a801b0ba216040be858301a614ac294882f1066179c2f68839110a08dc173852f1dce168c2d28763105a19f41ab85f10c8a0e9c418836d1069034e00d8097015602b408d811d01f20c242a486930d7e03540c3818b03121fd415684d30daa05f419c871f0ade1d7c37c867d0c86191441a80d3030e062c0c487f50b0215dc25e80db021103e60c4818d030e1eac2158431105e179c41c40d38c52432c07c40ad81aa1b540558097003606340c3817d03121fe426982ad015a1ab406981190a5a1eec28088730a92041c0968105046617a444241078156061c0c48097003602b435680d302321dd428088730a9206343dd852d0c5603543fc84d30daa17440be88a5020e0f2c215805d08fe1b7c27f84fb07561d644ab89fd115240c403b861b06c617942c9836f13dd041e055809701a604640c38189003602b4356850110e6152429680d50ff20ab426986d5114e179c082c187031a1eec0be88b121f604e2069c1870312025c00d80ab1056152c0c687b101aa1fe415684d30daa05f4069810510de041c11985e91089041e0c4817d0ff206343d881871056152c082886f02a6045a082c2370862045a069c189012e006c05686ad01561fe429484ef10d218fc42d80d3130902b606a809701561fe415684d30daa006c0c6817d0312041c2a581190f6204144378237086202b442281170a5617b443340ad8036025c055813b020e04640c4852b10ce14a4434818d0f6204144378431046e03543fc82ad09a61744056815102121bd436e8057015d02b60c681890f6210c411b85810afa02b4375874d1c461694244835710c904ee0c681890156025c08381190f6204144378431046e152c06a87f9055a134c36a817d022d04160c480ab012e041c08c854b01aa1fe426986d5003605f40ab81050ade1b842f48845027606340c487b10466017c05741058156025c08381190312050441f818d0f6210bc43285bb0209050600d8097015604640ab818d03121ec42a580d50ff20ab426986d502fa05040aa4157831214ac09d4155846a045e08b856f0dc202b20a9c18d03121ec40a0c42b0277179c43341078276061c0838881031a1eec06a80ab012e006c0a087f9030e06343dd8235031220ac3ba82ad09a617442bb83390afa0ccc10b874f0d721a7409f88b1020a37640a1c5950da104fe2d38e22820f061c3ba801b0b060cfc08390fb027604fc3094107820e04ea0a0c42b0862229c2f388b08277006c19c857d0d72172431386aa825b10bc09641078156061c0c4882b0a5a1dd40c687bb01aa025c3fc82ad09a61b5400d85d102fa041c09d85a3027e13b4458413f8aee0ccc2d9813e8277061c0c4882b031a1eec2c1833f0276184c458413b82fa04e6218812d842e15ba083c1870eea02ac00d85770666151445686d10d9e19841e941058b060cfc30940d58156025c00d85d10b020cf40c6818702fa06240c580d5023214b408d87bb100e22cc08381391bca1a3c70788a50b46041445890fb09a21b5c711874d0eae1b7c1518549055604b209cc0d5012e02ac08d8119030e11bc45941078156025c06a8119030e046c459888108de025c05580d50236061c08c818d0f7608d4459801b0ba2160419e81890d1e041408380af00b6017444285ed114d041e0c3818d0f760cf42c0868f020a168c0c58807046a15f437386eb0de61ca43a686c90c0e22ac45885b7114a13447184105886210bc45885b7114903560558097003617442c0833d031a062409c80d50d1e041c09d87f90f6204140a08431085e21bc2db8864828306340c487b1107e08d40a080ac820b06340c487b1107e08d4154818710560cf42c0868f0b4617440be833902a2055c0a1886f0dae388c297874d0e9e1bdc3868105038a063c133827b10b5050e0c6818b030905060c681890f6220fc11a833d0b021a3c2d1818b0dd61d34303818510dd04ee19e85810156035434785a3012e06340c3818903160474410813b030a20e209dc1870316062404b80ab023a1fd40c687ab046a0aa400d85d10862388c3a6874f0dd61c3405780110389041e04b80ab02720cf42c080d50d1e168c00d85d1020e37940a0818d03121fe43d8886f027621920a0c33d0b0202ac06a868f0b46025c00d85d1031a061c0c4818b023a1eac3fa8839105a04ee11b84311c4613443a686eb0e5a)) (q (ReplayFast.packedGroup 6 0x1a04320447f854e106423f905e90bb005c40e485b818e2f5a42cc0c31691214e3118b64909b031c5b3464584ea3be21dbc0171026005c1db87cc877b19141bf43b7906a0eb400b8847022a036c005800306962dec27e90891d6e2ddc24583530c3a0dfc2c9841708320ef41db81750f8222ea423c00b107d21162339002875b005c3e68017106a000c5b783cf075920f60ee8397107a18e2415c003039a20aa420c3e10b0a142c1e1483f8b9a36c241ec0fd0b8920ee82689e3039639440dc819b04720c6484c83408fbb1f740e6906c907342647d44835802e032c35f88350b3e20b60e5882c906b12445c14833802629c2416c0031057066c12781b884f309e40ce463b8b9a18ea414c2151f1d209e2e68ed09043072c855481f8186031c5e4481d8186031c59f481784d23cda409c0c3168120460638bd08e73030c0638bc28dab032c39c413d8daa04f2403c01314bd201620587de8ffb0bcc0a347f983ee299a3fac40b1bed11de2c28f5108ee115220ec41d082a16123f7c4b1083a0dfa3f6c51b02b91f9e2ae809e8303060401f47e38a360f1a3e1c003000e1f0a3f0c01313fd1f7e10d8df68fa7111c0d047d1881617f2327c0c716b118ee31d85130a12193a3e6c0c716a50eb627d83ac8c770f2431d83c68f9712841ca837c8f87417c20c82a70f851f1e337831d20851f16250837c8f8741741e447bba0be1064812847f05451ede0618c048f6b030c5a247b181962ee23d4c0cb17591cde06587368e63032c39847a1802e1c723cfc015167d1e2e15a868e8f0b00545a246e981861ba2394c0cb0e511dd60638b5a8ee7032c0638c668edf122c3aa476d843622423b1c44b08d62dba3adc401014d1d661c08f088eaf119c1c247518032004c52e474f802e2d6a3a6c0170026287a3a4c0190e151d160098a428e7b005c5b747398186308239bc0c317c11cd60078dca8e67003c5b8473181862d2a397c0c318451cb600a8a208e53030c0638bcc8e4b032c0618a388e4715840bb471f81961c1238cc0110e311c763888a588e370054511471180221c4238cc0151435198600c86608e2f119c83c4711801e2daa387c01714491c363868013001e2e72386ca89002e28aa385c013002e285a384c46908ce2efa383c46b20f11c160638b5c8df3032c37c470398521c0600a8b568dff13742708fe88df700647ca46f99f9a326a37bc51b07911bd600a8b968de72dcc00b8c9c8ddf11cc22a46eb83e61f52374c0c7178d13b62768ed48dcf3fc465446e3802a2e7a370c01517591b7e00c8b908db702c400186da8dbb11b46b946db9fd205f60be803e8db315c42bd841e8daf196c01d46d381621a742ab809e8d9308f41a0469d8006001c34e46c3853219ba35fc0171b951a760588d9f013e19fe18f81768ccb005c64b466389d23ffa330c0171681197e24a875c8cbb055c576442b88562bb400a8ab68cb7044c272803e8cb315c42bc84ba8caf01bc0398543029519561a08dfd0b0212ea329c5531285194624582a28c9f01241f0858508220f12322c3c9078a154429a85208c77105c1f0463980060e5c020463785761a3a31ac189031a01ba30cc2ef042d185626a84888c0f0c6410b45f38536387a092c017157501d609280748be312c421245e98afe13022f2c3210cd50fae188834087c30f841f545dd80423f6a2dec393007916e618883130be916de35182f50d7116ce1e789cc8adf0f24864901c851b00ac146903f037115b62b88573091115ae2bd857f091115a601081b88acf00840e981b88acb008472e40e181c2226c06e88128a9b2c9c33b8b2085670acc08940e181c60384402454b80e20bf4039454988b2117429984888a8f0bc403b454586421b3a297c5370d6914b621085530ab209fa295c0cb0532097a294c2970275149e10a8ede8a4b032c12f4501859e35f227bd00f00e511be299853b078d060e2378183166511be233846e89e7031455744ef86d613b62008ebf079113461c18944899b1454166901f0791131e274827e890f008c4d84485890e15e424244c3892a3d4a1f5c3eb0b0911fe81b83c888df11b455e442b8032055a207c0490a2a0b340ae83eb21750f6600a8ab88307119c2348ac0828700ac0a1413d830604f21e9c04712e90ed602490e88757072c794436386864182195c38b20690c9e3ef83c4827f10cc09f432587ca42ca185c0070769041631d81048613165419243078b96434213fc62904fd0bae1ce90b885d303147cf42e7809242f2172c04920e10b4631090b4859b173480d42cb81863e72164c1f703cd0b1e1a487248583008c72441178056045a084c0c3021102ae18b80aa81e30c6c07842ad89be4352155c02d1ca50a9e02690a48547167c824426b8b2e3c4a133c59f1e750946815906e846b136432e4233819640a207ec2c101f9085e3148d90838b18a47eb41858c3a09d480a82c31de50606006803d018205f615e811282b310e405f4157802e2aca0aac3451ba1054e1f28e4e82870a5c0a190990275050e14b80c30276098c0a0c2ef04f504fe21a835a8277030c12f41398a4e15c4292412d89320da208bc59d053e06ea084c6230536097a083c61d0c81041617d82bb0d7215e434740f98a6e1ae206ac2390441034e1018198815b161c1ee835b086a0f12055c6a90aaa1b3a04bc5770666) (ReplayFast.packedGroup 6 0x19ca490c4af051b0a6c738413b850e030c015828d122604ea48fc3dd0ad5247631182990b3a19ca48dc0c31d6924663608c36922f245466d8ce108d62df248ac9151e622e0a48ac46d08d23412489c289057203d2487c4bf097a135c1bd490d818e030c0bb490b8636098a391c09d0e460282292c6290a49242601381b2920b111430949038c46098a09dc589027523de31186270d99052e29f814a8ba700ac2e948f5849602fa479d03304c1238e30d8003117a116246fc61b08b5235e2f788d385fe39da468c61b08f21162467c5890b0e0f1c22d845d0a76233626a856e919714cc26a85510b0922f645e8df29187432470883c8918340dc1f187f3079122f61af903708b522ee2a98584916f0f9c1ad48b38092013c5214099813204ca420c047108111de3128476875b10d41d6450b809e142a413c347104d20fe1a3883e81d7165c075482b8b3220aa2dec0230b7913362e684cc881f189420745f9809217e21d5c33b07550d8e1b1835e9117167444547ef80521fba3e5c59b0f951c4600987108a57188429543258b960c923f1c04f0fc51bde02786f6890f165c24342cb80560b2a458c0b1137922be1a380290d8d21c6017887091570d146cb48a9802e286242fc34710bd229e12082ff041522962208ec49147173470045698b3207542b447dd800a1f7244fc01712ed22760098a6c88ff013420c802908fd22561a38e34911f10647714875802629a242ec0131405123e43a848e82432254090885c908f030c42343538186031c5e741d181862f7a090c0170241060e0618c0c82430d4c00b8183001604840e885cd20f62254447864483a3005c44a85d1092207421a9c89506a6216203ac00700e9060e44a8183002e226a0e8c017112a074244dc0c3168d123e1b3848f0345225600b8183112a0d4432747e38b9a1f8a37bc5cd0ded22660638c62912b0d4400b8121112a17340c18353173d22561a881210306002c00c8895113211a42338b6d174e380485581ad030922660058121112a41ec0c1801720062ea244ac89503060d5244ac0170032060c2488b6c912716546ee488f89263dfa446c19b033a07240fd488b853a087c0dd48878406394241dc43d107522160de85c291030e046e648798b8a20ee12486108fbb16643ee481d8b3a20ea090c0170242060c327881d06a312541a8844a8243048443c888106a30d446e6488190f241e4090487d83ba034a43cc01710ca214e27e8699859e1a62090c0170186060c5d58b47059e13f40c18003000e048474d814f02a208440098ffa908b12546bf47c3880a3ba2372c4fd1aa1060e2238182877b1b0434a4253892e22020e8c0191025060e43e81830b36167c00b825303a2004c00c83bd0dca1f0c2338db3089613a424b815d14511f0e3e1849110522de23e1ca1916d221ec5c446e5970e12445ba43bd970212445b7425386a6005c0638b5510522d920c1c87d10a6005c37280c70016094c2c986230c3a096431388450f860ef4200818310d308646e341839586060c80148458696121409c884484a71b94063834b0026006443485cb0b9204e450f8b6f014a094c13a8485108921a60e8800316ea20ec2488b868dcb074400b80c700162d845ad85cb0b2618743724853800610b4063887d001621a42c9861d002e1b96372885290d3005c06381d116c217244348b66908b2ec45da846710f11b964228b6283f31b940fc407582ba0fb410180750149220e2ad86ca8a17172c2854881850a083a43fc61d0b2521f600b887d0b3e174400c8491102521f600180191026124441d85d090f709d4052487989fa0b3c48d481181862042247c1bd091d21de19186d090eb18042fe487383da17ba41ec39506f118e61e88a7481d720f424381dd01d618e21a9c4fb05ba0d4c22648718b3e20ea437c0070406034c436c03900e5142e20884170b0a0fa428583c690d3000c27c886890d702a40f68e0c90d33c344fc415b8016056a431c4fb19fd2136813819c908f031c5e241d18032074241ac2cf1b7d20b62ad86ce8f8f031c62047c189fa1eee1678eba8eeb031c5af43bd8006001c1de447f86f611fc1bf46798f8e19a2140c6790b81074600b828103a2166c2cf881316f220a45b4464581862d3a140c017106a0a040e885870b3e166c2488b8b0ba2125c7959003089e119c274800717022e241e383cb0c8917460618b428b5b031c0618bd48503005c14087cc876f031c5b24281906a07442cf8587000e0edc40e8281092e400c227846709d20f1c1e588290c8a2e22140c1d10b3e166c14043b7906a07442cf859b088e000c40e8281092e113c3ba81a109f22132140c491171507461db828103a23e52140c01703a217442d68115106a0a04409884716f61f0416784fd0241174641a81d1050216b420c8007054e1eec2e6800306fe122c75b8b7a8b5b1f340e8c835076e0744140443b8b9a0f220e8c017105a10ec2e8800303a22e1221dc0070006180c21d84010832435c55a443b86f60dfc1c0848b0b5a218c22743ad8af615d421d852107850a061d6882d076e0eb414080c315410a06001801710d220ec06d883d079e000c5c286031eee100414085ac90d320b4433483ba05620ea433c0171701190630b864090b7030c42d486581862d42431c4e907960f0a1dbc491076d217e2e68ddc8c83))) (q (q (ReplayFast.packedGroup 6 0x4a41658583067e0ccc29682210f9e0aac274818d031220341d883cb00ba01dc4a5482384fa0b0c10b480d89d236e23e7c12905962584061818703162564007893b0c6a00042624069831a062431a806900e11f2609480768f73256400a895e8f67000401e47af87ca0d6a262c9ad06e709f4031420d831a062c106415f8916007c07b4081871e37ca031c18d0316057c01d405f830e062c262405d831a061c1b9805d00be018c3dc80810f91017e0c6818703121ebc04087aa80bb061c0c4805f00fa017441143738f6601741b947b3831a06243e780630f651fae025812a8fb7086475147d9892a12644fd47478aee160c210818d030e0cfc199822712da22fc3f5807b11f108166f2898a836b07342cc81b48253081481581288c8f089c0dd45e1883e088c05144c5853603d20afc1bd034904a609481ed1f4206340c385770b06107c19f83330446028c0af43cd801e252a1b9c1870312215c03d8830841b007c01e41f5939a25920f2c9e1002e25fa0cac577067215f4199820c82530d142bb83390afa0cfc199819502520114025820b03ea18a40f285930b9208361708523003507960118129031a061c19f83330446028c0c581e483eb008c0ca8129009606340c3833f0666088c0518339008a082c1a285770afa062c28f801b05c2189c2e4859303cb0dbc01e412983da04a40af419583da04a4011833f0666088c0c68187013a057e6d2896082530cfc1998223068a08142c085770672160c2be8079084a07d42cd862303ca0dcc094801b02be0b7c323827d032a164c2e4820b1e860e441bd8df3000613142414195840a06340c58001000e0652094c577030e06242be83cd0a3e031c7768129000208321b9c59b06e507960fa859b0aee160c03c842503ca0dce255802306fd07962bb821903da15f428e801b058607920cac19504bd07d62bb858300f210941a2833f06e607d43098ec50b2e17842c985810aee061c0c483390afa0ccc3148627097a14741bf801b0002000c09582e086e715dc2c18079084a0cfc1998223030e062c01682ab018603d413e820d06e60f340af864705be368c4ea89d709f22762323c219034e27544eb84fb132d0f362bb857d0a3e0b7c28e43738aee15f400d90190a390836102818d031606560ca803a83eb0ccc2bb86d10432160c03c8425067e088c1028581067a06340c3818903160a84106880d0fb2215c44888ff11d603744c58de513220f2c02e86470d8224fc47e89930fb607d43454207830e062c1b88373018603da102c339067e081c1028ded079a227a106c33d06660a840c6818708161d1c4fb820d11d91a360a88187215222821e6c18d031201c40228343008e0f4c2e487db04b2164c1e6800120120e042c08577067a061c2c1833f03160e441d0803b084207842ce81ad0d1a26b4356892713e6269c4b5898d0432377476d4927a13e16742bb858308420f34493895b12db10346ee89e892b716741b389eb13da086433b88fc924f15dc2c1842112ce25944b7895b12da377433b8499124d1f6e0c68189000e01c20afc18d030e1f6c0af4ddd880a102c4b2489f913e37721e9c5770afa148c1e94ded938a0cfc19c8207040a0fdc6eec9b9002a25ea44fc019113d37461a385770afa164c41f86290a41271603489c08d8f0d1c36349c1802e004c49e406983da01a44e08203138a0d2c7a185f9002e37421e9c01b0b0215dc0c383390b060ccc1e94dd1867a0ce419f833312b237046eb49c5a05627021e9c2e1018e0f4a4e0c9c506720cfc10383ed138127161a583cb0b0615f41d483f907f6080c0348ddd138a00646e88577031a061c2c18027083e027a6f2c2c512b509662c08577030e0ce42c1857d0666189c314851d003609641e982e0938b0d14017800d0242032c00c89c49bbb15f42c1834b07520fec03483f904060f2c1d48577031a061c2c1833f0666088c6ee809d014600a420f4ddd80323746162895e938300644e04dc98c46097a363c01d0d8d36f618b82e09b6318742624d97857a39926c8c53b090535ce0e4826d0335356e2ac84bc820f09d40834d3983ae41dc021490b8c52032c18a890a99ff28ac0894619853218642954c238aaa09fa610c27f125613542ac84c0980b167414c8bbe8d6f1adc35e85050a7a24aa5e8c4c10a912efe0dc823b03752ec60e7821d13b52e9e3688e810ab609fa5c2c2b90a4928ae26d84e108b127f627082b28c6f136431b4941805625024fac35f074d27c6580840515fd27be26a89bd8a7a16124d8c31906260cbc196827b0c3a098a0bac31b01f605d24d7c2fb0d7126b600f80f4935714fc80649a985aa4062372c9a518b21b946a349a59346356c27f8c5a934713ec27c8c6493430d1c71446c986321b224cac43f07f5263e18882a091eb111447a498783ae0662479c61d04ea23ca362c2410d89261617c905692eb0be40a543eb855e0faa4aec61d0b16002c002908692af0a7c01581b8928314a414b8589037124e649c894109f613f469849419a7213fc693493998ae314427c8c4e926f24dc61c8c2f09f230b249bcded09fe13f465a4935a1c6109a499c59d0b3e12fa498c2910365218e4318d09188213fc67a486390c613f427c8c3e90c7218c625492b8c523ce2466c46f119924a6136828b0a49249613a81969243032c49049238536) (ReplayFast.packedGroup 6 0x25c32a827d0a4a09d44a980d784ca18ca04bd02b012e08142c08577030e06242be83330316079413e87fb01ba036406b881901c209d415684830cda09fc0af821683cb40ac4a380d180c600746d1893a812f251c1b0820500b616042bb833d03120ccc0c582a112aa130424c828510c2033440a406180d2006c0c6818b00c2025c0078e03205600f400e893b128e252c2bb81870b060cfc1998427045210343b64097927a006c0c6818b1c0600f400e897d12b210342bb8583084e06340c38189106201543df4061812e018449e80d10916006c102818d067215f40c58e03129612544a784790196079435c420787b61c820f2c18b00360634701894b0aee061c0c485832072253420f840510620334404415f8d521b3a068c48b003608140c6818b1c06252c24a8233129d018600d800f00c20d5c245801b040a06340c582331302380c24a897c80c306340c3818900c21eac02c882e80c306340c3806100aa1ef204bc381003606340c58097001e380c1b4897c812f0e0400d818d0316380c1b4894a80d301a4008809680d30cf419c833f0666082c6f0401b80d20dcc00d89c50b0615f406884f507fd0346034837307da08c2034c5830b0206342be837307f6062c00d8069000200f4023800704b2271410383f907a617240af83a70aee227c43d8dd909120dc43a0857d0b060dcc1fd80470036005c0f2897313061d5c4c0401b86e6160c2be801b07f604a431a836d008a09544b1401b85960344274801b05860dcc02483ed1ebe40ac2fc89d11b7e258a068c2ab129203444f2818d03120f344b1830b1336083415343cd855625240228635025225ec00a85f913710c2e102815104ab25ec03c818703120cfc199818b002a26e4815822113a2084c41280cd10050346155894904aa0c2c068812906db08140c681891be218d44cd804506d90c2e2be82551292111c2bb851f031a0624153c1291be1034622380d084ab252412a83cd12c503460c48187106e062c40585810afa25ec24080d1118d0956185801b068e111c102805b0b0215dc0c3818b054e277425d84951036232406e891104aa361a185c347079a258c1858d86879b012431a81ed06e60fb47af902b1b8227421b9c18d03120dcc1e684c51cbe2522262c37305550f361b983bf05950dce1b989c1077f06340c487c886e7004c0c681891cbe005c49e436d82a2258a165c2ab129108c611880130557003c4bd423193822522106c0c90461081e0048634840b06340c4805b041a24fc1038049025201dc1e5804500b60812103c05b031a06240348635040e262212bc577031a061c2c1833f0666062c70185e08463061c0c48517009e04aa106c05b001e25c2103ce610251057e0c6818b007a16d401d405f831a062c1d0803c80bb102c774405b8596057c19e8339067e0ccc02d89b3002a375a02dc15f00be017400d805b008a1ee40cac2c31b7d016e02d815f01e70cf419c833f0666378404bc0151279017e165805b012e04a4061805d00360b0c079805f004a18d449d8dbf128d03ce165805b012e04a4061805d00360b0c2c08577030e062c0798635128e36fc49d8025040e03da079c0c3068a3b0a02dc18d030e0cfc199805b059603cc02e801b012e030c02d82310596061c0c5802501ea095c0ca815f067a063419f8009041a00ec0f086a10b6908c60c381890fd5082e007897680b7016c0af833d031a0cfc0c5801f041a00ec1d082cb03c1016e0af805b12be00644b1405b8316061c04b80c3003e03dc19f8333059608842be858300a60fec094857700b610841b6820c840f12e41a4800c82bf025c094819d0186017400d81870316007c12680f4812f025c000805d00360ccc19c81870312030c09582e10b9a00b42c1815f079215dc213409780ba006c19983390416013c17085cd012e0f0420081870316030c02480f7041a0e041b68367079a25f204bc05d00360ccc19c820b009e0b840c3818b018603d4024825701ee017c1a385810aee160c04b820d040e12e41d383571255081e0c685830afa062c1038e031bb20ffa04bc5cd068e16042bb857d0b26165c04b84b9125608c485d83e5091108c62c1857d0d5a11e41ff420b81860d1c006415f831a061c19f8333009a08c4165822280bb06340c3833f06660b2c155805d009a03ce111823080bb007c079805d0556145406186290a2e0ccc19c82e106e6098a079c15f00ba0b2c1558515018618a428b833306720b8413181c5067e08841a38961132e2764167820b01e638ac0c6818b00920eec1df803b128e377c02d420b831a061c47888ad00f61f920afc1870186062c0af405d8316061c061815f0316061c061805d04fa26b202ec0c3030e062c02e829b13590176155834700ba0124715405d80ba0aac19c833f0416172c06185810aee061c0c5801f01ee268425c8dd1040e083202ec33f06660b2c11082ab068e13144b0894700ba0efc715405d868e016c1dd8e2a80b706340c3818900ba1f5c29688d900b62152296c07b00fe22e2155c0c3059615dc0c381890afa062c155851f0a3a386c70f8001009609f407b848b09d2131422789d6898b13a46d1844f12d10aae06182cb030e062c15589d50a5a0094262452d830e0b2c15589d50186062c4b3801f1d2603d2155c18705560b2c274818d220e36ec05142ab8556)) (q (ReplayFast.packedGroup 6 0x13842bf85791be60fea3ffc1f504020bec0ce433980920ce21d3c2ef074d1fee2a9843303f1138e271868a8fef156412a47f3890e1184727826b09aa14ec2ac856f03f113261c78597095618841be837700060204264845c8fd714f4320436d86da376a3f2c04906650aae188819d03360ac415547dd935622dc01c8e608fb30f9c72747098966105c1bc43578b9a0c9c1ab8513078d03a62cc89db00420d0c1d084610dda03a401f843f1d92022403387088faf08740d947cf99fe13841598b848f930fdc3764221865a0cdc11047bf87ae3e623dec62108b61164281849d03f11ee628b83e707ba0f8c027847103f21e9c3d5c55d0ac243023d3c13302560bcc82c47a582ba277c2a983ed0f5e04fc1af84dd1bf607e22d7c6770b5d10760208f0f1be506be0d781b108390b5e2cf8f8484cf4094133843305ad1e8e095831502611db628a845a8e8f0b9c1f384011b6d0f8613f83e1125515f6061857d02e624823a0c2970be91b2619186c88b0b17342c2473f85b61aac18e82628e430cb419b82268e1308f405f46fd8aa610922ddc015190d006e00d8db0849309242dd904e8dbb0e746f945818b02290c0fb8c32862b0c540bd46c98ac605da17ec0451dc20bf4038454785e6151a35cc6b9195a07dc52d46b983e607c454846a98c42129c22e46a184322c0a346c2ef062607d2338c02f0b3e06dc7c2819b0332107618c841c8cab267c183820b0f5d194e23881f88c8f161c7b9463b84160f1a1e6c47907990dbe1df90c9095a00b420c841708ae11bc1b7463589c6180621a81f88bf312c41bf40a78446029a2f5cbed17f2124c5f84179886601ca0bac17502f117865ba81f7142d17765bb8c9b198611b45b845b5802a2d9a2c2c509078d160e2c285830e121b722c2cd351a7e11ac5cb4583972e1c245dc458183e207cc52842a38b3e0a8c867855303f113262a9853308e20cf40fc820b099115f649084af0252049c13f45578aae157413f45778c0617ea0e9c1cf03a607d22b7c4330a5b0e641ad451f88b2194c22e450b8c3611e421844f5869218946ec44cd80460d1471781dd01d61bf4262c397004600fa23bc5cd08fd10c621884588037006c479444980362572218c01b1179107600d883887f3006c36443eb803627ba1f0c01b11990f6e00d88c287a7006c2b743cd8036238a1dfc01b119d0ed600d88ca874f006c1f54373803623021b7c01b12690db600d87dc86c7006c446435d8036142a1a0c01b10810cfe00d8476867b006c20e4339803618ea199c01b09990cae00d83e0864f006c869430d80360ed20fdc01b03f5080600d82008617006c84842ed80360d8a16bc01b06b90b2e00d901e8557006c81742a780364082146c01b0655096600d832684af006c7d4425580363dd211bc01b1ea108c600d82d68453006c73e420d80361fca105c01b0ce1081600d8e1083f3006c2c241f580360d020f2c38b07ba0d6a0c6c01b005201341bc88cb0791062e00d8417137906261f2835e830f1cec7c18f8e81d315a42ee80e913f9057e70f862705be09f478586aa82530a6c48140f38332066c1ad8df30bd6170c2e3859509be18f415d868a81c707f4124819881c3103410c90d703ce037e300887281b3013419240d18036166c29984810956433c45d837e815f030c1464061803603141c884ad06f20df42c480611be60ba4803843308e222ea04bc59d1b8501a62e4907a80c7165c6e2406186de0d6a02fc62508a9016e7b4844880ab101475c401b80be018c02a801b0312063473083bf07ee081402d85810aee062c7af82590002001c022806905321ee4701803d09820d5c22c896d0e8e1f64030406980aa018c00d8189031a39841df83f71ebe001c05780450002096404b820500b616042bb8583031601a43dc8e03007a10841ab845b097625b434640af80c6015400d8189031a39841df83f7008e3d7a04bc05f00aa006c0c4818d1cc20efc1a1805b0b0215dc2be833f0666062c28f86290196380c6c38021007a0d5c22c84c1213e0a64323406980c60c3202fc06300aa006c0c4818d1cc20efc1fb8f5f0002018c00d833d031a0cfc0c5803b00be0782031c055003606240c68e61077e0f2c0c581290c6a011403189671c0607d2031c055003606240c68e61025218d40228df10aee160c19f833300c640ac1108425040a061c4ea89970816054410c889080c7015400d8189031a39840948199037a31da030c055003606240c68e61077e0f2c1d789e880ab01540308063001e00444bb406381e6018600d818d03160e840ee804280ab006c102818d031601a40308097001e380c815897900aa02bc4ac806301ba368a057c0cb00361b1c12b406392fa15dc0c681870b060cfc199818b12b208a4213840d0e7e1e9202ac00f205625e40c5801b031a380c02d85810aee12ec02a8063003a368c4ac4055840a06340c381890316038c3fd80550f4d025e00d818d0316025c701894a812f24f44a8806100d2063c1028583067e40ac04b80df0c26251c0c68189067e0ccc0c58223042a203c3d187f703ce10c411b860305da07e4057409780d240ac4a380d100b60d8419f833d06660ce40348061012e19544a882050b0206242c1818b04fa037429282750d1e184c06c87ff100216941b440d981b201a402d8361067e0cf4199833900c2) (q (ReplayFast.packedGroup 6 0x25ce00a8b888f8b0e343e24971837e31da3d8c0150f6125be00a8bbc8c9719dc3254775802a1dd24b6c01517650fd61fa835892d700545d24969801e29aa4b3c011140d259600a8c9692c707cc7d043d583ee0f524b0c4fb1ffd257e00a8b9a85bb0f2c16e495d802a2e723f3c003000e0dfc3f3867e9077171441d85be90f321e42df495b8432085457e49598a0607e232bc68d04c508e611c823d0cad0a3e10e828f10c103fe14f80fe854714cc84282a292ab09841558dc892a700bc2cf87f798060e4449187f706f5248e09f8fae92070e0c7668fe106d10dbe062836e86af01241ab48778192240a229c7c908a513c615884f08f9f18a43e7418d883206322b7c56f03390a76061829c8f73188c491473f8c4e1cfa361c0c90f710a8e01782a28a9f16743614031868e00c2048c56101210c3e2a7830e8faf009c3eb4709805a1c223b6c6250ed901860118060903b008440e467d85ea19f23fdc5350ff516de29b85b68253030c09445638ac621da3f7c59b0fdd1f2e01187ca8c830bec32042498cde156c3354203a0120fdc10180d3014a09246f1856e8cb308241208fc48adf41f41af455d818600ac14b80fa887b000c2cb856e86130d6c2ca843d06121a042ba887889b319cc335865911c6157426c81f88f7b1ef40f881f314191e8600a87a086170c2c01e490f83e23692250c55903f2128420f40f589b2136c33580f5121d254626b803c861707e426d80bf048e0c2a4a7c01916f925361cd835a929707cc52f45e18bc207c40f98a249293437419a8f0e928f006469b45eb8bd6251c67884951a0d251e24b849919d124fe00c8c00927b0684681493b87360fbc1ad4935846e0402493c31304ad248629a855103f113ce566801709e51f6e20687da9187230c28881f8919b0e7c6f984e100792006065829b025212bc156c0ab055919b629582990b3a2332156c5250c5209fc119866d0ce6165415645238aa213042bc8522853b00b41a2829b0c4604a42cd88010b250a3e14e828f03e921be137827303e907be0f7863f1dd920de2e6851507811ef650181f715ed1a7e1f287af09ba0d7a31ac40b1f863a3a0b0c69f02c1104625584170822166c0fc863509be0df400187bc87ab0f541c345a98c421172229d00907ee029410180d307360e7c4fa803912ea01da172c6ed08c20e847178d8f03ba01b4153c04302470ae478740759242048c6c38acb15422fac1538bef00ea2fb417283cb1e690b96490812315422fac03a8bed1b0e2b2c1538bef080e36da153c9210246361c5658aa117d601d45f680490caa0f9c5fa86ed17e6096610c883682471bec03a8bed024637cc1c08daf13ce2fba091c45f054e2fd400182e517e62fb4003812317de032c1f388b717e209641c086030b0e16342e6844b089a122c2f584e90b520b9c33a867882470a9c5fa80cb02462fc2172c6ed074238bc0ee8ec0854f40241fb886e8247000c00384051fee0ebc7f58acb1e960f2c10880b102462f1203ac92100460e447278e47054e402445b83cb07ea117c5fa8bef00ea0b945fc859b0f9639342298c0285cb0b945e28e5d17e206841818bfa85cb032c1c28bf080eb391c727839100460034712806720aa3c3c01e40318092034c03a803105c924861a186fb95422faa302c6fb0c0a321236ec4df0db9244600e804501621c8a221c44306b52416017859f036d03ce0ee83a101e5240e28b804f1efa0f0c2c684170822116c22e87a309aa14fc0fc40818b2e0e3c2df84df010115be1c7856e81c3172c1f280e08d271a4c2ff467f813e19fc05048ff800e142a47ec8fd169a301c2348c2491fb23f45a5846d180123f62358467168923e61e083c5009e1482048c345068e024421048f784962412479c0111429178e2a085e30d7519f63519066861f0c3c33e4445888a092c30848f1818e006a476c0c5005618a414b88eb919a097a471c5750afe12ea46fc20d06b523662e683c0882b1054014838b06f1233e1ee81f886af17347b588b71b5e10d41ab466d842e02ac33643b587820ed41bf48cd8d1a085a465c04f0a1a15d42b882c70786172c1ff48c988f2237a06cc0d9009a0c9c209899e905b099429243178cde19ac18b882c8d1b2efc0dd90990d19231e02683329187117422d88c1894a22fe23a81f8917b01c486d807291770a6470f45f98b3617e221ecdf3061210f419348b988260f122b7c37d06f615bc3fb48ad86fa356c1bd48a1887a0952179c2f30299227e6e683811ece41e2446c02502fd222e21f8e4e90e714ec0fc4195832a09820d7c5890372066c0db81af033121862ce802711162efc0fa4855804e222a420c5510a4520e62038ff4906f10346fb483183f607d40e38198905f032c00d482583ea07ec40cc1d903312056023813289e30a840e381f4835320640d481ab033106a640c832111ee35cc0d486cf105a1b342b986c320963d3c34741a983520c8440a881909e106a61908d7311ee20640d4827103ea13c611d81988353097413081a909e1206e0078b8e90330c846b9823903ea08040fd8dff04ae23dc12e81a905ed205616a81f51ae6088a407c26d04ad20362038e8b06bd03a60ea80e89017013480048098b3612ac22e845910070dfc86785530a6642140fc48018b1a166c1bf86730abe0c5c84d44e58c4212ac2a443fb89ca) (ReplayFast.packedGroup 6 0x129424d84790a82376c0fc4e31803230b2475c62911d538b62b689429c5330b400a8b5a8557149415581c4821b04343958b52821b1254714848b07522f0c3158447003e2d4c7ff89370e72187c0848b4d01f6043413d4e2985362f0a6adc4931d8d142628985091be60e7e1cf8d5a9c47003c5a942ed98520bb44954e1b96a6003c521494d929a22fa63fcf330505242614c8217058619b40138e9715b10006013817f13ba074c76481f512120ae4000455d8aba07d474b89dd15d1157615c826f0aba2d9463f8e1989161caa346c68d04bd137627084dd00790f6e31283ff07fa11e423885cd07b642ea439c43310e502ee05d8021039e00ea0bec17d0079384600c8b9a9c1f058c04e41138afe044a706d095026525962af86ca82eb05d407b480f92ca2e3a3c5c2990c46167401585290d1a37d235ac3871d0a3ed2297c6b50a5e11d449546698cd21e2c33946078c0e203a180c301028d114633c8419009a11441e149b988821eba46fc5cb05fe0c1a221c04908ea26e446f8dfb088622f246fc47511bd26e628b88df84fe237c17348d78b96235a209c413137138264e0817e85ff17bc17f80f887830e341e0460f8f5e183a43bc04f0a2e3df41e18d8110ed0a8e31480cb0545381e26e84d7046537160248654890715c42b98482918711d44ac81f9078e3724003845c86ef11d446089351186147c1bb438d88e20e341ac43c19c0e07941e084171b89381e6ef85870b1a0d7c238847506b60e2c6fd81f908ba105c001837e8cf319e482f46538a76194a02fc23700bd00960128ee49bff00a41bc4dfd80460de26fdc47112b137c640586798b0e223a30dc4790c36115222bc45d08ae186c2b644118b36188420886788dbb1b746e84ded87ce013c06487a69bcb007c02048bf89aa22fa6f0c603151d377e252849b119e377c1c5835a9bbf129424d88cf11820d7a1e0c1e512b20f0254fc94b153e07c4660494b83ee252a5dec0c9177921de20c88769b2f135c26a8df2873700741cd80b9007915062a0828287eb126c25684a507220fd40fc80bd1b2e380a6eec3f106b50fd623a83f49bb70e2c6f94dd785763dc26bacf071fb935c66ba86031ae137462cb838f10f118064678475106e18041ad4921884e20da467c3e3119d0fa602783e906bb172c027835d07890fa62e583e907be24841e94b8585662e140894dc98aa215641e048b9809a22e26e2cfbf03f136ee1c090088a6b417c29a880a9b6f295c00a8a189ab70e6c0fc43f387e63efa69fc2eb198614b61f7852c999311b43194cc38c4a07e411b84a908b9309679b845f0861301e79b845f1803032c2184bf985d212b42c48e1897db10341b34b77859e2dda151c59f08b20a8c22e4bbf8b1227925dec04f0a2e0efa5cbc1bd1b192dde27e869a969b098c177825e900f006440349598a1a2562550c3e907be07e2528c00f14e128965b48011143128360078b9a903320640fa41c7838e07240fa42fd81620bf206cc04d07ca1a7c183835f1bf6036424145e78bce3d324fecdf31b220d6a4fdc0cb118d064e0f9819293ef1b042bb49f389be08ca4f7c6370cd50a8e01782a293db143428186530465247600c8a7c81571144055891c93d7005450e49e98d0e09ea4d4c2bb04f521be5158548811321bc2fc40018002010401d8089047a39ba35bc0cb0d6e0bec4d449e59b7e3d846d149e189263ada4eec1cf0fad04c649580c9038a261409849db804e1a324ecc2650c5d195e32b825e93a3136c49049b3868a382215bc03513590a9603682a485630ac415b85248977135c25d472386621c8a4d5c1d313b5262e1a38f7880e3366c03845ab8b56012c0238a049027103475945f99352404c186c28703e9061e186899113a217e464b8c9d136616546518db50006001c200840d15da061c31dc0c317b517e62c38007015a17e445b83e71ed6270431d45f990260e044e8830d0bf22db44c5859516e5262e4a28b788bf30c344c08813070227444a285f8902727441868df308be204c4c589d713563b4c2fcc5f90b2a269a4d5ced316e616545bc473b82a21cea4c5caef15ea16547a08af8902726ac4e8830d1316165440989d793022db2409c81313ab299c0078b789027000c003849306d610040c38813001e030c51749d181961cdc4c88587000e326c65f80ad0b2a16646e58cc519163e4457989c1138b003c52f49c1800e36bc45b8f6b137b11bc26e89b9883607e24d9cc9d0b3232124d5c98b0b32266e4cd8b68934f003c533499b801e295a4cbc01716f1264609086be9147127422a430d861a228c06586bf193526362e58592914710f418680cb197d17e60078a60861b228c21e830d018e30c2146c0030f8a001c1bd85f9051a07e46fd83c291470c3409080c718510c36090830d131a328464e8597114632944c8841915da264e1678e96932304842cb88a3194a000c1bf848b1d6d26367d9830d024226346508c9d0b2e264c451c00b1145263621e898d087a0c34664835713150c3609089910b0e165c1868c9c932326442358f19087a2dca4c8c991024220fc4c9d0891949264621e883f131b4224666430d861a262e530800f16e526261c6849b06f9260e8018cba9303003c52d497f985e1f4c616497da00622624bdc33720d51c8e123872292f304dc427497784263baa4bac0151701)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c084812911a20bbc6de410d9856043461a429b96ba178c02d822f02c2075c18b829b0f712cfe6f9847b0db527a6632884517ad0a6e14d81d68f73111c6158937089e122c24a8bc3021204a43dc82731b790c5e31189bb062e149c31bcc2b186608542028fea862f30c47c68c7485db0bb422c422f82c2178c02d822f062e17ec0b0805b1eaa06fc0d2827d055a149431b8e44891f09f40d2431791fe17ea117c1d7185e30c41178c2b062e200461c43178c46032c0eb89bb186610143ef8df915b23cb4521422f8196188c1a184ab020627a41198dc3045e11c4334429b86d216d20b0c3170bc6016c0eb848f02c21fcc14d88cd09f227e459f849518c23ffc5ac4b3f97a63ffc59f48cd98ca2d9c5eb8707190105860eb805b0bc60c5c24786810fe60a6c61683431b861a0443f879f092a23340b04c2d83ae30b46154c4f8d0a27f2247cc4f0c4626ec61982151fee3fac2478ad9080230ac0148fac987f0e841fe431780b630fc2f1430d8c460c5c131429b8c460424094829b05de0c3261fc1d7187e313e3f98015091e2d6261fcc2f0992123c6154c2d8c462b944228bc297972b746c38a4696c317ec6174ae582520a6c18b49ef9b0e2b92401c4ab0c42040c22c80231005238e1088910891f0854202848e91a3042414d89ef0f711d0e2578742919b09f4729484180321c0a02dc05b0b7f309c1c6c01516a9016e25d8999071a21042f181d70fee16fc27c805a86d30c0c7a3905a80b721fc249805b06d1221647184608b7f272c632438d9082178c4cc838d0b7e17ec3528da11ea921fe00a8b588d4b032c314827d0a4a1a9410b45bf8bc6266442085fb0a83032c2a0438d871a17ec2df86ed07963e6c52545df96b231841348fc908c116fe3148dcf07421bb417585df0b8616fc158868a871b0d0c43f8e4907421bb41e5838d1f3631c21c6c4eb0bbe22121bbcdcf087a0e3c2ef8609071a0ddc1ac48419332178c0eb8c3916c21fdc4668c2a810342bc6d380811f55150646888c90a8221025b0cc2f0cfb19f45adc27d1d4d26664cc8b5b07e12d763fb85e296b726642f181d70c4e26ec5ad47f780461fda5adc0b5149700545b049999332178a4f4ce330c3526ee1a18dd8933330dc0eb8f890b9209522f1c5e30e05249610a84051d4523d685b8b5491c7117c82d48cd892627e2400c405042a07ac34983b28ee724ac29182328d4b2d34170832f04f517ee00a8b5c81bf1b0410a8da501be17ea33ec2150ca33a7c10b464195be361c52445e380323d8a2edc01918751556245827e899b005c5b244bb986e0fc600a8b6484ab02d4619424584ca064a0ebc2451c522074637825518b2075c4e583f084cf099c1ad42559c5221c412242499ae6080449241618d02185c335866f0916112c1b4845f070219041ac81610bc5045e2ce866b0cde09242a2811711c612ec12a40899bd20222262c6230532195a233c4671e81114e2008650848b09142758c3e848b0fc41228e2906fa2d6c0de819b033209940f684c518da12c42298c6a898b38a40de90aa88a7114c72c44b7914a1712258cfcb0bb50df62cd839100460df21fecde5021e27f21bec37d124612c412a430da1621654353868113d10a7625b829c848b38a463783f1187e075c22382451796125c142830d18d238d45cb90aa861b363c376846101e60b9413a853b1b2215fc1fe424587e238a40eb8c6f0686111c061801f1c56006c5ad809518b2124c1b48381001e0d6c4fe8a4b00ce233204ac01f0722391c72789fd094623342708dfd00ce34e407b809502b103960ee826b099a0394262808b11e908be2aa86a51285075e714824518ce08cc13f830d12520ab40558295187e0aac13881f503ae08bc0cc430d98de38a4633882f18da0c3463482451c750c367148c67048a08cc3b9830d0f9e0fc40ee86ed074203cc1728e690ca610fc02143f196b6005c627430d83ba38bc41782330692007c18686ed074203cc7128e691376194a186c27f0c520fc4186431184ea36c40e283110cfa1a8c35982e0855b09fc15682168e87200413f40ab853202ac10b43f18c52381c2a4430d803e0d2402089990a9109161f88e29103a38c46368245185a31a2122ce291c620fc42cc81cd2096066c17b8dd70b8209141f8874305220c32718ce29105e319a616c48b185a3b1c6374c2d87e209f471481cb004239447d181b28e870fc46338525042e1d0c570cd73129b072c0108e51124e06ca0dac1b5124e412a3a1cc670a4a18a40658b4d07e20d247188c4f0e861d3e13d832f067640f400082268e87085c23c892b0aa214dc3a143f195c2392c6348c3f0916319c31480cb185a31bc253874f189e10c45ad88bf129a0fc472c4c2d98ce3684616882f1c692b86633827d0ee618a410b82c30e9e313c21884711cbe31bc25784a7170a22fc1cd8e9715c1391631483491c8a164a72fce4b18d2319c3b9827d1c5236c463686290a4a1d3c62787fb8ff610c2725c74f189e392c7538c3e9cb3003c5254e4b84fa319c29282650c521dcc7258c6d1caf3f242184e5386d2429c0d24e4b98ce1d3c7254e4d86923652725cc4f1c9311e42304e4581962d3410b86a78cd61a9c6de48ff869223fc1e68d949c7f09f47634e3b84660aac3fdc45f04ca3cda30dc3cd0c360a0c4c487fb06fd38d67638c6c9c67) (ReplayFast.packedGroup 6 0x16c25d80df034a162c2c485a11bd209541db8c63108a2f5478182970a520b0c16a855c876f075c02d858b01be069414d84bb0b420edc12a867b18c20fd45e4842316b10fd62c583f51e0509566398c5b1ff22f3478182c31d2e004412a43b78976069402d85a11bd2075c2c48089066e0edc2a08c63108a2f5478182970a520b0c2ae454183ae02d433d81a50d5a317a1fac2c31d2e19021dbc1d701be31cc05a86ad18e10bb614b89dc8537075c02d810d184e167461b81a51856101406f8db5185d0696086805b0b3e166c62481d7016a311425d8c27034a310c6248011148a1ab462385af070240242ed41a5821a016c2cf8c2701be31042cd8c49037a069414d8bc52006006422f8e4718750a6e613801918760e441fe41a580b6167c086859b1892075c05a86ad1889043606f81d7034a043414d852705d90e3600c80150e06193c1db89cb0e090bb66178c2b108a1ce214dc10d09761dd4618425591e62b8a086c10d0a4e043425d805b1b4a243c349410d834a075c25d80df185e016c0cf85a1021a1ab431b41a5834a149c25d8f55034b016c2cd80df097630bc6188c37034a000c39c8497050a3b1c61a86ad07e906960eb805b0b3630dc25d8c3104aa08540f582c30cd2406206fc0df00b616744cc829b071a166c0eb81bf034a09f4156848b002a35fc5ac429b81be0a6c0eb805b0b36167461c8c27100230aa06fc2ed0196266406f829b00b6075c00c87030a821ee443f42ed85da037c40b805a85db037c4cc829b05da15043528da08c5b006438042ed8e06006406fc0df1856032c14d8c3703ae266402d858b0b1222146148541186a19dc176845f0c5922166c9840715b222146c38a4281bf0a6c61c805b1232167c6138c3703ae26642c48587042a15dc619882901be2f0c1e58f5905d1266625d8f56924b16742cd8c3c9213031466148178b3e0e323cfc8ab14a90a6e14d84bb00b61e7c2ce8f550a4e0e323cfc79f053612ec02d81d712123d544928999019627343dcc0110b12162c2188fd108be1ee44f38d87142a205c52949e79562205c57349cd8196162c61d8c551ff22f1c78182c31d2e00445e549998b1616240df8c77037e032c0d2801104fa2f2c2928265002a10c45b18e2716c9249600a88ff16ad243e2c58bbf13dd242600c829a8f3f0a6c02d879f0b3621fa3cfc0cb053612ec02d85890f3e318c62e8019189a2d6447f890918c1190600886408f3f032c14d84bb00b616242cf879f1892310c00c8c3b16aa23fc623890984d230923cfc29b0976032c00c89090f3e149c63c479f8196018472387cf0f3e2e5c160490998a625c40088add1156291a14dc4bb1862016c0eb829b184e167c2ce8c2b186e101412a83b309d224ac356845f1de230d214dc1d7097630c402d829b1856279c202838107063e94614488587a2240a14dcc310b3630dc10a829b03d60b0c0e286698d5a276461a45df9afe122c74e845c8977016c2cb85950b32075c33485df097624242cb8595121e26642cb8c65110a316a25dc5df03ae016c2cb85950b3212ec484cc49187a19ec62044bb83ae016c2ca85970bbe12ec1f889091332075a484c1d700b616542cb85df097619a405a859718be36940f887c91491177e334805b0b2e16542cc81d71212177c624890f9906200463145df83ae016c2cc85950b2e19a4484890f071a075c02d8669121216642ca8597121e075c2cb899911fe177a487cc27187230dc4928c2a921316642ca85971212243c1c64999842a101475385ff0c9235fa487c5990b2a165c48481a3842a36940c881a29213309c6158215186e242412a81a708ea032c1428d3f178519a60eb805b0b2e16543348f6500323154626867b18a123ce6c38a4c8cd3016c33488f30196166461d8bbf15b923ce00c80cb0b32309c5df8ad88cd3032c02d858b1b0e1664334801911e524267f9823291e730ec4878a468cd3032c02d858b1b0e165c0eb8c291856290c1e889cc840b19a48408204897712ec61b45e3802a23ca25dcc2b0cf630ba02dc9f9121226642f1805b03ae0da44f4405b93f2075c25d85e300b61dcc7f68c5a93f3178c4a9805a934712544fc49098bc612ec484805b0c3e26ec14c8021037608447758a4a9213266425d85e300b6075c5e18909185e254c4228c2a933312ec02d897f8056030c262469383e2293a25dcb5d0d2625fc25d4989804e05fa4bfc1d712fe19ec43f497f83ae19ec61548eb93461c52349c4bb16ba178c02d869312fe17ec47680cb01d20084475827d0f3e00545ac8499136925fe3498b5d0bc6016c6178c2b186a23b40658bc30932008407488eb1c7e30c2349cb5d1332178c02d8b6108f21a4a0acc8ed02b10fd64bf8c3282b300bc06588eb054626241a183911b2a0acc812803d0082091c04583f502b126d65b28b5f1d8e2d8a47ac027043a26d2468c4f90e29114e81d845313f123363138dd88ee70084336468d8186189c01582970d1a3c0a349c8ed0ee516f610c8e971d1e102c34940bd817a16f23dcca551b0e2ba23acc27d041d16fe27c88f4862f10146c9405b80b616fa177c45f1b360d7a14dcc331b4a3fdc7db81ed0b0236ac56c422f888e075c6158c39126e416c1d8875913cd0586202903a80b708bc0b085e300b6075c5ae829b062e043417788cd0f3e27e424a887e85df)) (q (ReplayFast.packedGroup 6 0x14d44058513014e22ba057c08d0b9a168c0578c971f12061c3634153811a04540a98429061e0bbc654430f868e055e0908d8682a7201c0468121115e3c52057c59708fd01ce04685cd015e01cc2c2808d02ad01ce24680af011a17340a98073085e326a039c627011a173403980c3019e0cfc5ed8213892a3b5a039c2130092023408a840d081e0d9c0418381015206945ed865500e61d1a0a9c153091a02bc046830f1c7a32fa187c08d024238f420781a517c5054e057808d0b9a0fd432e85cd015e0fd42d1848d011a1a440a9830f1935054e24680af011a3f4c2e6808d0b46189c0a98347081a103c6da81a511262f9a246c0af011a17342468aef15e612ec2c2c42f15d912ee090822e891b02bc046848d195212ec3ec8c9a8977005c6e5822e891b023425d8585091a08ba2c2c5cd085e325a25dc121002e08bc0468b6c891b1734061883f067e325c5ed859b1f22328a217c33f107d02be0468333011a02bc2bb40e7842a3a9c7b081ea815f039c0468ed300ae299c2068213081e28bc1b580850916053c0574057881a084c04180571b490e2635685dc86671ccc52f430f842610346da836b06ce020c042848d085e0e24393875f061e17fa0a9c187019d039e199808d033e039c0a98af31952089404682131936079425d8a5e82a7039c1998417011a054c2bbca03001e2aca0a9c19f044a023438e81e5042612ec53087f70722054c2cd8df314c6299c22f844b1d4e19242bb44bb801e054c5b9820916ea1784306860311b9105e04689d686670234073871d0fe6275a073c70b011b157407384290afe023402485cd082e0ccc4e08338891f08546fb44298092173421483c50792144c19544298092106c209832b0b09105e046855d0092173400c801509762e4a073c4170aba023400c85cd01ce1be220bc55d011a006402487e5002a2af45c982130caa3bac5dc440f842610346e3413f80920f9c7b5813f0386103c70441a78b9a039e1f381c30a2601242c2848e811b157402485cd022a039c1f38f6b027e070c45e81a7011a38220d3c55d0b9a0fd4073c01501ce00642da40e78c82157420b8637002a17341a3801901ce224c5cd40e7892a012414280e7034e053c108801d08511906320801500322adc4b88b948c6f005431b855c8c8300542e6855d0c820d1c4498e108c83005431b8019050a368c55b463780321ed40d28b448abb1574008852713f61cb2293c0150c6e00442938a228c6f004431b855d082e17341a38893009a00545148641042a193e2f081e68c83267c2008db48abb1574008801513fd15762ae801104263b7c38d463780321c622edc40d0fbd16be31283db87ba14ec1f285150b5e001c1ed45bf8a2a032c12988c90d6d16be28a88c92072156c45f45a7881a086c46d455b8ab642ea2aec0190322004450383a10f5e16ba0bac0230946043c0ba4417882e157400c80150b4e1f642dac5271729169e2cb883e85df10642b9822f072a0bba2aec4170b4e11dc00c85b50fee067c2ae45b588ee1fcc0088019140e064627581911b81169e20b85270b4d16be3de8da48b4f165c008871a8abb256c76f80111505105e00a80110032105c50e85cd068e361c5c7854187ce22e44e044178032005420b83b689770f9c0e185850a26123e1cf88b680e70f9c1ac80491cc201cc4a486590085105e2e683f5171d103e04688bc87eb0f9c7b581c304160d6a1dbc01113d50e36846804286a7078419fce9907ce3dac10581c283c3012474c8daf1ed602b44de40a78052030c33f843f03f202dc1ca837913a201040f0832f121a029a19cc0190df10bbe79e869c82c340e40b084a509362a82144c5150b9a0ce4207815d038615cc144429b8b12145414d85cd079243241ba8417067d0a6e24d86ee85131b441968dd480bf21cc260805e84af401c49042538a2a09fc49584d50b9a0f946e48600845f008c4c541618eda40e431285150b9a040c2528160837f004454e41a5803e262a0b0c53d1ae904e6008891c820b04142a081d7021a04e40b085b4827312ec082836103ae10142a0810d1862364c1178c28820b15040eb810d01be12ec02d8589020a0fd4321813918ca26942d088eb1d762f241618f008273075c2a0805b020a043406f859f1896218c2cf83b10b7e0f2c727829a820b15040eb80df021a04e425d805b020a06fc321859b076e31944d281a50242416c1778c4c837f067c2d081bf190613e4129812120b63ecc62a42539d1e2ba4008879e837f162412981bf1b1a095c090885b06d21ba212bc01516ce13e475d82c3037e1624247826284a731ec27c8253179e31ec360819f042a07ac74782c306a6098c130828905261b34483822304ae08f411f88e90fe224b40f981f1150104162a080df021a04e425d805b0b1224dc615838d0b3608540f582c316a63ffc61a81051f1e1ce2082cc3918621b04131826104fa0abc139820f092e2f0c14986cd03ea241c11d823f11aa24b408285a7125d150606f8b6087eb2494631859f18910ede62e859b18f10e36615859b186d0a6e626859f187509561e58386834b06fc63b858b0c81043606f805b03ae04340d2829b04aa0edc2ce838c876f310461e8845108d095614d81d700b6037c08681a50b1609542ce8c41187a21145e2812905863a5c0088adb1b0e291212ac29b03ae) (ReplayFast.packedGroup 6 0x3b1c5cd46f793b2098228cc6290a323f0416f8e1f20fe1aaa263c62903de376426346ef9e5e0eba324c0b515ed05160a28614898f3bd435b40eb8c92122c2638e8e81cb03ac1a2802301ca0032188c0cb06211a9e2c686a686ef165c1bb460188e21802374c4711185194e6ef86528c6b15c431a46df8c462b9236ec57f0db91b6e1f288d68da30f9446f46cd84761c8a146c59b051908e619b82388d7f188c4aa436f86de2fe229bc5710a6d0ce60c783388a5f1adc29746078c0e0712040c59701011af623888c08c1f413c30746a58a2e37b22fccde90bf11a4e06587ce8cff188440444c58b3a131233bc3491db103be2cd87c48133026407746698b3a25fa048c439012119662ce895681eb15cc07a418b886a062a329c4c90b2e13ac04084a50ca513ae1e684ea8ca70e3c4508f1a8c9f165c0408dd11dee0cec3454649841e208c74b463789fe1eea31ac0cb0a0e18d449545378a6e0fae1f5892a8c6b14fc3d144eb9f023eb423c84a51bb610920a2c047019215c40a285070f4501660d18649198a18dc579840b043613ac1a2803d01060b1402c8a5f1f1e2f840168e43021a18d46be4649834618dc579840b043613ac1a2815b007a0a745f080831b8e0b1408680591626297a31bc1a309d6056c45583328bc7137404583788abf180c42744eb83463f540d18ca9034613ac7e88af289d70d0c0ad81a31b0e0cca0adc1a3007a056c2758ca7007a068c65a8121193207445b780c70186003c0868a5d1c8e0df41c88cbb0ac61cec57844eb82b600f40d18cb503a2068c01e8121113e32620adc4eb0346056c39c8737024203f431d415b89d6068c2f1812102b61f3407e8b6a82b713ac2f1803d0abe003c09084fb1ffe056c2ae86368c833ba42058aec8c6f036c0d18ca314ce334c72383910d5a158c667880515f1056e08a812101b6068c2cd837d02b60e5464f82150c06201457687ef0d3a10042fe45e381b613ac0d18dcb001e005c52f8c9b1c8e0e4480485631982201457944eb834618dc27585e30f861ce22f1c637108a13ae00181a3007a067c5b6862d13ae036c063810d09f63ffc65786ad195a201457780b109d606f436b832f0676178a31bc1a31b9632a400b8fed1935158e00185628c5b030c5ee45ff915628a22f1c223122110560228d8a85d718941748505095a105417545e19b0e2a5a2efc0b10dad13b62768d188b6b012c28445af89d213ec08682df1db9161613290c28ac71bfc36d455f818e04322aec4970eb914d600a889a8a4f0064693451b974222ac510450f880a177a284c3431b0913be2498495181113b64558a7e89772e447968a1e891f1ab4690430987420c2222ac0b5150910be5ad8e1e88531ab4358827a87b70d0c25d43c9868636a21e0c04700bd07be0f78eed1c3e0abc13d86b10d6d0e9679986ec85d711c448442dd802a2aea0bac62505d212b428781750a9103465fe8c0901a20b36255859b18050b2e6dc84e90ede1172068c023020612ac3e580d108b10a262ac89b284630b7437641df802a1b7a0a9c5370d790446011842c81fb0b74727405f868a3b2a01ec05f007a023628a85cd00920f82039c6250a2a173400382cd079216bc1f18455041a37ca01ec03d00e6017c312851504fe24ac24583db1d7a20da01ec05f0c4a145403983c1007a275a039c03d0729017e02f803d02a601cc04c8c2e80bf054c01e805f0b9a0fd47ea405f82a60ccc01ec1530512017c37b87e30a361004165855d07ce1fb401e80191a6a123c699403d868e146c3f18eaf0fda10a437b804d0b9a007405883a5007a22c444980fd0222077c41d82310b121aac2b190410139017e144804d011a17341a3819f085e145431288c7059a0f24864880b0836209c00c84ed018a224c02f82eb0e0513b62d087010ca6228c467442f851202340a985cd00323144008813f14990a26276842f0fca02340648049059a0f9c31640af904e0124057829b051113b60a9808d085e13b43f183e71f9d13b62e6801907ea3142217c0ef085d0f061e08ddf0b5e1152217c08d0bc50b2e06482ca82a7054c04c80ef02a5055e1a38ece82a713b421785cd02a613bc0ab813f1851055e276834702ae13be27685cd07ea10bc7b2815389da1734277813f02a5082e10588b682a713b40a984ef885e2102276c4ed0132149c2178e1a89db149c21784ed01de290a276c0ef0a4e10bc711448d8e8a30a204cc0c70a361bdc026834705be02644e440ef809e146c37b85cd018e03bc24644bb818236a2246c0c70c4e0b7c246855f0d55123670f82df1e4a04ca077c51b068e387c16f800d01de04ca217c44700e50e56385871c84530e54114441794c6003c5ba433f8d5e04ba177c85d15d9061e651801314cd054e2e683f4815f166c42f40a787122dd2039c073011a17340a980a71936061c04680a714be1cd405740a7822a01cc053815305de173409f8347011a01342e68d8b17b60c3e24a84ec85df054c31380a700e6013404685cd068e362c36380cf0e3a036405685cd05de28bc50b849506d610041e484e90a2614247ff832714c90bbe10a800f0c9d078624984ee82a701cc046834702a6078435f8d8683c3201c0a9c121015f1b1c03940a780e6054c0468115015e029c21482ef0b9a325c0c3c1e1107d029e026819f0b9a045420b905f0832))) (q (q (ReplayFast.packedGroup 6 0x4c51d8a13147e0cac2368e5b1e6d0a161428013002e288c7638a268547067c031802901960d1403b8d8310e202e472688af0e9a018c01480cb068a360c03c82290c6e004c2d5419f80ee03940cf412580c609fc119821b0a0611442b5812507fd067e0cf837500c6032c03b80b9162a20bc45782b31a5a2ffc694848b05450ace13f83110435067e1d4837500c600a4065834500ee360c58a882f0172086c245819f18162f1c51983771689067e01483451b06067c15982cc8173018c0148e4d105e032c314837f055609b467f80b904660dc62a48e070bc502e6155826d0b0e032c79180630052393424d83711cc61ecc0fa80b9046f08dc39f437f868a20bc3148dd90d6d0dd603b887106e90dde27f82cf1b590dd6031802901960d146c1865286df07ac1d982110eb50cae51d8ec7147d0ba6014821d0d9a2412166c829146504960928062812707547c587530125049602685cb024901de0658076824b018c014841902490a6e441896506fd05ee11c8222824b0f1440583df12b2126c41e4123879e0e1a081c5cb08fd02f658a8062815f04542cf80b10fce100475c40938126010a03bc06311561cd2031c06300ee18a406584eb02f602bc256802d024a040a057c2cd017a02bc091829b15b62b1c4148ae885370b3409180bd019618a414d89e51789048e03b8517024609fa14dc0af017a01dc27580cb07d608bc4e38f91099a1982081c2e901ee08cc1888503091102be057807709d6032c031859b0956040c119882f0a06104426540bd817a01dc27580cb045e1cb205ec077015e13ac065822f13261c32057c0cb00ee209c05780bc8453004c53d416186f21434114415982b23a8c69d8df71a81056669e8df71a85049628b804f1b020dba091c077009e032443b851700c6126c25283e906561e8c2a183d30b1a116c4c28376817b145481c816106ea2362057c077015e173403183451c020a6c003876d0d5a18fc0cd88a7033901de31480cb017a01dc09181251621048e031815900c218a406582ab0862048c033451994de003c5c0415982b2131e31480cb13c90e2e26385870a310b36438806282b301dc031887101df219c66c4063871613ac03b806305ba2bc2031c38b09d6018c1c5807701de0b3465d40ef82b2018c1c580771f2201845ef4063871613ac1c5806301de01dc4b64063871603bc314806300ee0e2c0ac80611f2225c460c4159871601dc27586cb02b23222365c38b0d9613ae0f28ddf13da09fa031c4eb00c51b2e03b8975071605662cf81588cbb01cc81c417b8c5205cc48587ab0a2e0ba40bd438b8716032c29cc0230a6f262c39a453390ea329228fc88318461b2a272c517009e0f82271c3c105f50fe600a8bb487d7008c4d043b189c617021c5c077032a01dc0ef42fb8ea229fc0088c98832b1cf464c40bd80c202f42184077832a01dc3a242b3801e004c5ca8b7d0cc20a1437c41958196065400d862907520acc17d827f04661524288856b1c0e10946fe42fb8936129417d853703f10bee0658195003601dc396856b1d2224aa159c3a900ee008c0288e4c832b01dc39a417596a200545f440d18716377203bc0cb00ee018472380bd8d26019a03bc0231cba05cc0658629075205d403b84ad05d2020407b891b0466147c274801b0c0a14cc6fe842b006e37040ca83b103da382c6e9407782ea008c72e80cb0cfe0d8403b80e5003602f406842a3850a3b1a068c3a90436122c15180d0843709fc716823281a31bec0688ad70a022b1a068c0d1002e086c5a740d1819618a460580eb01a10a8e15182fb002e0acc56e42fb95861c2c1428ab485671d7c57e42a38546271c159801716ca0a144da42b398ae03ac62a42a39d1e13fc0cb8f911782005c6a24197971a005c67240bd8046032c314859f0546195c6b981cb13c60a443a981fb032e00ec13883f880ef008c06584c900ee18143b7842a80ef008c065867f0c52167c1518657093612941488287056602ec0fa900b017a18a406582a3094a008c2cf8657052205d472e8227120a0fac06586290752420c8038539210201dc01c902482eb008c72e80cb05f605d4272801b0dfa24ac13f86150ad614da0bac0cb004618a430281a30cba06543b784c9095a05d431f82328edf19fc7c8861a8dfb008c1d4876f0afe126c70386fd06f11dbe5c2876e85f7032c01186290b3e0a8c32b868d1bd2126c14382b301760bea3b7c0bd046d1d7e2808b1a8e8b018401183911c8e11c40be888b00c21cee05f833b048e3c3c1604739956a00545754661941a2a1a329c96916f9132633084c88c37194c00c899689931e145ed4205990a004453540ef8c4212ac2cd84c90c36200c00180ef219e08141bf47358f421d243888a1a8e5b1cb4399ca07001e2ada396c0170fc11c9e575872380322bf2177c2ef0032259a38dca31001e2d0a38ccce3002629e236ec01311511b16652801716f5194e4af8ca28c9f004454344e582e6032c31284ad005a018417480f704661414188848994561222033c34500460e447278e03001a10fc033899c8437086c5a844cb899613921bbc19b0d8a0672040c0cb0c5212b4016886f01ed018e040837700c5086e205821b1d45018e32980810dba018c21b864e8e17083c5624705850e0a4417dc5f905f607d2380c0d3014a09c40e346f99732) (ReplayFast.packedGroup 6 0x5020e1c3610752015c80283610752015c0e182d305ce003c5b4882916810b9e52b8829145d0b4e02783da83872de4007900514cd053603f80e90b7e0d8403f814d0886070c06582d305ce032c00786c715650b9e3638a0285a7264c25541c38b7e110c3148c27098e2b6402681c30b960f9414186d11b9e22e42d886e906b1070e2c08da480ff0d841d4807f00ad053622180cb0752013c2728517082211cc495827f119204c402b84750d860b4c0a683c302561564213820d062a10dc3a18646828f103486b407f882e01fc0a389cb038508fe00380d90ca9070e6638b710b9a20fc1a989c4828f01fc24484170386051c061823f0d822ddc266423f96e230bc39b82cf09323aec007836b09d2297c20082e683871a442e583250386013436080e116ee2b620e1c04d01c22bca0a3c14709261b045bb8ed7090d051e6608c2f0fb62bcc3ea802702fe252a03fc489082e12b403f86230cd2167414c84c3000e000c06781bb107e172c1088b7b199a33446fb8401081a003c57d8a690da60b9a03fccd516f2189c2e6807f019e0d4c4d3407f998a2de403f87a5134d01fe2e68b7900fe0f9c1ab81c30cc6334a03fcccb199e180c2e68b79186e299c104813703ee14146698089066e051c42788f720e6183411f87ad10920f7445c884300fe2be2282cfff070e3e8427483cb1fb22be2256c489082e12b4334859d0532130c00181bb0422141474d84cc8a0b3a6c61744eb8d1e41142b985448987008426244ad986e33145bc84fd059e113422f8dad1b5e299a244c347009e031c7644417888611cc20b85bf0955105e3148451082d0a0e1f28282882f105c34887730912082428f82cf095a29845b98ccb0d8204dc0fb88510ffa2382256c2cf095a1b0434b44ad859e032c3018e9715f2175c013817f0ff112260658c370fb6121e3638ad888e7032c0278bbd0a2e104422188ed125609fc09886350d860b4c0a683c30ab21e8a237c47112690c961f28307064a1484237835e87d72f7c0e8888d0593279457842b3809200f4459883514d1039e1a38aed1b0e1c7202bc3eb00ae0b2465382b3042a075c65b844701ce056c23940e7842a121c31380e6890f075c239ce9b19790ace65b80c708e632641c189451976188c4f28af11ea6130c753848b05662f7a239c0c708e616d457844738686103476a8bdf1d9e0b32164c3eb007a0b242398c310a023332239c2c907d600f42398c2b0a0232ca239c2c907d600f402b8473090e1b141a384ad0a023d8a243c48702421222239c03d068e11cc0268d8b099a140444f8be8899b227c5e14473807a11cc57d85db01c23342239c473099a0384267c50115b11336024821503d63694167858088e70d1c715865508e6103444f8ac88997048436344ad98522dac75b800f092a296431d8d8689132bb42068ed5091218ec0d2871c89572dec252c00f14d111ce23985db1daa2b22164c3eb00ae0b2465586f3018e013c36383c915ea084c5f1449b88be36ba164c0c70592126c64b84a50d8e2bba252cda313ca36fc13e86230c3a0b0c12d8cb10b0a32ba24dc0c7009e00f465982150d8e19545778cad13ee32c431189e488ff3294651847f19410b2623682c9018e121a244cd931daa2f6a243c03d01ce188c2438aed09a22be2243c40d1b2632943ed8ca2859311b4164447f8926192a164c0c7009e08541e4865508fe2b2457b84950896117c6d782c9140511fe20685db08e73b545f2405787d6015c23986290192039a208c517125609fc26a804f08ea1b0c2084473995232d465f846d15e610342398d93193511ce579804f08e511b606386c680af0fac02b867d1969015e1f58057195211b42638aee88db032c363444387ce0cce2218dae80af0fac2368fd5197e0ccc579847f0092015c52f447f95e611ce32a85db19810cce026833307ce36bc808853f1fcd11b633e83ea88a3172c1f2893b0dd20d7a21fcc2917b6103c57643eb87d63222208c41307850fae1f5801d07d6321c2088c8b087e322c02683471c56227c5ec443f809a0d1c6428121001910460268e4c87d72bac6438c8d081a364c64280e1043237dc64743e989f23aea1ebc1f3153e05fc59843d38022005450f418189ba06021c9c39100460d6c6f9845f07250e5e1c8802308f605f421f873a86170e44011806118060c2c1bd43938796133a053c469014d0dfe7f58c9e86171564456857f06150dde0f88fa086eb11a482d437189f23a3a195ce410e690c464198cda8617136c2bc830a85d725d464442cd96de003c52e419f87ae0e1a0b0c3911d060b12049c487072e09ac04985688223003c53d40bd88d22e32040c59f022101de0088a8880c70044519406182c201dc256827f0466067c03180c500c222ac05e894302da0b34040416180ee12b40318029083237c40b08678859b20bc39a42b384fa3ac2151c019050b004c52b419f833e018c03b80c5095a189422c82eb00520d141b8800c833f018c03b80c5095a189422c81010a0a00a42398909067a0e4c1bc41259e5e18e203bc063005201dc065867e80ef018c01480771c8e0e4423a84710d260cf41cd86bd06f101de031802901960d146c180770cc2005c00985fe817322ac32740778546067c031802901960d1403b8d8301ca02e458a882f024a122c031802901960d146c18629050a)) (q (ReplayFast.packedGroup 6 0x15c0148b2e8103015c0a083a906160204063802f098a096c57c837119a9096e06382ef005e13142cf8353092e0b1c1f4820f058609f412d85f513621752163cb7b07fa0b1a1a9cac906e22fa2185c1410752015c185808181020412185c13f00ad05060a0835306162bc465e899302090c2e1a9814100ae0c2c090895315da32944c98c288617015c0a082ef005e131429b859f0fb20c2a1a9c14100ae00bc06384c505de0d4c271802f0b3e0ff677d830a86a7031c02b802f13410bbe2cf82970e8217542dc89b104b5050602b813f02820484177895319310bbe061859f08321f9c17780398832409414c803905ad0bbe090818105de32920a0c02f098a22bc65e8cbb020a24dc3dd413f805e2cba02bc07f06a6321c09f8ca700ae32a42178c2b09f60ff403f8ca9027e329c02b8353190e10bc6158437001604840ad862d192e32ac2ae8cb1112617240a0443780fe3c5c00e807f02fe275a1a9c07f027e329c02b8ca906a62bbc21b805d185510de03f88bb082e32c405a8cac86a701fc09f8ca700ae32a45b6802706a6325c0908469098a32c405a8cad082e0e1461544179c3e3bb4143842886a701fc5b68353018e30ac03f8ca9027e3d2c65343539312260209fc07f00ae00f46438ca916da04fc5778353192e048423484c31962086401e8c87089607ac7828f1c86a701fc02b85cd16da20fc1a989808827275c1f5c021131504fe03f8f1700fe015c04c85cd027d015e03f8ca919660dbc643805707d6140461543eb80fe0fac5b6440f818e16d21f5c0c709f20ff42da90b7192d015e03f8f1700fe0dbc02b8ca7200a275a09fc13f13ad0dbe03f8f1700fe32a4659836f194e13e41f583fd9d1e2bba1f5cca91966329c01384f90686272461582cf1d7632c41eec2990b3a06ec1088e9a86df01fc659836f15de086401083db1d3630aa1edc0c713410dbe1a18cb31952009c4e48853185504be097835e86d701141b742c7802e3292160c18d17b2400c649418d96d211a4642418187221fdc72381e5031902fe011804f068e07941ed83910fb237cc1ad8181072e02fc4fe824709c20b020c6c587031902ae0648517058e3df486484270f561564352845680b332d465f8059191501fe05580cb00fe02ac1b589910016326c31d84951afe32641f58ca3000e0f721f5c03d0b9a41ec64243dd8b9a07821b5c0ab019602ac4c8807f0156326c65280c70c763ab461442ef99461f0461442b38b3223b2084c34906d5039e2cc84f4815702ac1e680e682031894080845b0d5a14f430a40ab80fe065408480e700fe1b1c05587e520720ee417740ab8d8e0d242158219056613241ee8ed70916126413f82331d3630dc055862913ca309a1eec533187201242078ec919290ee62458ed686a324ac828827e864b009c33642858a2e116c22e84d5098215644654109850a005c0848b6e85cf0a5c18a8216850b039c03f8c9902122f6c3638aed050a321421f82b39dae145c2aa410980fe069439a40e780fe3f54084807f01ce0d4426440e797b612540738d7f1931039e5ed84951dae039a142c0210d8e26845768325185109be5758d8714ad07462b482b50b3207542e24109821201fc7ea410982120ea41ac807f0212074413783b9030d09be20283dc83a30ea41ac81d1002e0b9a0e8cefd0cd209ba0c3c67b0c35042603f8195034a01fc1b081d1030e19a402b8669021200f4142418780fe07440d2834700fe061c00986c7054638ac1598a02830f069414b85690026061c2688a6083a31b1c0e8426f852e15a464e847f213a1874137827304c60b0c16c8e9703a607d43eb8aec87bb0ecc2748edd05860b7c0f58215191613e464a436b809a36220e8caed081a0744094c315025107461b58c9b0926328a03fc1d10196074403f86290a1d0b2647f8629068614a414b8b4d0e9d01fe0e8862900fe0d0c1ee8c8916de003c52e8d8705910f7647f8cb9004203a43368cb719760f745ef84991d663b1c702827d0bee19421eec6290ff614a21e6c4051afe122c74e827e879312bc2d443bb894e07e2186c66d0a5618642ce8299079a26a418641d19fda07421dcc1290be60b0c6cc8e9709f22bea1acc7c302090d5e2cc88cc862b0b0c74b42e78cd219ec5bc41d180fe32d41738b6f03a2031c0eb832515e2003c52e8707062a32e2192c40d10d10c560618881167d0b9e65a8361062a2f7c173805708c2117c83c42e780421314173431586c20c54644805707420c942ec83fc864b036c30e8b6f001e0fac52e4315996a19a465d8493062a1d8c65c43158cd232ec14b83430c3a42745a6826305863a5c5788eaf000237a465e89371d750c260138e1685cf272c65d42d388f611f419384130a2610ea0a6c0c90a2e232203fc14d01d201fa0e1c881116d05360a683a906860d8402b82d3029a070c01e8c8b1396324a0e1c14d0386331c4e58cd483870d841d48057200a05340e1830905ce0c544e589d4862b1cdc4148cc485cf05340e18309042a0b9c3638577081a0c546da89d4862b33147c78be08613309c64587c119250b9e0a683610752015c0e182150d8e0f241d086ed044a1ebc1dc83bb041215dc20685a711f62a7c27e858083870d841d48057029a0d0c0e182d38b2a370c2e581418b2a0e843768309189e20ea084c5950dbe042409486870d02) (ReplayFast.packedGroup 6 0x45c0dc82bf05fa21820bac8b70702030c6e681748283015c061889f028229020cac1f303d1061e09086f4828704844ae4141801e219209fc2cf07d2050208ccd250f8634c207fc07f1951015e02b80ff02322dc41b080110a3503fe02b88af01fe041408c8027098a167c2168bb30f822ed208cc015007903fe09f805781fe015c373889500ae0dbc0c38119020a1b9416781431d762ea20a1c2cf023a050c16783751d76063654989891a45050e75d8d4e8233061c44a805706de050c08c8ba9173e23445a34119831a13e408c871506ea16d4691411986ea2ff44c48118831b353c606900308d234644c480111515061e44a805706de009c6a88bab1ace061c3728fff1aca187438a8c17052e098c5a682c305c200440b5836b1529061e6b38143182e400c23485b51a4905fe00a8baa80af015c07fc0270989015e44a805701fe041403f86e100aa25ba07fc89500ae01fc1ac81d712da27841fc405780fe012c02b85091f9d015e44a807f009605fc02b850903be2114264405790aa012c0138163053e196407f81d3056e12d404f841f0db210cc28e854b00ad05fe44a807f009614240c381de82b735ac7a98d2e8287009c14b89c91c6e164422481428297177c39a4141950e04746a2412b98fa2aac6bd811d83e21f5208cc011146903f62cc88f481ef0ec42e140a9802a2ea2053c9dd03e901762b481d51f16074415a83a3050101662bf8685073a21e202bc16300963b74179812a807b01fc02b806100ba07bc61580a7190e085401e8ca700b22bbc0b982250456102c44880831d1e0b1408c811d13ae02a427483cb10ae23bc2a3814b1255029e03f805700c201740f78c2b019637a402c8aef02e6086407b8ca70456102c0538bdd02a222440108227047a0cec0e786d6814f18a4030807f0f1614a41598cb11956029c74740f780c22db42df8664814f13a413280611256117c31f8f37195d017602b806100fe18a402c8aef014e032c02e40a780ae018403f805915de32cc06584c3196203ac2098ca6810f18a4065806108e62ef4476828480bb2794643405980ae018403f80cb0692361c4eb405780ae01647ea405780ba050402c8087032a029c02b80f70855015e02b815b014e021c10a805d028201640ca862715da03f4135415b814e015c02e814100b2021c0ca8023068a056c09080f7156611a4226874909f6390408240f7824203dc3a4415b814e015c02e814100b2021c0ca862715da05fc07ec15b01ee0e52053c087042a015c02e814100b20654313834501fa0634053826b8b360d1464e826b1bb210041bf418d80b2015c1a2805d0c4e0504043819501fa05fc053c121014d05fe1a28ca3193a02d42cb8dd9193d03f60ad80a79b0e0e52043c05700ba050402c817f014e021c3028023098a22ec09086410209021e02b805d02820164053817f068a021c6428aeb08163ba41608013020a3b3c52b408780ae01740a08059014e008c313859f0d1a021c0908de90cae03f41438337039e26ac11e86d6810f015c02e80590b3e1a346518bdb20060e24043417f814e01e41a2817f190a0484009826e82ff008c2cf8bb101fa0586063842d020903f62cf8627017f1c1432b40a7804632245b78c990b3e11a4090868d098a260c5ef408780b2017405a9003014e327a02cc14100ba015c05f87f300b2015c0a0808701fa02fc0bf818d05360584564882915f10a6e0c6805700ba050404380fd0722030c72780670796043c4fe86ad058a192457c418d80ae01743138141017e021c0bf87f315e232dc0ad89e482ff0e4c64440fd8722008c2cd8c03124617c41bd40f7881608541d984e909f60214082814f05be2052043c05706fa02fc0a0805d00ae1fcc02c814100ae00a41a289c9020a02fc04380fd19122f7c4148cba810f015c01480c302fe01740a085090722393c723853b010e27f419e8dfd09660c9c1cd863f01da404a043c02907f61374251808701ed050602e803d0282181402b805d0b9a055631381548283015c02e87d9007a266c05fc95300ad02061a2809680bb01747ea805d010230bc663805712a61404645408180ba2dc402b80c7001e0f0452f405d817e02040a0822500ba063212dc40b1d7106363628605042a096c5b581210319096e00b8e9b1851017605f808102820a6c12d83a9020a24dc02e8e8f099d017602e8afa84b702040a080bf0536096c14e850116a50a7612d80570102050405f829b001e0c2c3ec85011485096e12d805685373254613899315d502fe0a080bf00ae0a6c27c829d1d1e2aca14ec057053613e4063800f1d1e0d145898a028537031c1a28b7b001e2c4c53440bf818e015c05f84e3018e14e402b418d80ae2acc4f285890c3a17742428623042a2de43608829168200b414d8900817f031c0a08057068a02fc5b7800f1626297205fc0bf00ad0506040805702820a741d48105058e1b14280818d21110b1e1d480fd02090a760a0808100ae0a7417782c70fde065406d802908321cd434e8536858f0bbc16388290c350bbe12d81810616322214ec057053a0b1c36282ef0d8a030c45583fd0a020d4a1fec4fd09190d4e5a990b718510b1e64a818d2112309a14ec057058e0a740c08bde858f015c12d82c703020c2e280810485df14045e142c799261f04613425b96f632f43ec84a48283)))) (q (q (q (ReplayFast.packedGroup 6 0x2064c4805701fe00e4047808080f3015c02e80ff00f20ce444a40798072013411f86ad060e1ac43518de720320a1c13d405d80ae1b9c02e805701fe0ce402e805701fe01e404bc0151fda1ea203cc0c70186002c01c85cd107e025c2cc8933067217340038541015a2a7c104860d060201e45dd8c731ae225e455140798b9a1504306807909322394054812d070237cc4fe84df11ce16940df40a9800e0b4c7908df280f31cc4394872f0daa1c9409b855e80bb015c02e8d55112a015c01c8d47004e131405a8d5880bb009c262805701fe01740088aa31312251a02ec05701fe017444a84991afe1b8202ec05701fe0174057893e80bb009c03c898907ae0174040c0111471017601c8e211e05015e01c805700ba002c0408069024202a444c8ba91a4603646a784fb1ffe1ab46b140a9818e02a424b80fb01b20414356875d173e108c6a640fb82422e3c211848e81530484061881f17fa03647a5818281030174063800b00ae00f401c8627004e02042ce8299012e024c0dc825d037a09940c9896a810300f402b80a900ae017409080c7007a00e401380fb0a6a125c801844f08be13a4081810501021d746a58d1903e6046a081c0070b9a3f6421d83cb0836040c08a81231a3d04566f983e3073d040e5d18d1d0a82003c54740fb80ae017409080e9101d02066ae87d31a91017602b803d00ba00e435685c9004e131444a808f010203ec0088019031903ee24b844f09d2057c08284fb002235345458d1b131213b2040c0bf004e13143138c15181a304c6078011146a1bdc4c482df17fa1d5c082405d80ae009c262803d0072225402e8103020a004404780fb0dc61d7424b80810319040e01c8057004e131444a8efd01f600f401384c50152009c24b844f09d2052207dcc0d182a02d4608405d817e00e202bc057007a017401c800b00d2048406380c30206043408a811901f6302208cc65f03bd0456063810d00160d5c03480c3139604fa081c121047e257c2e4800703c103ee0818f40812716740138299037606e416a86a7057e0a3a02ec05d00ae0484063803d0072009c04980fb021a04544af88550b3a0a640dc81bb03a6084416a8eeb09ce160c83c87b6822b030c0138119022a0a640dd82111dd6227c7a58c1a8233167408ac89f1e96307207dc00b000e173404b830f0231024e06380c30072124c049810d0896117c07d875d03bd03ee44f835f1e960f2c60c81231835024e24980c3000e00e42e6883f01f60c3c22588fd0926112c22f8df3089e0e0404940fb8b9a001c07d830f099103ee2e680070a8202b410482d306be0f2c003830f1f36204451e81f10229017602b85990186009c074805d03aa052a057c039011f37a43138f030a520b5414b8027098a27740e981f503660ae409d80fb02da023c1c64057807a00e40578895004e131405f80570256105c086813f827e12546e690790cbe0e0422f8df302b504fe3e18c1c825737a478182c305aa07ac10881d30ba5015e01384c5017e1ab409584931bd2189c0088019128a3d04227838108be13a46f98149021a1d7402b8a7f04fa244445881ab0cad04ae00c8015028102be01384c5007a00e40578895027e0064008812b03e613146f48627032a0b0c0f38de7203208441328193037a06dc2c3897b0e0905264e4858f02bd0506249844f0b5e272c5c8413f8032004400a867b097504ae55589891a8102fe01386270b3203f405f40af807a22540578027098a004400a861b004e13144c48a28815f00e4095813f0032004400a80af0cf634aa057c989015e28f209fc0270fa6272c0ef412b80720bb4044412383e60e1a08dc25506bd046600a8644822b045400384931e82117c6f9835f03d2113c1b983e30236052442541038d5a23f2057c845175d024e1b284e9080210ea040cd611abe07cc09140579a5a34a46ad8d2e8073015c01c8fcf0079015e4a9803901fe020402b80c7020a25bc7f8801500aa1ea2040c0570072036407f896f01021bac3d8408180ae00e406385fb01fd00e608c859f00ae001c0ba803901860ba405787ef10aa020414c86230d9e173c16b866b057e040c04990448207215414c82d7057e1acc0fa40af80ae048408c812b007205d408289390186040c01e8141015e04fa0a0c1210f7634ba081cd450e2a302a01cc175025604642cf8057000e040c20c888f204a135c1d680c30fce00e425e85710aa205020bac0c700ad05061e180b107fd04ae4a9811980ae04840a0880f00ae04ac0a080270242031c061836f020a04642ce82990376084474d895c8233048408c84ef1d6d050602b80c7025605040ba86e51e9105d60958141194e015c06386e51aa2041408e8a8b00161eec6a7859d012e188c0ba85ce828305041b4814100ae031c09581d7039e3ab442c41cf802a0dba0bac3f7039d050602b812b0282031c0a1cf4b020905061fc8cbc8257015c1b7812b02861cd40638007028205d40ae83ed016222f20bac121059e065437a414182421c0a095c057028204ac0ba854107ce36bc2c3858d039e117c844897d103d05d609583b706dd04ae02b80d90282009c095854107ce36bc45b85870b1a0e040e7845f1b9a42247a085ac82570dbc063817509fa0b3c75d819507ba04aa0bac89f0186031c0088a2c82830dbc0bf805702ea05020e7c0270532) (ReplayFast.packedGroup 6 0x5162f08b2a8283101c1d7834f1e8904fe0fd8198827708040cc413982a61aaa095c4b70b81049e1008818824b097c4c78260824707741d0801d0839046e0ee8c3e8233066c0cc826503da12c208bc01d0bbd01662ca8058822b0d2c092410d87a60b32084c06106a1015e02b85328207017439340ff8546081207dc3b713ad03ae0f2828c81c3018461040818a82020206fc0c1021102fe1a4838a8153007437f408787560172042c039191500be0c7802e807300e402e400186860002041c18907ca1b6c78d860f066e39da031c4f91ffd017601e802f805e1dcc031805d0855018e017862900ba018c06580830a1e0b72041c06107b1018e02e802f0b7e110c03180690f7a004450087d5142101a6314845080c7110c043405d80d200bc02e80830772018a041c02f00ba07bc05480690196130c04186290196143c60e87db183d020e06580610a2e013c1a88c210aae03fc1e14063852e085c13f81271235017601780cb098600bc054806900ba041404182e70032021400a8062810701a402e802f0152020c00c86290196005405f80639fa22d2202ec02f015201a403182e7003201745ea87db17ad017602e80859326302a02ec6290886025c02e8fa080c718a4065876d0fca40e42df808500c502fe2878bfe815300bc3b98019015201a401780bf0916126413f84e9081a08647478eeb06ce00446b78a991b7634ba05fced700d102a606d802f01960184054804f0a2e0d442ab8315026502a6034802f1dae12641f882190916032c81c84991d3600440548049155902a606583491d91025e14185cb07ca0d7c46b89b90dd101a600c8069005e025c05480bf0b7a01846b3857d182d02fe054809700d200bc06580fb059201840758c16815301a41d4802f012e02a407080df017e16f403440e184b6032c03084c31acd02a604b8069005e038405440fb80c203ac69240e181d602fe03080110aca2a52054c02f012e190c28f806100d20ea4115817301be0544030840b118a1b040bf4097805e01a40658de909862e9c31482191d1e07ac27482c312560714355863f0b921ada034c01900d1021629e85290c7e1852034c069005e032c0308085012e3032042c02f019601840428bfd012f23b414b805a810b00bc0308443010a0ddc51a408581960b22034c02f019601840428069012e34641868d4e812f00bc0658011098601846918443152501a6017808500c201a46a880971f4207c42b28a8a812f190c28f817301be054405440698c86036c065806100d2145c272804f06a230842e583c30aae1a940998d1f05860652034c6430a3e032c0308173002201a40a8809701530b3c10c86c1112e22d439081fe812f018469284431529021603086e3019601843f285bf027101a61f58a48805f0064017405b8b120c54131402f80b63f3c02d842b00b600bc034866904261322034c05b005e3b4c30d405b805e005402d8069157a00bc02d806900420054042859d0cd20a642618b4b03761ea438f8211080e371a042c02f00b603ea034c01500d202143348aaf108a2aea034c10301d200841a1836101f616743118299180a01a42b381bb022e089c275831304ba18f41af880d07ee0f4a02dc02f002a004402d8abd012e130c11f8114812f025c6e28a20812f02a41f580c3012d02a654f8fa080b700bc00a805b010a19a405f408593962b0a02dc02f01c2227c02d408384323a7c781405b9dae0864206848b06ce02141c08fa1029e22dc48d805c805f00540178b8f002a2e8402d801501062ae45d58371173d020e00a8ab9002a0edc02d8b9f0432102c74783af09f63e841e5808310d6043202dc01500b62ae401083db002a02a46e28963174902a60088a951326292202dc0210b9a02a41db402f92a610ac7e7802f00b6046400a81df08a62e7208cc3db002a1c0c4c98b9c80b7167c41f802f068a00545c8842d00b6031c19540fb802a03ea08ac9631771040e00a8fd112c62eba07dcfd101f503fe02783eb0f4d03ee5d68ed31765036623a85150cba156c30040bf913e2aba05cc93b0f5e1a7c1f286ad067e27d2057c04f0ca9025e04b8bba815b0f242d4814508b502a6040898a812f204c5a54093884e0d0203cc5c9005e167c0f283e503120d6c8428078811f0d0c7644081800e3dac1f3820b078d01e60c583b480ef166433b40638032018a02ec1f103e628f202bc01900ed010600c864e807300e402b85c902aa010202bc02700ae017403c803d0672131203cc057007a02040c38078810300e4020805d007a0d1483d861f11760a6404982d704ba06f41224079804e131402ec05700ba00f403c80191a6901e601e805d00ae00e4020859f08ee009c2938019034234da02ec0390082167c23b802700ba058403c8041007a015c00c801111562a1203cc079024200f402b805d007202d44af4079808200f402b805d007202d400c80b880bb00f401c80410b3e11dc0ef805792a6010602b80ff00f201047f880970671010602b80ff0072017431380271bd2131435680bf0082354c6ac8d570022023c54686f705860b7c47181ea8083009c262807900ae03fc0208081128e00647fc8d268103010401c805701fe023c49f404180ae03fc01c805d0d5a009c2628079131202040208381025a004455140419312009c1ad8de913fa0fec02086b103a5)) (q (ReplayFast.packedGroup 6 0x2ccc03c80d709222c244388fa7164a167433d8b3a81832b040608102818b0aac6b980bf1ca2072c2e989270c0d030606084911612014459e80790aca05d457340c1819607fc09a803c80f307fc5968079166601a459680d7167201e45998051167a124458480c1018a00ac4c589a1141e065457340c189222c2403c8b3300c22c9456980c1025a207459d40c189222c240ff8381116e02fa03cc1ff01822cf411b85cd161201e459c80cf15a6053459b85991f1105360ff805d113e2c943388267037a3dea067cb39046e2c240ff81a7141e3c147f1407981822cf411b8b0903fe017403c87af164a0e046e681ef15a503060ff869101ae03040eb8b388183033c56981ff01ae1244584802b01822b9c16784fd1fc6283c24d844c819f033c06b4103801e283a06bc03d002a2b02067c691019e2c9444f81fe819f124458481ff0ce2099c041838f037a0e0459c8fb5166d02fe6b981cb00420b3472840ab818e0582027c06115fe02fc58580cf009e00f40558b0701ae2bf44178b090f7e28140c08acb09323d4c5828d8f04ca332455a40d78c52032c027803d0a1610c41558227161102ae067804f007a2ad40188278809f014458680d7160e013c3758ada809f033c0278b09029a1c8a027c0cf0a2e0324027845d0916014458680bf1616083c13e845b08be20b4319404f819e013c030858d0155035e314818f0206014404b80cf8e7218a406782650555033e06b8b09137e2bf40678adb0192395a105c2791569035e4df80cf15b603242858afc819f01445868b0100c2015457f40bf8196270c2858b090c423ef401e80738862117c06b82aa80a302fc039805d00c2014431282511f4e38e4590859d164e033c1328c06819f018447f8b24817f01844db805180e6095c028408f84a20172028c08f1fda0142047c07300ba09440288625080a023c6c98017157d023e58c8ff9041501460288073019637a2028c07300ba072c0678abb019e01cc02e80cb017e35cc00b8b11027e014404742c99ae614a478182971299095e40e805c819f018406785bf136d033e2df80cf04ae1f94399807305b6033c12b87e52072122c7a980131415095e2df80c509e5033e03980cf019601cc02e80db00c217342df87e50eda40e426a84c10a7a15d46e483ff0bda3942067c5bf0b9a18942ce8677019e095a039c0cb00e5095e31280610a2a1db481c86a90ad6095c30a4279801e2812039c237138608dc0398b0900c22bfc23c8c7f0eda2c02039c23700c22bfc312862b059209e42e683f500e50b2611b8afd00c22bfc3128013140a1f9413c413b9ae60b2409d42bd8d5a245a15ac0c51212127c15a42b985720af40cd42db8b32209a017c18f005e27ec01c42d7838e066216ac00f14d90b4e24284bf122e17ac3cc42cd8dae424c0898e7a85931ac40e342c79f4e00e2160cd730402394215fc3a712990ad6312846f08b10a9e04c8c46854b005c5c642a3801e2e1a14fc1111719028602580a0848b068c122429d94da0a6e0078b7e853329e40078b8a851f0684684428d9e7e0212144c00f17050a1600c803c8507069c38d4281802a01d45ec426f8a2a1894030845d0eda135426085710ab509ae20682190bfa09ac301826e84f3143c5804277878e41d41e2421b8b22162c1978319063e0c8410d809f208a19cc341828884770cec11d811684df2fcc76a8d0084d72fd476a8d0284c300545c6425f801e29ba12dca051bf22c1a086c18f002a289206fc18f0c0901c6248810c808b02c402284ff059e01c2049c51704fe24ac0c1849f095215ac06f8092815b145c06480ac84ab2b8c74d8b34848b124403f4135802a142c560407180e204d408f423d8b96139211bc1a3092200f2113c2651f91079602483e710da22da0c0c0c50349056e0f28e4f1c8e0e440c0815b072d086e18c85e4842b046c0fd827902e5084e0fd89870445082e56680c50a1d08260098a8a8237076c13b404383ba363c1d0811b05760ae42e38445008500fe1d081dd1c5e1bb400f82a5007d016602c838f13f9081617c8045176d07fe7e38b1683e30d241728e2f0dda007c0628e2483df034406181df1e46064a0f4c0c705be3c8c84b804b03d1078606886b1032505560688f2303c2064a091c1dd022e00740aa411b8236048a0f4cf231c3e3bb416f8e0d04da0c6c15041e7849e0a540fd819c83c30b6c14a8de683bf0b6c1498df48247048c0a941d787ca0d7c469856e83a30d1c4c6412f825e0d6a0e7c7dd1b5d06fe02380c700bd034613690528153034401183911c8e27f424180a909aa10941bc414984e24362071c2ab04da09c431480cb086211c423a82d103ea08040718de307de0522093c5c9055609b41388629019610c4238852d046e049a0ddc01f02a506ae0f6856e832b0b3c7f1419383ea08044c3418d862605ca0c5c2ab04da20920c3c18300c2148c10d4183925615b4084417f80c22f420bac4ff0d3105ce0fa81fb130d05b62a6863082c30b64131415f82be287400b8a7c82bf004c40d415b8e120c9a06cc0f301b105560ee8e2f1b1e0bdc0a58e730572196a0a9c1dd1c5e363c1d086ed08c20a941534151803e030206cc1dd1c5e0e8417b8e73007d01ce312825300e603643b640eb883203ac45740c1818226820a7c3d10605052e0cc82f71ce600ea0a4c3bb1269) (ReplayFast.packedGroup 6 0x3442036c06d07ce29dc0078b8880db2e24007833314ed01ae4b98c90806b219c66c806b006a33d2035c86719b22e044ba8c8900d601b45f78cfb08d6227c673844b092e0df467e40438a3203bc0368203006a010a036c97500da3222039c0091d9d01ae06180ef00362e0401a8cfb00de33dc0358cf90406097a035ccf508d60d0c0358f37001e33f4537837d19ce227c3018bef028e1054027406b84ca06740cd81ed00d501be079804280db14641018cf904ea363c67b819d03da42ac035c1bd0d6900de31181390c460a54055403581960bac00d8cfb004b18a4039400b9b0e00260298343000a0d240858161031e124400481db0572415408d9053007601ac0368485122e0aec3b887690f221df43cd853109a60334043400982c212441a4810b068a0d1c01a806f097e17ac004804f04560d141a381fd0f2900261a280350692042c0b0849100de17ac25f803700161644004858f068e01ec190831f0626009403e855302661e7203ec345006a0d240858161092201bc2f584bf00ea02c401b81810f0e01ec18f877901ba1dac01283470226107a03dc09f1b3d01be01b8035000a00240ff80b100de02740b3818880df07fc0588037030200d40b080050b220d1400483470b160c8410d80250ce6077436c820d116100de0b084910692042c1a1821503f605cc0be82050442121448b87830f12078c3bf403582c212441a4810b0686002406d8091006e085409f81fb02e605f410281dd033a0b8c11082f90d12121448b806f0f061e243bf879b006a0c14116813d0ed100de048816109220d240858345068e05ac027803702ca05bc18f809b031900de048834900160d1406a807d00f605842488349021602440b5804f000a002c1a18591068a0d1c2c582931ce20adc4d680f5033200dc25c806d0ae212040e081fd0f1a1e3c1a6879280fb02440b5800b211e0a4c738407b82c212441a4810b012205ac027800b068a0d1c03e8e71063208ac1a2834700f501f6048800500fa043c4a8407da11e058424883490216013c0058591068a00242c783471cfe12e42a8807d026605e403dc1fd0f021d9403d877682671aac099886280fb1e5c3bd807d0ecd05ae00580b102d6060473881a909b626b2102c16103f605cc102819c812307fc012809f068e0d140ff80250db202c41a4810b00160844048820b030239c425084331c263b82105c1610692042c10941ff82c212441a4810b068a0d1c027822b044a06360fe82190f0105f60b081fb208e05ca0bcc1610692042c110818c81ab0c7406a8e71021e39fa06ac323063a26b204dc34500120d1c210857b087210cc27b4091868a00241a3831f0122026c2b080d502f2108204fc345068e08ac05886d9000a002404e8561083e15fc21984352022383c0be40258692042c00280090162367c04f831f044608e4012823a83fb10342058ce6838308941a283470456013c1a18cd912b6102c3c041b986920d0c1a282d282c308dc0b041a98692001400583450012027c7388559097106261a480050b220d14004858b0162244404e81810d9213620b0c349021605820c0c00500120c6418d809c82c30d0c3024151892a335a09cc0d1029205ca085c58b058d021e15486f102160ca40e040798afe1a2c816405982c2036c0a8808700ba35cc02c8021039642ac0d780791c7209c436b8175129a06e40d982630b0e08440d480c70272095438b889f0e0e2ada0bacd73052241dc0fa416182a2021c02e81cb103a05b45688ad5092605840cd416d8042072c0d78d7301860a5c4a0894d04c5058613a80790e562aba0a8c87100b904d6415801a810f2c7c0438b29157204d458e80b500f211ac4b08adf11763bf45939003159d04d605a80790c4e01742e6836d026a099455c846b0e5618c40b6848b0cea153a09ac05d1bd604d41b18a08826b189c02e805916463f8c161819b04ba06b441f40b590420172043c08700ba023c0e584c300362c8459380791b3a18ba043cb1f00ba2ae40638adf09fa072c8558fff00f1020e6d881cb05220922031c7e90365016602e81cb1c72394406981fd010e1ffc15f802100ba072c0d782911bde02fa027c9c3009e2c0c0318b0d00b20da45804063803e02d40318aff06860164580804f160627c442287c304b62b2c7678ada80c71ab400fc05900f2007c57f804f16060e4c580405993860544031816100f2020c583804f16062ad423581351616016458286031f6e18cc2eb82691fbe00f20b0c0b502a3013c5818063161a2bfc44f8acb156a054456d9089001e117c6d78a04826b04d40278b03016a272c57f4135809e2c0c3218079026a2ad4582846b1de1018e4e181a70415007e55a804f16060d84580896100c61c1c56d8b0d159627c400f83431c86013c1d783cb04b61ab4357812e816b058405a8b0682c305d40b08b0082eb013c581818907ca117c23d835d0d5a2b6c8448b0c82c3013c58186ad02c22c3205ac0b516021f640ad40b5809e2c0c05a803d11e23d2c56d40b5831e05d4586837d016a2c2a0bac04f160605867d9905a829b185c3f590d91dda1aea09acb0b009e2c0c55a846b0fe63d0457f41039ee227cc34540d781ae08dc02740d780ba0aac1388d7301ae0a5c14881c7027e02fa06bc05d05562b8410b40cf905e0172060cab7157e0c5c55d40798182))) (q (q (ReplayFast.packedGroup 6 0x18405e8d08817f05b405f401f84a6007a03ac49100e900260048f1e81e723fc29740e5892200d202cc0d700b1036e00190be811f000c005808e808b01140018d0906863b2c723837d01b50366001834301b233cc0308ecb1c8e0df4684801b01b7117c68b809520062fea06cc0031fa2013c005829e819707dc7d040c781b200740dd40c3800622ac4468cf3113e2fea058c8630899026e01c8f6e812301843b0408197da013a031c01900fd0116130803c800f272c5c540038196018c11b80c7000e2d5407980c3046e031c0038bc501220114001809b010200d204dc1c3187902060638045046e001c61e80c301ca2f12003c003046e001c04d80b10102001c0488003046e030c7558282816302040038091000608dc06184fb006a227c141408181ea02440018237018e032c05884fd10c62e340408110816303d404882370162036c04080f9171a04dc53d40f9800e000c11b80f91d5a174207cc003046e030c09b8ead1461036e05882370186041c09b80db01f2000c11b80351346001a06dc007046e030c06d40b1800e024411b80c3019602c411f810a8163001c11b80c30162042e08580db81b62fea085c2cf023d041e11b80350216001a058c00701ea0244001823701860204058800f171a06545c340b194623ab453d4007846e01145bf80f50122000c00384fb006a020416a4007846e01145bf82d5046e03d40488003010200d400380b081eb0114001823701ea2dfc083803509f602c40078a6d000f22240034107846e011407a80910006032c11f85cd19da33cc844845f1b5e065453640f5846e041c07a85d0821708dc07285d0820f08dc06180f5001e03e61408a3081b7000c24a823701b503d6048889f000503964228002812301140018121046e030c0638c3b16fa2fac66b849501b602444b4404581ca08dc0018121008a194a079c00f14890396022823701860394518800f0ba103960228003046e0df4723845f20060a62022c003024208dc061804517d6211c3ec8f4b0069011600182370186031c022837d0fb20e4472380350ac6039424b8f5c81cb312427d80b0808b000c090823716fa037c64280d101ca011467187cb03ce06142cd8623046e000c0908b7d00521a3c70c866e808b125c395844b0052117c0c2810704fa19d4326400381e6032c11b8b8301f2043c07980cb046e03d468380c317e2000c01a88b70fb20e040968ce88007043c07980cb046e042c68180f50186000c0278045087a340435087f4808b33a42f587548007032c68387c700060114147410f819608dc0798a7101e6032c11b8288821703cc0658237051a032c5c18a5101962e0c10180f881eb08dc07980f501962e0c063800f002e29c466d837d19d23fb401a81cf03c903d60658b8301ea005404240f5833609b40cc80c3019607b407a40f9802e336a07acb831f42013c08b8a5081e7032c031c0390396032c01c80030332066c0f6824f00c5001e06180c70006001c750869d1b3e05c40bd40dd838a41f449540db8eba00d2048c0491d5a0c3c2e68ce480e701cc00d860480e7024c06d8c3b19b6245c0488a6b00123904039802317d641e466b40db8052024c66d8b7d122e024453583850e5600d40d2822f02a22faa049c0930c0a24a40488a6b01b60b0c0e2821704e20a540b940db80163a5c02740938ca6018466b86290016013c1658035034a1f94049818319ca30ec27486988193037466b80c916fe30f401b837519e5032606e8cd7019221ec06d8c8681df117c22640eb987a00dc67940dd84063dba06dc0db006a00647a58cd681b700c464387a51f25035683e80f91255034e0428061190d0336013805c8123003c04840c99b6600a2055c30900b902a60098cd6803f08dc00f8034808f16247d340379dda387c1578429006e031c0aa80c71e463bb470f82af008e37a404cc20105ad011e2488099015200d40f48e91009d00de01b81ef01a6011c77a80c71e4612443138e1f09e237a40dc8dd900be21f42d040a98b923bb470f82af018e1ab439f86b1032609ea048c01316f9009647f80290196009200fc8ff003d021e83285c080fb0f2c0d5401f9fa2007a03dc237006901b64ed805c80d7032428881691c3900a60358087171202ac0548c4700da2e2403d8cef005200d43ec807c805334440308d0509f602c401487d3012102c6747804e815301b45c4807b19de018404c800f015229da055c20300f901ee1b0806d00f6341429780cb02aa13d407985a080f701b403d8c47054e031c01a85b5013f3f44027407b80f6026e3e1803480f701b45c481a700f901b668a807b009e026c682808700da00d40308cef1e220154623409b80f6013c68a809b006a027c6708121029e40ec53b8405115633ba04fc09b006a0da468a409b813601ec027809f17ee02ac075889f19dd02ae2658ce0813f01ec027804d068e362a04dcd131a2a01ec02787c108da311a03dc07b1a0a026c01a806d010d026e0308cef01363f44670409b802e2e2203dcd15013601ec6708121088e027c6888fa103da07dc7178a77045e06941358cee813f111c74a85cb1c5e261c42690230c2643142bd857511f101ee68a844700de01ec04dc371006902461be8d1280f7343410c81d71a2237dc7d0840d00f61f6467740879712005c670407d801e29da03dca7703ee) (ReplayFast.packedGroup 6 0x226052803480a70154018805301ae0d240d4405380a218a402981651a5d014e0288629000205943ed8d308063015411b8051000201a4029811701ae022401880450fb6338a044c0d700d201440008a870fb62a22029c05300aa045c06b80510c52000404b870d0fb6198202ac05500a2022405380628113015411b86dc80ab02242d1862900c202742d081d100a9027644380a08113028c05b80550566022404780510002004c5568a9b1ff22902044c0a3016e0154159834b00a202f4055801100fe022404e40bd816e023c02a40ab8146014405b80550566029451b8a99093202aa02ac23700a218a40008349008a00d40b2801301ae01540058a791ff23abc51840558016015452240b78c520d242e585930b3202f400980b6817b00042e5806100920fb405e800b04ed02de0008237008a08f42e58a79148a264c36082cf01ae1a6c02680cc8147000405185cb047a004c05b803115522a9c52780a7059e01740268ebb019b13a41f040318062028205bc013014608dc0288d0f14e6277c200814f1d662fca051c237014600d46b580b700a600440538cb6816f00046b6805106921f6c0a240a3846e01443148013014629cc059c1650311028e02880630002028c05340ab8eb215a2053c2c1018a072c010821f126102961e68051846e0142050c00b00b9024600089af0b6e0712028c05101220004050808301471c04052832d01a902861a48051019a0244087805c812301440508091031a0714000852505220b84178819c81430184050827101f50286030809911fe057a04ec001030d026600080d481230224055406b8c52022402e80cd0132012c048877303ea070403581c5014202dc04e40a18aae405c084406b8112017406689dd0c520264025877300020934098806b0a0e029c0db858701460284121824b0bde409c47f89948147000403080a3083d029e044805d019a27743b9824d00d618a404c8061048e028420f800100c2028e073907d046502660488529052e058c0b98137014d0226314808901230b6406140898c5205246b9809880a301845bf844700a20054069405180c22dfc0dc8203003f005c0cd400180a20fcc35880a300020a2c15684a7093a24ec0fc4001811200f402886b10146000419d81330346024400f800b0219000600080b30c4a01444dd86b101460aec15880610b420e842e3400180a223fc04480e10d62028c157800100b902ce31280890d62028c15780db05860ac40718fe50165038e3128051137623fc03085a10b62179c1ad40b3819a06ca048c1a30121028e02888ff0112038401b8625137609ec0fa81c50a4a038c33380f10166017429481b101f2156405b80a281f3018407388bf1801039e2ba85e881c7014447f85b70e2502ce02888ff011209ec07081f507e617243128103024a0ad41f7860b0bde090405983990b8d02ce059805081c31894196832f01b2077c168827b02490226044812700a10226044805101c202ce31289bb00c21682044c0e300a302240598625092201840aa882f03de0784155818301b2099428a8029006a004c073800b00a203e40b28b7e81f302240f080d9092202cc1558265105e332401440e799922862059c0b30112038606c813a81670224248806119ae040427485151b3200d2044c711007a068c044828514d6023401a806119ae18940be816500a1022602e832501b201740738089066e02cc0e980e0816727ec31288f7048602cc6f180f91329038601b80d900ba022410e85d302ee27ec3128061014603842a9841f0afe1ab40b540898112054410b85b7020106be08b80348077072c01081af0692044c728806500760ae408f41c1843a087c0fa419f83ee067a0dece97022e013a0ddc76101a506e6030829c82c30f3c0b041ab806a27ec02241a9804e043a0d2c4910db9066e030823719ad05de2ab8176832f08dc30241958922063603080fa8313002c06b40c38522030a0c2c5750afe05aa060c34b081a03020c0c4410c2104460888106810f37845484079810e07342cc80f7114a01e47624087810e4194452902c82ff337c20286ee82fb002c07f4095a0b600d2033c89f168500b6723806701a23c3a006c345005a003400d809482a73d2c61e403f807e054a0bdc00b009d01ce0058a788007000c03940938006024a0bcc0031c290496001812482e7000c489417180063b2a041c003010505be001826e82ab000c0aa416b800605fa0a2c0030289016e001805a82d3000c1f541678006143a0b2c0030595058600189028203000c080415b800626220a8c0030e09019e001806680bf000c02f414f80060692044c0030111051e001822e827b000c44640018006000209cc0030cad02560018094826f000c5a64133800617e2090c0030d7d006e001801a823f000c67f411b80060efa08bc0030d8d044e0018ec88223000c515410f8006360a085c0031129041e001854881f3000c80340f580063c8a06cc0031bd10036001800c8187000c13140bd87be182417f90c8810f07242cc8086808b011401a819704c2036464a4045971a008c088400999e601140048ce4808b0184011815b0089008e0118d0900060a9467283e706b60e040618081045e33ca058c0031315002e001800a801333cc00482288047110c0cb4009800602f40308d090046002411780b0817b)) (q (ReplayFast.packedGroup 6 0x8dc0118035003a002c018840f02a500ae011802b0016007411b8117006a00ec20780c71e96310a01dc2370056002c00e80310e32124c00d802908ce1cac5be4031815229b2015c001003a08dc08b8039006a00ac6438ceb1f26103c11889988057000408b8237007200d400e802b081e266427d8ea5000200e4017cc93002201ca015c001007208dc0be4025803600a200ec237022e0004005801d0622008e000802500710076000800b003a008c313802b018e00942d08d07006a26ec49e402b8002008c313801d0072341c01a8ce90342340c4dd83a50b41008e000840f0016008c012803518820114743807d0fa90096068801d039605b482686d7038205d40d94023800200e4042810514e20474022401f84a200e2000c0230002085c292801f0b32009200fc629003e00ac1228167006900ae11b8001042e0b0c0de4001805e0004015819680030004079402f8062008c063802e8063008c0f8802f80461244015802f008620bc01882ab04e2062c1498295030613a46cc801e806300ac017882f0922008c0218629000200c408a81dd01a20b14027801d0246052c07681108063007c000817e805f20bc01181dd0062008c0ee802f01a2040c0208629005600041a48e2b02360a840c28331007500c602681991d2a035a017c0230b2a0a2c14a885f006200bc02081d903ea09c40904041804600040958e2e8063000413a814d013a0712017c621046a1a14083402b804600043b9802b00ba03f40208133005e00c403b403b80762562020c773050e0a44011802b00ba03f40fa8273005f1dcc1438103004600ac02e80fd0b3200040ea802e803f007c3b98023003e0004030802b011e3e2c35c87e88077184470385c68063042c2e7402f81ee06042e2402b804600040e6813500f20662012c06d04da06d200fc67d003e00d4012800100c2009e6768ff702f5007e0128061003e023411b804519e21b041de869709d20b0c06e4025804a0ea40308001032a33b453681f71f42013c0d587d50f7e30f4208819a804b0654000806119da00d47ad8a6c803f08dc030829d046e018422381bb0002018411b80230c420d2472a82ab16fe09c40c582d10b9e110c00f4023800203cc01586290046009406b805d1ae63a5c16181c5042e030c138829703ea047c05d40258016008e011800100c2009c06b80251a3e032c53e402580c200ac3b98023004e035c02e800100262a3c0438a91152608644fb8a95004a1f44545402780460004030802f004e347468f8d2514fa27ec1ea8d18804f00ac0118013004e018400c803114b500be0158349021605e401587730046018401d802f1a46313431b8d18805f008c030802f09fe082201dc00100c200ec01782cf1d76358454990c71a9d00be0008061005d00ee69187bb189900be62e8c5f033e2922015c237004601840cd889d0016018411b80d7050a006c0148e97058607141328cc916fd008e015802f00ba011c015802f00ba008c06c8d7301ea071c09f80c4804700ac017805d103a00bc011803b0002035c10c840d02b100ee015802f007602fc02e403b805600bc02e80010692035c6b984430432173c0f585930586016c06181ad027d00be015802f02b600ec03f811707a63fb4017403b82b6009c018402f8056009c1a4803b005600bc011807f00160004184804103e600443ea8a4680830044542402f8056008c025807f0016015c00580010ee600bc008804108aa0bea025c02b004e0d2401dc1a9006335cc3148001039605b408f814a8057008c0158245006218ac0494031806209147f681ae80630914011802b0c56013c206821900023b5c2fe848b06ce3e841c0803119be3f446f9835b04fe00d448f8dfa806320e40fb8603006a337445b8a728057008c11b802911fe000a011c0310056014c11b803b0c52006403f801b004616cc01a402386960234011800b009e1f6c4c98d0f015a310a01dc06302da00c42b2803100360d2c3b9803b02d2061a01dcd7301b203d441840318062004c01582370ee629ca018c02b00262a9c009802b00622aa43ed86c114161a5434b84e905860b3c527804b026100c6009802b046e29cc02985b3152e0094017807e805718a40098053005600c40b082370a321dcc54c8383025a28dc0b687508063014c08b825901ad00963b98025006100ae0318055001600ec01580b1002e014201dc03b00ab002c24883830101014e009800100c61244029805514ea38f40c4405580020d2471e80d703521c3a029c62900c61244009800106922a9468581a90ee6035c6bb87db02ca35e40468d6880a303046c94031800227ec05a816e804b1894164400180020094041803111fe1cd2018c001004a002c0674025800223fc00d8196800308dc0128773000200c401a815d0a060242018c00100a218a40594001804a1dcc11b808900d208dc012877301fe00940008629047a00c40e88121022e09c406b8193052a016a012c02500a60154053873480ab014c02a8025046e194a018c32f066a0b8406d4025804a014c018800101320a1c1488097038a01ac04ec2f505c101ae31490d900d5025e04b800120f902663148525026e026204bc6291801009604b82370049025e11b80531b6e08dc008899a80a700c411b80510c52014c1018097016600d204bc15b00b9014e018823700a6) (q (ReplayFast.packedGroup 5 0xf424880111f4207dc151400b8002000c01e801b025d001e01e8007000a000c00083431c9e391c1c88171001a006c0688f0f1b2200b47018d97011637fa003c00300fe000424883610022006c005806f009e16840038d071fa2039441f87db0089001e2488011000e124400883610016013c4e58fd101ca227c007802f029e29e2008c0010055000e01e801f002200f42488002802300f400a80190022039424880450b9a12440098017143201240a3814f000a0c3c03a4019807a005400080110922011400c82df1dea00a448b801d000a005c00981bf1431007600b8db3028241e4274804f1dba2d0a00cc491004a005c3ab8b54802b00f4008803d00320394248801521120694024801716aa055c02f802316850056000803d0922005200cc0010922004482d801580362452008c00109223e5a004c18f0c0a004401a8009000a027c0088035003a063c20781428023004400a8a19003200545be802700410026013818f001200540cb810d00431e945c34009801200844a7400980620074004801d01de391a018c0270e95008601a802104c2004400e802706ea273c4e9809508ca118c81d8303080610241034009806a063c27d84f900120412010c021004e000466f8cdb006e30ec27d82bd0899009e06f801d006200d40138393000900c608b8963009d009e013810d027a013c7e8814f006900be51887471b5e13a40774027802a019c00e4023a0f20012010c18f050900760008f3e801300dc13040058012068c002803c8013000404d8005800a124400e800914d90076248829b000a002601180be800b00246b980050042072c089816d0dae019472840058b161644002801d052204e200ecd7306c609c44184009800212446748009006a009c06484f909f603aa004c3a9046e000400e8009006a00ae01c801f839606640f680231f420162004c001001200e40b48117017d0026000835519ae007c61e8ce9022e013c0158ced005e214c004402f834e032c536402b80020f941af845f211202e4022401f96fe16ec1aa8cd716fe006c08b80af19da0f6c014800f14da22dc0198118803b0074015801f19ae007c1aa402b8056124401e801d0032124401e8191161d00ae015801f8002007a00ec0e9003a00ae08b807a803b00fc01e80e9003a03ec8028035163a25dc6a5401d81d21bb41f287c900e200d2005c001046e00ac01c801d190e002c7b6401d800200ac01c8117046e00740178001007200d42498031081e1d740824031800200e40be402b8056007411b8117004600d4018800b00761c642078f4b189100ee00d802909261344872875d16fa103c5aa4031822e) (ReplayFast.packedGroup 2 0x8dc00880090006000400380048003000c01e801100023fb4072400786fa001a000c003000e0df4001800d00020f941af853d0015003601e84910006004408b804f016222dc0198e9503310006000803d0006045c2488011009e0014003800d14e2227c094802e801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31191 : (runProg 6 (evenMask 217) (s31191,get4 s31191 0) p31191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31191 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4918,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,Z6886,Z1139,Z1139⟩,⟨Z1977,Z7355,Z1977,Z1977⟩,Z2840⟩,⟨⟨Z320,Z5197,Z320,Z320⟩,⟨Z1370,Z6994,Z1370,Z1370⟩,⟨(R Z2184 u74 74),Z7487,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3080⟩,⟨⟨Z568,Z5571,Z568,Z568⟩,⟨(R u126 (R u96 Z1561 96) 126),Z7099,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨Z2319,Z7612,Z2319,Z2319⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6206 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R Z7219 u74 74),Z1818,Z1818⟩,(R u112 Z2483 112),Z4392⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5057,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1195 u85 85),(R Z6910 u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2025,Z7377,Z2025,Z2025⟩,(R u113 Z2933 113)⟩,⟨⟨Z349,Z5250,Z349,Z349⟩,⟨Z1411,Z7019,Z1411,Z1411⟩,⟨Z2223,Z7528,Z2223,Z2223⟩,(R u126 Z3140 126)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5744,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1607 96),Z7139,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,Z7738,Z2344,Z2344⟩,Z3618⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6314,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1860 68),(R Z7258 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2626 u119 119),Z4708⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5083,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1238 96),Z6931,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z7416,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2996 u114 114)⟩,⟨⟨(R u65 Z443 65),Z5287,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1458 96),(R Z7050 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2240,Z7547,Z2240,Z2240⟩,(R u55 Z3222 55)⟩,⟨⟨Z695,Z6042,Z695,Z695⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7174 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7761,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3761⟩,⟨⟨(R Z1010 u4 4),Z6370,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1918,(R Z7292 u74 74),Z1918,Z1918⟩,(R Z2676 u114 114),Z4778⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5132,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z6953,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2138,Z7458,Z2138,Z2138⟩,Z3042⟩,⟨⟨Z522,Z5463,Z522,Z522⟩,⟨(R Z1516 u85 85),Z7074,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),Z7594,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨Z749,Z6118,Z749,Z749⟩,⟨Z1765,(R Z7197 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z7789,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3881⟩,⟨⟨Z1037,Z6538,Z1037,Z1037⟩,⟨Z1954,Z7313,Z1954,Z1954⟩,Z2764,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4929,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1144 u85 85),Z6892,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u55 Z1991 55),Z7360,(R u55 Z1991 55),(R u55 Z1991 55)⟩,Z2878⟩,⟨⟨Z329,Z5217,Z329,Z329⟩,⟨(R u89 Z1389 89),Z7000,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2188 u74 74),Z7493,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z590 u4 4),Z5583,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1576 32),Z7104,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z7617,Z2329,Z2329⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6254,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1844 u4 4),(R Z7224 u74 74),(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u113 Z2512 113),Z4528⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5061,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u119 119),(R Z6915 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2029 u119 119),Z7401,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z353,Z5260,Z353,Z353⟩,⟨(R u32 Z1430 32),Z7026,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,Z7532,Z2228,Z2228⟩,Z3147⟩,⟨⟨Z665,Z5859,Z665,Z665⟩,⟨(R u32 Z1633 32),Z7144,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z7742,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3654⟩,⟨⟨Z967,Z6330,Z967,Z967⟩,⟨Z1871,(R Z7263 u74 74),Z1871,Z1871⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4746⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5094,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z6937,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7421,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3018⟩,⟨⟨(R u65 Z450 65),Z5298,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1476,Z7054,Z1476,Z1476⟩,⟨(R u48 Z2253 48),Z7554,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3234⟩,⟨⟨(R Z719 u74 74),Z6062,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7180 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),Z7770,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3829⟩,⟨⟨Z1017,Z6377,Z1017,Z1017⟩,⟨Z1923,Z7298,Z1923,Z1923⟩,(R u113 Z2712 113),Z4799⟩⟩,⟨⟨⟨Z283,Z5141,Z283,Z283⟩,⟨Z1327,Z6958,Z1327,Z1327⟩,⟨Z2145,Z7462,Z2145,Z2145⟩,Z3046⟩,⟨⟨Z541,Z5502,Z541,Z541⟩,⟨(R u32 Z1522 32),Z7080,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z7598,Z2295,Z2295⟩,Z3395⟩,⟨⟨Z765,Z6142,Z765,Z765⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7202 u74 74),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),Z7803,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4096⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6570,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1958,Z7319,Z1958,Z1958⟩,(R u126 Z2775 126),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4978,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1148,Z6900,Z1148,Z1148⟩,⟨Z2004,Z7365,Z2004,Z2004⟩,(R (R Z2890 u119 119) u128 128)⟩,⟨⟨Z335,Z5227,Z335,Z335⟩,⟨(R u89 Z1397 89),Z7004,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2201,Z7498,Z2201,Z2201⟩,Z3105⟩,⟨⟨(R u68 Z611 68),Z5693,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1599 96),Z7129,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2334,Z7624,Z2334,Z2334⟩,Z3564⟩,⟨⟨(R u2 Z895 2),Z6286,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u68 Z1848 68),(R Z7249 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u113 Z2518 113),Z4596⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5065,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1210 32),Z6919,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),Z7405,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R u68 Z380 68),Z5264,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1444 96),(R Z7038 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z7537,Z2232,Z2232⟩,(R u126 Z3193 126)⟩,⟨⟨Z669,Z5879,Z669,Z669⟩,⟨(R u96 Z1645 96),Z7153,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z7747,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3672⟩,⟨⟨Z980,Z6349,Z980,Z980⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7269 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2660,Z4757⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5101,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 Z1284 89),Z6941,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2110,Z7446,Z2110,Z2110⟩,Z3026⟩,⟨⟨Z472,Z5309,Z472,Z472⟩,⟨(R Z1489 u25 25),Z7061,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),Z7560,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z735,Z6078,Z735,Z735⟩,⟨(R u2 Z1727 2),(R Z7187 u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2428 112),Z7775,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3858⟩,⟨⟨Z1022,Z6410,Z1022,Z1022⟩,⟨Z1931,Z7302,Z1931,Z1931⟩,Z2734,Z4806⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5145,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1338 89),Z6964,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2164,Z7469,Z2164,Z2164⟩,Z3050⟩,⟨⟨Z557,Z5536,Z557,Z557⟩,⟨(R u96 Z1547 96),Z7087,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,Z7603,Z2306,Z2306⟩,Z3433⟩,⟨⟨Z770,(R Z6170 u74 74),Z770,Z770⟩,⟨Z1799,(R Z7208 u74 74),Z1799,Z1799⟩,⟨(R u112 Z2472 112),Z7821,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4164⟩,⟨⟨(R u21 Z1101 21),Z6602,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1963,Z7325,Z1963,Z1963⟩,(R u55 Z2795 55),Z4897⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5036,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z6904 u74 74),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z2016,Z7371,Z2016,Z2016⟩,(R u113 Z2924 113)⟩,⟨⟨Z344,Z5236,Z344,Z344⟩,⟨(R u89 Z1401 89),Z7014,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2209,Z7523,Z2209,Z2209⟩,(R (R (R (R Z3130 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨Z622,Z5727,Z622,Z622⟩,⟨(R u96 Z1603 96),Z7135,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z7733,Z2340,Z2340⟩,Z3614⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6309,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1856,(R Z7254 u74 74),Z1856,Z1856⟩,(R u113 Z2605 113),Z4652⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5069,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1229 96),Z6925,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z7410,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u126 Z2984 126)⟩,⟨⟨(R u68 Z386 68),Z5277,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1451 96),(R Z7044 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,Z7543,Z2236,Z2236⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z677,Z5951,Z677,Z677⟩,⟨(R u96 Z1650 96),Z7164,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z7753,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3741⟩,⟨⟨(R Z986 u81 81),Z6362,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1901,(R Z7273 u74 74),Z1901,Z1901⟩,Z2672,Z4769⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5110,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u89 Z1299 89),Z6949,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2133,Z7453,Z2133,Z2133⟩,Z3032⟩,⟨⟨(R u2 Z477 2),Z5422,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u89 Z1504 89),Z7068,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2274 112),Z7589,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3333⟩,⟨⟨Z739,(R Z6102 u74 74),Z739,Z739⟩,⟨(R Z1759 u114 114),(R Z7193 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2432 112),Z7780,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3863⟩,⟨⟨Z1028,Z6446,Z1028,Z1028⟩,⟨Z1948,Z7307,Z1948,Z1948⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4818⟩⟩,⟨⟨⟨Z300,Z5178,Z300,Z300⟩,⟨Z1351,Z6969,Z1351,Z1351⟩,⟨Z2170,Z7477,Z2170,Z2170⟩,Z3060⟩,⟨⟨Z561,Z5560,Z561,Z561⟩,⟨(R u96 Z1557 96),Z7093,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z7607,Z2312,Z2312⟩,Z3439⟩,⟨⟨Z774,(R Z6182 u74 74),Z774,Z774⟩,⟨Z1813,(R Z7213 u74 74),Z1813,Z1813⟩,⟨(R u112 Z2477 112),Z7836,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4232⟩,⟨⟨Z1121,Z6630,Z1121,Z1121⟩,⟨Z1971,Z7330,Z1971,Z1971⟩,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4923,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z6887,Z1140,Z1140⟩,⟨(R u55 Z1980 55),Z7356,(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R u55 Z2841 55)⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5203,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1378,Z6995,Z1378,Z1378⟩,⟨(R Z2185 u74 74),Z7488,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3081⟩,⟨⟨Z569,Z5576,Z569,Z569⟩,⟨(R u32 Z1573 32),Z7100,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z7613,Z2326,Z2326⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6222 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,(R Z7220 u74 74),Z1821,Z1821⟩,(R u112 Z2485 112),Z4396⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5058,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6911 u74 74),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2026 u119 119),Z7378,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z350,Z5253,Z350,Z350⟩,⟨(R u32 Z1419 32),Z7020,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,Z7529,Z2224,Z2224⟩,(R u126 Z3141 126)⟩,⟨⟨Z645,Z5746,Z645,Z645⟩,⟨(R u96 Z1608 96),Z7140,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,Z7739,Z2345,Z2345⟩,Z3619⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6318,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1863 68),(R Z7259 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2628,Z4737⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5088,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1241 96),Z6932,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z7417,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2999⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5288,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1466,(R Z7051 u74 74),Z1466,Z1466⟩,⟨Z2241,Z7549,Z2241,Z2241⟩,(R u55 Z3226 55)⟩,⟨⟨Z697,Z6045,Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7175 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z7762,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3762⟩,⟨⟨(R Z1014 u4 4),Z6373,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1919,Z7293,Z1919,Z1919⟩,(R Z2677 u114 114),Z4779⟩⟩,⟨⟨⟨Z267,Z5133,Z267,Z267⟩,⟨(R u89 (R Z1306 u81 81) 89),Z6954,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2140,Z7459,Z2140,Z2140⟩,Z3043⟩,⟨⟨Z531,Z5468,Z531,Z531⟩,⟨Z1519,Z7075,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z7595,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3392⟩,⟨⟨Z761,Z6130,Z761,Z761⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7199 u74 74),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),Z7794,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3886⟩,⟨⟨(R u21 Z1044 21),Z6541,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1955,Z7314,Z1955,Z1955⟩,(R u126 Z2768 126),Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4932,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u85 85),Z6895,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 Z1993 55),Z7361,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2882⟩,⟨⟨Z330,Z5218,Z330,Z330⟩,⟨(R u89 Z1390 89),Z7001,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2189,Z7494,Z2189,Z2189⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z591 u4 4),Z5585,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1578 32),Z7105,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z7618,Z2330,Z2330⟩,Z3512⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6262,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,(R Z7225 u74 74),Z1845,Z1845⟩,(R u113 Z2513 113),Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z6916 u74 74),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2045 48),Z7402,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2946⟩,⟨⟨Z377,Z5261,Z377,Z377⟩,⟨(R u32 Z1431 32),Z7029,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,Z7533,Z2229,Z2229⟩,Z3157⟩,⟨⟨Z666,Z5861,Z666,Z666⟩,⟨(R u32 Z1642 32),Z7146,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z7743,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3656⟩,⟨⟨Z969,Z6338,Z969,Z969⟩,⟨Z1873,(R Z7264 u74 74),Z1873,Z1873⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4751⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5096,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1247 96),Z6938,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7422,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5303,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u21 Z1480 21),Z7055,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2254 48),Z7555,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R Z720 u74 74),Z6066,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1712,(R Z7181 u74 74),Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z7771,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3830⟩,⟨⟨(R u68 Z1018 68),Z6389,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1924,Z7299,Z1924,Z1924⟩,(R u113 Z2713 113),Z4802⟩⟩,⟨⟨⟨Z287,Z5142,Z287,Z287⟩,⟨(R Z1330 u25 25),Z6961,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2146,Z7463,Z2146,Z2146⟩,Z3047⟩,⟨⟨Z542,Z5524,Z542,Z542⟩,⟨(R u32 Z1531 32),Z7082,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,Z7599,Z2300,Z2300⟩,Z3397⟩,⟨⟨Z767,Z6146,Z767,Z767⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7205 u74 74),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),Z7806,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4100⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6590,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1959,Z7322,Z1959,Z1959⟩,Z2776,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4985,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u21 Z1160 21),(R Z6901 u74 74),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2007,Z7367,Z2007,Z2007⟩,(R (R Z2891 u119 119) u128 128)⟩,⟨⟨Z336,Z5230,Z336,Z336⟩,⟨(R u89 Z1398 89),Z7007,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2203,Z7499,Z2203,Z2203⟩,Z3121⟩,⟨⟨(R Z614 u74 74),Z5701,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1600 96),Z7130,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,Z7630,Z2335,Z2335⟩,Z3589⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6290,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1851 68),(R Z7250 u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z4624⟩⟩,⟨⟨⟨(R u68 Z177 68),Z5066,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u32 Z1215 32),Z6922,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z7406,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R (R Z2971 u50 50) u57 57) u62 62) u186 186)⟩,⟨⟨Z382,Z5265,Z382,Z382⟩,⟨(R u96 Z1445 96),(R Z7039 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2233,Z7538,Z2233,Z2233⟩,(R u126 Z3202 126)⟩,⟨⟨Z670,(R Z5887 u74 74),Z670,Z670⟩,⟨(R u96 Z1646 96),Z7155,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z7748,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3675⟩,⟨⟨(R Z983 u81 81),Z6350,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7270 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2661,Z4760⟩⟩,⟨⟨⟨Z247,Z5104,Z247,Z247⟩,⟨(R u89 Z1286 89),Z6943,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2113,Z7447,Z2113,Z2113⟩,Z3029⟩,⟨⟨(R u2 Z473 2),Z5368,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u89 Z1498 89),Z7065,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2261 48),Z7564,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z736,Z6090,Z736,Z736⟩,⟨(R u2 Z1730 2),(R Z7188 u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2429 112),Z7776,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3860⟩,⟨⟨(R u68 Z1023 68),Z6411,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1932,Z7304,Z1932,Z1932⟩,Z2750,Z4808⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5147,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1340 89),Z6965,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2165,Z7472,Z2165,Z2165⟩,Z3051⟩,⟨⟨Z558,Z5537,Z558,Z558⟩,⟨(R u96 Z1548 96),Z7088,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,Z7604,Z2307,Z2307⟩,Z3434⟩,⟨⟨Z771,(R Z6174 u74 74),Z771,Z771⟩,⟨Z1801,(R Z7209 u74 74),Z1801,Z1801⟩,⟨(R u112 Z2473 112),Z7824,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4172⟩,⟨⟨(R u21 Z1102 21),Z6606,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1967,Z7326,Z1967,Z1967⟩,(R u55 Z2796 55),Z4900⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u4 4),Z5042,(R (R u2 Z61 2) u4 4),(R (R u2 Z61 2) u4 4)⟩,⟨(R u55 Z1167 55),(R Z6907 u74 74),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2018,Z7372,Z2018,Z2018⟩,(R u113 Z2927 113)⟩,⟨⟨Z346,Z5241,Z346,Z346⟩,⟨(R u89 Z1402 89),Z7015,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2217,Z7524,Z2217,Z2217⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z628,Z5733,Z628,Z628⟩,⟨(R u96 Z1604 96),Z7136,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z7734,Z2341,Z2341⟩,Z3615⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6310,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u68 Z1857 68),(R Z7255 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u113 Z2615 113),Z4664⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5070,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u96 Z1232 96),Z6926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z7413,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u126 Z2985 126)⟩,⟨⟨(R u68 Z391 68),Z5280,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1452 96),(R Z7045 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2237,Z7544,Z2237,Z2237⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z678,Z6030,Z678,Z678⟩,⟨(R u96 Z1652 96),Z7170,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z7757,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3758⟩,⟨⟨(R Z988 u81 81),Z6363,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1906,(R Z7276 u74 74),Z1906,Z1906⟩,Z2673,Z4773⟩⟩,⟨⟨⟨Z261,Z5116,Z261,Z261⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6950,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2134,Z7454,Z2134,Z2134⟩,Z3034⟩,⟨⟨Z512,Z5423,Z512,Z512⟩,⟨(R u89 Z1505 89),Z7069,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),Z7590,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3334⟩,⟨⟨Z740,Z6106,Z740,Z740⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7194 u74 74),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2433 112),Z7781,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3864⟩,⟨⟨(R u68 Z1029 68),Z6533,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1950,Z7310,Z1950,Z1950⟩,(R (R (R (R Z2759 u50 50) u53 53) u62 62) u182 182),Z4821⟩⟩,⟨⟨⟨Z308,Z5183,Z308,Z308⟩,⟨(R Z1359 u74 74),Z6970,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,Z7478,Z2176,Z2176⟩,Z3061⟩,⟨⟨Z562,Z5561,Z562,Z562⟩,⟨(R u126 (R u96 Z1558 96) 126),Z7094,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨Z2313,Z7609,Z2313,Z2313⟩,Z3451⟩,⟨⟨Z775,(R Z6194 u74 74),Z775,Z775⟩,⟨Z1814,(R Z7214 u74 74),Z1814,Z1814⟩,⟨(R u112 Z2478 112),Z7848,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4236⟩,⟨⟨Z1133,Z6646,Z1133,Z1133⟩,⟨Z1972,Z7331,Z1972,Z1972⟩,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4924,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u85 85),Z6888,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u55 Z1989 55),Z7357,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u55 Z2843 55)⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5211,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1380,Z6996,Z1380,Z1380⟩,⟨(R Z2186 u74 74),Z7491,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3086⟩,⟨⟨(R Z586 u4 4),Z5577,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u32 Z1574 32),Z7101,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z7615,Z2327,Z2327⟩,Z3464⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6230 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1840 u4 4),(R Z7221 u74 74),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R (R u112 Z2487 112) u128 128),Z4404⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5059,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z6912 u74 74),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2027 u119 119),Z7380,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u113 Z2936 113)⟩,⟨⟨Z351,Z5258,Z351,Z351⟩,⟨(R u32 Z1420 32),Z7022,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,Z7530,Z2226,Z2226⟩,Z3145⟩,⟨⟨Z651,Z5810,Z651,Z651⟩,⟨(R u32 Z1629 32),Z7142,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2346,Z7740,Z2346,Z2346⟩,Z3620⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6322,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u68 Z1864 68),(R Z7260 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2645,Z4743⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5091,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z6933,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z7418,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005⟩,⟨⟨(R u65 Z447 65),Z5291,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1474 21),(R Z7052 u74 74),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2242,Z7550,Z2242,Z2242⟩,(R u55 Z3228 55)⟩,⟨⟨Z706,Z6046,Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7178 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),Z7768,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3763⟩,⟨⟨(R Z1015 u4 4),Z6374,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1920,Z7294,Z1920,Z1920⟩,(R Z2678 u114 114),Z4780⟩⟩,⟨⟨⟨Z276,Z5138,Z276,Z276⟩,⟨Z1307,Z6956,Z1307,Z1307⟩,⟨Z2143,Z7460,Z2143,Z2143⟩,Z3044⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5495,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u32 Z1520 32),Z7076,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z7596,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3393⟩,⟨⟨Z762,Z6134,Z762,Z762⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7200 u74 74),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2456 48),Z7795,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4020⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z6542,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1956,Z7315,Z1956,Z1956⟩,(R u126 Z2769 126),Z4853⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4971,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1146 u85 85),Z6896,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u55 Z1996 55),Z7362,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z2887 u119 119) u128 128)⟩,⟨⟨Z333,Z5221,Z333,Z333⟩,⟨Z1394,Z7002,Z1394,Z1394⟩,⟨Z2191,Z7495,Z2191,Z2191⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z599 68),Z5603,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1580 32),Z7106,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,Z7620,Z2332,Z2332⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6270,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,(R Z7226 u74 74),Z1846,Z1846⟩,(R u113 Z2515 113),Z4560⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5063,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1203 32),Z6917,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),Z7403,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R (R Z2967 u50 50) u57 57) u62 62) u186 186)⟩,⟨⟨(R Z378 u4 4),Z5262,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1432 32),Z7036,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z7534,Z2230,Z2230⟩,(R u126 Z3189 126)⟩,⟨⟨Z667,Z5865,Z667,Z667⟩,⟨(R u96 Z1643 96),Z7149,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z7745,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3658⟩,⟨⟨Z971,Z6342,Z971,Z971⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7265 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4753⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5097,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1281 89),Z6939,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7444,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨(R u2 Z470 2),Z5304,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u21 Z1481 21),Z7058,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2255 48),Z7556,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R Z723 u74 74),Z6070,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1723,(R Z7185 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z7773,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3831⟩,⟨⟨Z1019,Z6391,Z1019,Z1019⟩,⟨Z1927,Z7300,Z1927,Z1927⟩,(R u113 Z2724 113),Z4804⟩⟩,⟨⟨⟨Z289,Z5143,Z289,Z289⟩,⟨(R u89 Z1335 89),Z6962,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2156,Z7465,Z2156,Z2156⟩,Z3048⟩,⟨⟨Z548,Z5531,Z548,Z548⟩,⟨(R u32 Z1533 32),Z7085,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2301,Z7600,Z2301,Z2301⟩,Z3399⟩,⟨⟨Z768,Z6158,Z768,Z768⟩,⟨Z1796,(R Z7206 u74 74),Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z7807,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4124⟩,⟨⟨Z1095,Z6594,Z1095,Z1095⟩,⟨Z1960,Z7323,Z1960,Z1960⟩,(R u126 Z2780 126),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4996,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z6902 u74 74),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z2010,Z7368,Z2010,Z2010⟩,(R Z2892 u128 128)⟩,⟨⟨Z341,Z5231,Z341,Z341⟩,⟨(R u89 Z1399 89),Z7008,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2204,Z7500,Z2204,Z2204⟩,(R (R (R (R Z3126 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨Z618,Z5712,Z618,Z618⟩,⟨(R u96 Z1601 96),Z7131,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z7631,Z2338,Z2338⟩,Z3595⟩,⟨⟨Z920,Z6294,Z920,Z920⟩,⟨(R u68 Z1853 68),(R Z7251 u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u113 Z2603 113),Z4628⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5067,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1218 32),Z6923,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),Z7408,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u126 Z2978 126)⟩,⟨⟨Z383,Z5267,Z383,Z383⟩,⟨(R u96 Z1446 96),(R Z7040 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2234,Z7539,Z2234,Z2234⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z671,Z5895,Z671,Z671⟩,⟨(R u96 Z1648 96),Z7157,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z7749,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3715⟩,⟨⟨(R Z984 u81 81),Z6351,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1899,(R Z7271 u74 74),Z1899,Z1899⟩,Z2664,Z4763⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5106,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u89 Z1292 89),Z6944,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2130,Z7451,Z2130,Z2130⟩,Z3030⟩,⟨⟨Z475,Z5411,Z475,Z475⟩,⟨(R u89 Z1499 89),Z7066,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z7566,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z737,Z6094,Z737,Z737⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z7189 u74 74),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),Z7777,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3861⟩,⟨⟨(R u68 Z1025 68),Z6418,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1934,Z7305,Z1934,Z1934⟩,(R (R (R (R Z2755 u50 50) u53 53) u62 62) u182 182),Z4812⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5160,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 Z1342 89),Z6966,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2167,Z7474,Z2167,Z2167⟩,Z3052⟩,⟨⟨Z559,Z5538,Z559,Z559⟩,⟨(R u126 (R u96 Z1549 96) 126),Z7089,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨Z2308,Z7605,Z2308,Z2308⟩,Z3436⟩,⟨⟨Z772,(R Z6177 u74 74),Z772,Z772⟩,⟨Z1808,(R Z7210 u74 74),Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z7825,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4212⟩,⟨⟨(R u21 Z1104 21),Z6610,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1968,Z7327,Z1968,Z1968⟩,(R u55 Z2797 55),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5046,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1180,(R Z6908 u74 74),Z1180,Z1180⟩,⟨Z2021,Z7375,Z2021,Z2021⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z347,Z5242,Z347,Z347⟩,⟨Z1404,Z7016,Z1404,Z1404⟩,⟨Z2218,Z7525,Z2218,Z2218⟩,(R u126 Z3132 126)⟩,⟨⟨Z634,Z5742,Z634,Z634⟩,⟨(R u96 Z1605 96),Z7137,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z7735,Z2342,Z2342⟩,Z3616⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6311,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1858,(R Z7256 u74 74),Z1858,Z1858⟩,(R u113 Z2616 113),Z4676⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5072,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u96 Z1235 96),Z6927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z7414,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2988⟩,⟨⟨(R u68 Z392 68),Z5281,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1456 96),(R Z7046 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2238,Z7545,Z2238,Z2238⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z679,(R Z6034 u74 74),Z679,Z679⟩,⟨(R u96 Z1653 96),Z7171,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7758,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3759⟩,⟨⟨Z989,Z6365,Z989,Z989⟩,⟨Z1911,(R Z7277 u74 74),Z1911,Z1911⟩,Z2674,Z4775⟩⟩,⟨⟨⟨Z262,Z5122,Z262,Z262⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6951,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2135,Z7455,Z2135,Z2135⟩,Z3035⟩,⟨⟨Z518,Z5427,Z518,Z518⟩,⟨Z1508,Z7072,Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z7591,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨Z747,Z6110,Z747,Z747⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7195 u74 74),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),Z7782,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3875⟩,⟨⟨(R u68 Z1031 68),Z6534,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1951,Z7311,Z1951,Z1951⟩,(R u126 Z2762 126),Z4822⟩⟩,⟨⟨⟨Z309,Z5184,Z309,Z309⟩,⟨Z1360,Z6992,Z1360,Z1360⟩,⟨Z2179,Z7481,Z2179,Z2179⟩,Z3075⟩,⟨⟨Z563,Z5563,Z563,Z563⟩,⟨(R u96 Z1559 96),Z7097,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z7610,Z2314,Z2314⟩,Z3452⟩,⟨⟨Z777,(R Z6198 u74 74),Z777,Z777⟩,⟨Z1815,(R Z7217 u74 74),Z1815,Z1815⟩,(R u112 Z2480 112),Z4288⟩,⟨⟨Z1134,Z6650,Z1134,Z1134⟩,⟨Z1974,Z7353,Z1974,Z1974⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4926,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u85 85),Z6891,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1990,Z7359,Z1990,Z1990⟩,Z2866⟩,⟨⟨Z328,Z5213,Z328,Z328⟩,⟨(R u89 Z1388 89),Z6999,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2187 u74 74),Z7492,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3087⟩,⟨⟨Z588,Z5580,Z588,Z588⟩,⟨(R u32 Z1575 32),Z7102,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z7616,Z2328,Z2328⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6234,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1843 u4 4),(R Z7222 u74 74),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u113 Z2511 113),Z4492⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6914 u74 74),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),Z7398,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z352,Z5259,Z352,Z352⟩,⟨(R u32 Z1425 32),Z7025,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,Z7531,Z2227,Z2227⟩,Z3146⟩,⟨⟨Z660,Z5825,Z660,Z660⟩,⟨(R u32 Z1632 32),Z7143,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2347,Z7741,Z2347,Z2347⟩,Z3652⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6326,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1865,(R Z7262 u74 74),Z1865,Z1865⟩,Z2646,Z4745⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5093,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1244 96),Z6936,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z7420,Z2083,Z2083⟩,Z3006⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5293,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u21 Z1475 21),Z7053,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2249 48),Z7551,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u55 Z3229 55)⟩,⟨⟨(R Z718 u74 74),Z6050,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7179 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2403 48),Z7769,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3764⟩,⟨⟨Z1016,Z6375,Z1016,Z1016⟩,⟨Z1922,Z7297,Z1922,Z1922⟩,(R Z2680 u114 114),Z4783⟩⟩,⟨⟨⟨Z277,Z5139,Z277,Z277⟩,⟨Z1324,Z6957,Z1324,Z1324⟩,⟨Z2144,Z7461,Z2144,Z2144⟩,Z3045⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5496,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1521 32),Z7079,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7597,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3394⟩,⟨⟨Z764,Z6138,Z764,Z764⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7201 u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),Z7796,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4032⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6543,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1957,Z7318,Z1957,Z1957⟩,(R u126 Z2774 126),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4975,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1147,Z6898,Z1147,Z1147⟩,⟨(R u55 Z1997 55),Z7364,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R (R Z2888 u119 119) u128 128)⟩,⟨⟨Z334,Z5224,Z334,Z334⟩,⟨Z1395,Z7003,Z1395,Z1395⟩,⟨Z2192,Z7496,Z2192,Z2192⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z600 68),Z5658,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1582 32),Z7128,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,Z7621,Z2333,Z2333⟩,Z3528⟩,⟨⟨Z883,Z6274,Z883,Z883⟩,⟨Z1847,(R Z7248 u74 74),Z1847,Z1847⟩,(R u113 Z2516 113),Z4592⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1209 32),Z6918,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),Z7404,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R (R Z2968 u50 50) u57 57) u62 62) u186 186)⟩,⟨⟨(R Z379 u4 4),Z5263,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1440 96),(R Z7037 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,Z7536,Z2231,Z2231⟩,(R u126 Z3192 126)⟩,⟨⟨Z668,Z5867,Z668,Z668⟩,⟨(R u96 Z1644 96),Z7152,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z7746,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3660⟩,⟨⟨Z979,Z6346,Z979,Z979⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7267 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4754⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5098,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1283 89),Z6940,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7445,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z471,Z5306,Z471,Z471⟩,⟨(R u21 Z1486 21),Z7059,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2259 48),Z7559,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z724,Z6074,Z724,Z724⟩,⟨(R u2 Z1725 2),(R Z7186 u74 74),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2411 48),Z7774,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3832⟩,⟨⟨(R u68 Z1021 68),Z6409,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1930,Z7301,Z1930,Z1930⟩,(R (R Z2731 u85 85) u119 119),Z4805⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5144,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1337 89),Z6963,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2159,Z7466,Z2159,Z2159⟩,Z3049⟩,⟨⟨Z555,Z5534,Z555,Z555⟩,⟨(R u96 Z1546 96),Z7086,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z7602,Z2305,Z2305⟩,Z3432⟩,⟨⟨Z769,Z6162,Z769,Z769⟩,⟨Z1797,(R Z7207 u74 74),Z1797,Z1797⟩,⟨(R u48 Z2471 48),Z7810,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4148⟩,⟨⟨(R u21 Z1099 21),Z6598,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1962,Z7324,Z1962,Z1962⟩,(R Z2783 u114 114),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5007,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z6903 u74 74),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2014,Z7369,Z2014,Z2014⟩,(R u113 Z2921 113)⟩,⟨⟨Z342,Z5234,Z342,Z342⟩,⟨(R u89 Z1400 89),Z7010,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2205,Z7522,Z2205,Z2205⟩,(R (R (R (R Z3127 u53 53) u57 57) u62 62) u189 189)⟩,⟨⟨Z621,Z5720,Z621,Z621⟩,⟨(R u96 Z1602 96),Z7134,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z7632,Z2339,Z2339⟩,Z3596⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6298,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u68 Z1854 68),(R Z7252 u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u113 Z2604 113),Z4632⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5068,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1221 32),Z6924,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z7409,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u68 Z385 68),Z5272,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1450 96),(R Z7043 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2235,Z7540,Z2235,Z2235⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z676,Z5943,Z676,Z676⟩,⟨(R u96 Z1649 96),Z7160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7752,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3733⟩,⟨⟨(R Z985 u81 81),Z6361,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1900,(R Z7272 u74 74),Z1900,Z1900⟩,Z2671,Z4767⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5107,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u89 Z1293 89),Z6946,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2131,Z7452,Z2131,Z2131⟩,Z3031⟩,⟨⟨(R u2 Z476 2),Z5420,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1502,Z7067,Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z7588,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z738,Z6098,Z738,Z738⟩,⟨Z1749,(R Z7192 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z7779,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3862⟩,⟨⟨(R u68 Z1027 68),Z6422,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1943,Z7306,Z1943,Z1943⟩,(R (R (R (R Z2756 u50 50) u53 53) u62 62) u182 182),Z4817⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5173,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1348,Z6968,Z1348,Z1348⟩,⟨Z2168,Z7476,Z2168,Z2168⟩,Z3054⟩,⟨⟨Z560,Z5541,Z560,Z560⟩,⟨(R u96 Z1556 96),Z7090,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,Z7606,Z2310,Z2310⟩,Z3437⟩,⟨⟨Z773,(R Z6178 u74 74),Z773,Z773⟩,⟨Z1812,(R Z7212 u74 74),Z1812,Z1812⟩,⟨(R u112 Z2476 112),Z7835,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4224⟩,⟨⟨(R u21 Z1105 21),Z6622,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1969,Z7329,Z1969,Z1969⟩,(R u55 Z2807 55),Z4907⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5050,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1191,(R Z6909 u74 74),Z1191,Z1191⟩,⟨(R Z2024 u119 119),Z7376,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u113 Z2930 113)⟩,⟨⟨Z348,Z5247,Z348,Z348⟩,⟨Z1406,Z7017,Z1406,Z1406⟩,⟨Z2219,Z7526,Z2219,Z2219⟩,(R u126 Z3133 126)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5743,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),Z7138,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z7736,Z2343,Z2343⟩,Z3617⟩,⟨⟨Z936,Z6313,Z936,Z936⟩,⟨(R u68 Z1859 68),(R Z7257 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u113 Z2617 113),Z4696⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5077,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1236 96),Z6929,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z7415,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u126 Z2991 126)⟩,⟨⟨Z403,Z5286,Z403,Z403⟩,⟨(R u96 Z1457 96),(R Z7047 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2239,Z7546,Z2239,Z2239⟩,Z3211⟩,⟨⟨Z680,Z6038,Z680,Z680⟩,⟨(R u96 Z1655 96),(R Z7173 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z7760,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3760⟩,⟨⟨Z993,Z6367,Z993,Z993⟩,⟨Z1912,(R Z7284 u74 74),Z1912,Z1912⟩,(R Z2675 u114 114),Z4776⟩⟩,⟨⟨⟨Z263,Z5127,Z263,Z263⟩,⟨(R u89 (R Z1304 u81 81) 89),Z6952,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2136,Z7456,Z2136,Z2136⟩,Z3037⟩,⟨⟨Z519,Z5459,Z519,Z519⟩,⟨(R u89 Z1511 89),Z7073,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2280 112),Z7592,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨Z748,Z6114,Z748,Z748⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7196 u74 74),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2435 112),Z7785,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3880⟩,⟨⟨(R u68 Z1034 68),Z6535,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1953,Z7312,Z1953,Z1953⟩,Z2763,Z4825⟩⟩,⟨⟨⟨Z310,Z5186,Z310,Z310⟩,⟨Z1369,Z6993,Z1369,Z1369⟩,⟨Z2183,Z7486,Z2183,Z2183⟩,Z3078⟩,⟨⟨Z564,Z5565,Z564,Z564⟩,⟨(R u126 (R u96 Z1560 96) 126),Z7098,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨Z2315,Z7611,Z2315,Z2315⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6202 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1817,(R Z7218 u74 74),Z1817,Z1817⟩,(R u112 Z2481 112),Z4344⟩,⟨⟨Z1138,(R Z6884 u74 74),Z1138,Z1138⟩,⟨Z1976,Z7354,Z1976,Z1976⟩,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z4917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31191 ok31191)
