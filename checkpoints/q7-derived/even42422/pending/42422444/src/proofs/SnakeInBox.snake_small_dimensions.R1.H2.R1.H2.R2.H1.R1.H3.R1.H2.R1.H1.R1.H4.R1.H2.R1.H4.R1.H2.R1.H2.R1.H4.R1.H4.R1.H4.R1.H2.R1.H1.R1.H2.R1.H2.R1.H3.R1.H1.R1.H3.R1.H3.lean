import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s26727 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 7822122127965194256400) (lf 2113542) (lf 2113542)) (node (lf 97318121824421) (lf 765700456734605324) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 9224317869750525509644) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990867) (lf 9002920928561263624234) (lf 1990867) (lf 1990867))) (node (node (lf 95118293082253) (lf 7379517368183718068248) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419407) (lf 10335035418) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 9076743918260092289038) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025498824769596)) (node (node (lf 47830836371463) (lf 8043744272225569259548) (lf 47830836371463) (lf 47830836371463)) (node (lf 8120639529) (lf 9002641686692668473352) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 7231817313704694988822) (lf 138003407855819) (lf 138003407855819)) (lf 3326235)) (node (node (lf 8117414157133615939724) (lf 8043618181331607306286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516157) (lf 115457848393736) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 9076680874462378754074) (lf 2105561) (lf 2105561)) (lf 3539285))) (node (node (node (lf 2617368583) (lf 7379472327789397770256) (lf 2617368583) (lf 2617368583)) (node (lf 163831125229611) (lf 1157518572252381198) (lf 163831125229611) (lf 163831125229611)) (node (lf 112713566560397) (lf 6051207674188580175886) (lf 112713566560397) (lf 112713566560397)) (node (lf 134705544077493) (lf 115461874925636) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9961593097067841052678) (lf 6198817663272125448220) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16174686381) (lf 765703206922960934) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854716100) (lf 747682203089190932) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056889)) (node (node (lf 13745439023113) (lf 7379508364282998194206) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107371) (lf 747672307484491784) (lf 12685107371) (lf 12685107371)) (node (lf 6241755165) (lf 9076545764274534137878) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 122606218076303) (lf 8043699252721969889338) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515681) (lf 675616911396077580) (lf 1515681) (lf 1515681)) (node (lf 16175112393) (lf 7748398213060121411620) (lf 16175112393) (lf 16175112393)) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 8043681215233716191248) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898341) (lf 141298653020180) (lf 33538124898341) (lf 33538124898341)) (node (lf 1827023) (lf 9002704740385986658318) (lf 1827023) (lf 1827023)) (node (lf 140204310192311) (lf 137452510462026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907356971112272592904) (lf 7379454319987958022172) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 1125993376136511530) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401625) (lf 909818389160312852) (lf 5973401625) (lf 5973401625)) (lf 3449251)) (node (node (lf 50031738724379) (lf 7822320294045380313118) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 6051225685288554807304) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 111060741341206) (lf 6376054863) (lf 6376054863)) (lf 3359031)) (node (node (lf 29140078370853) (lf 9150566961834990714964) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964864197) (lf 9076473701182937939980) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925291) (lf 9224317882944665042980) (lf 1925291) (lf 1925291)) (lf 3244411))) (node (node (node (lf 11476885643) (lf 8043483061248158040088) (lf 11476885643) (lf 11476885643)) (node (lf 846773498580074636) (lf 945844442500841494) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399313) (lf 9002776797980024717326) (lf 14027399313) (lf 14027399313)) (lf 69827243499579)) (node (node (lf 29139004497941) (lf 7379517370382741323804) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 1098993768604794962) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978075) (lf 1126007667169984532) (lf 67626206978075) (lf 67626206978075)) (lf 3522833)) (node (node (lf 8043618172539877081226) (lf 8043555127638289121320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 9224119709167897591816) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 7748371185964799000602) (lf 778329) (lf 778329)) (lf 3457353)) (node (node (lf 25841275035655) (lf 765700456466169864) (lf 25841275035655) (lf 25841275035655)) (node (lf 14564270277) (lf 9224119711366920847372) (lf 14564270277) (lf 14564270277)) (node (lf 131957100495022) (lf 9076707902657212792870) (lf 131957100495022) (lf 131957100495022)) (lf 6198790635077291409424)))) (node (node (node (node (lf 9799024772) (lf 6198817656675055681552) (lf 9799024772) (lf 9799024772)) (node (lf 11879653543) (lf 1157540562351046668) (lf 11879653543) (lf 11879653543)) (node (lf 1053955576194228362) (lf 9224470992137856385036) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68727329169461) (lf 9224317886243199926314) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7526974222789667537028) (lf 7822320290746845429784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 1107974029354909722) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 137448483930126) (lf 119311307530437) (lf 119311307530437)) (lf 1153060609204125884)) (node (node (lf 10256777044238889312262) (lf 9371927859933582409756) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639129) (lf 5534662808028219293704) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 9076491721079005593622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473693)) (node (node (lf 52228882915351) (lf 9371864819434403758126) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 134149546344456) (lf 466993) (lf 466993)) (node (lf 9445732885817342951584) (lf 115459056353306) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408225))) (node (node (node (lf 22541129293831) (lf 8043555114444149587984) (lf 22541129293831) (lf 22541129293831)) (node (lf 129205167038635) (lf 945844441963970574) (lf 129205167038635) (lf 129205167038635)) (node (lf 990906280989769868) (lf 7453160223793056235534) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150688575524852891828) (lf 134153572876356) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113809185431691) (lf 6862900449926877265948) (lf 113809185431691) (lf 113809185431691)) (node (lf 12550856885) (lf 945847192018108454) (lf 12550856885) (lf 12550856885)) (node (lf 103367511432038939215151126) (lf 10334978068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105593)) (node (node (lf 31337759285257) (lf 7379517371482252951582) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325099) (lf 9126969352) (lf 12819325099) (lf 12819325099)) (node (lf 16980353243) (lf 7748398205363540017174) (lf 16980353243) (lf 16980353243)) (lf 3506473)) (node (node (lf 8191210140627843104910) (lf 8043744288718243676218) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105505) (lf 9395404812) (lf 2105505) (lf 2105505)) (node (lf 15369576617) (lf 7748515306650433257508) (lf 15369576617) (lf 15369576617)) (lf 3309941))) (node (node (node (lf 756688309946753156) (lf 7600977371862391160848) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 97318390292645) (lf 115459526115348) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465169) (lf 7748371179367729233934) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371592886) (lf 134154512400466) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 79724190736521) (lf 7822194192156302082076) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187381) (lf 17248583748) (lf 16443187381) (lf 16443187381)) (node (lf 14564384981) (lf 1107976775717404692) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 1270064576834273307) (lf 7600977379558972555294) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107741) (lf 84671522357256) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 115458787917846) (lf 6375989279) (lf 6375989279)) (lf 3440961)) (node (node (lf 99517413531813) (lf 10805583892) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 7748326142271943819276) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114734827) (lf 9224471005331995918372) (lf 17114734827) (lf 17114734827)) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 7526983234382605828120) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510375) (lf 1125988427595989014) (lf 97318524510375) (lf 97318524510375)) (node (lf 185823237144659) (lf 7748515294555805351950) (lf 185823237144659) (lf 185823237144659)) (lf 139105067032763)) (node (node (lf 1243022086335823893) (lf 7822257242551085383708) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16577454263) (lf 17248977012) (lf 16577454263) (lf 16577454263)) (node (lf 67626072694859) (lf 1107996566926999572) (lf 67626072694859) (lf 67626072694859)) (lf 3326229)) (node (node (lf 51129237069845) (lf 8043618178033072422952) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 9076563770976462258184) (lf 8523341871) (lf 8523341871)) (node (lf 1056857) (lf 7231871359099246788634) (lf 1056857) (lf 1056857)) (lf 3260747)) (node (node (lf 3154436103) (lf 10805641224) (lf 3154436103) (lf 3154436103)) (node (lf 1777865) (lf 7453367388276404027404) (lf 1777865) (lf 1777865)) (node (lf 1657395039200477232) (lf 9224317884044176670758) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 7379382255796850196496)))) (node (node (node (node (lf 11074117765) (lf 7379409277394614468624) (lf 11074117765) (lf 11074117765)) (node (lf 12416524453) (lf 1107974028415385612) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 882783596853755918) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104664576213) (lf 9076897056040585953322) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7527046286980976582788) (lf 9371846792941266337816) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288670225) (lf 882795697723179044) (lf 3288670225) (lf 3288670225)) (node (lf 134704470319301) (lf 747680004065902612) (lf 134704470319301) (lf 134704470319301)) (lf 14093889002893308837950)) (node (node (lf 118208171532435) (lf 8043537107742221467678) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622837) (lf 7231763262812585050120) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 90170020102166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440927)) (node (node (lf 34636696838159) (lf 7822320306140008218676) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 9224479997138087886856) (lf 1564849) (lf 1564849)) (node (lf 16242262244) (lf 9076897047244492931098) (lf 16242262244) (lf 16242262244)) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 8043564121643404345360) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199746654346) (lf 1125988427059118094) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448523) (lf 9224047654872394416142) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 9224471022924181962820) (lf 8523817079) (lf 8523817079))) (node (node (lf 927837190414786698) (lf 7822131141761518780444) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16308986039) (lf 17248337958) (lf 16308986039) (lf 16308986039)) (node (lf 14564384919) (lf 882795691481792532) (lf 14564384919) (lf 14564384919)) (lf 3227907)) (node (node (lf 84628054252200188107194376) (lf 7600896314765679738910) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856939) (lf 6124994647185017716744) (lf 16845856939) (lf 16845856939)) (node (lf 14832803997) (lf 9224137731262988501014) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 270365) (lf 9371927876426256826426) (lf 270365) (lf 270365)) (node (lf 1459212463857270853) (lf 5682272791614206427148) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711753897) (lf 9224254832549881741348) (lf 16711753897) (lf 16711753897)) (lf 3408249))) (node (node (node (lf 900812294652559497) (lf 8043744265628499492880) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915460059277) (lf 135250735710228) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965201) (lf 6272640660667535507470) (lf 7583965201) (lf 7583965201)) (node (lf 16712130805) (lf 9224471030620763357266) (lf 16712130805) (lf 16712130805))) (node (node (lf 7674638256168252850312) (lf 6862972507520915324956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1098981675520925860) (lf 1157540566511796298) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368585) (lf 11408850964) (lf 14564368585) (lf 14564368585)) (lf 3244301)) (node (node (lf 102814874558611) (lf 8043735266125826129950) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091067) (lf 90169080578056) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 134150485868566) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 99517413499013) (lf 137449759055994) (lf 99517413499013) (lf 99517413499013)) (node (lf 1753288) (lf 6272631652368769122316) (lf 1753288) (lf 1753288)) (node (lf 17114734767) (lf 7453367402570055188518) (lf 17114734767) (lf 17114734767)) (lf 3539325))) (node (node (node (lf 1206988891270283277) (lf 8043537104443686584344) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 105015105904807) (lf 1157518573057687578) (lf 105015105904807) (lf 105015105904807)) (node (lf 133605361361107) (lf 9224254820455253835790) (lf 133605361361107) (lf 133605361361107)) (lf 9372081034555501134010)) (node (node (lf 1237015) (lf 9297996768450533867548) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1126035157578367094) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 1126015363751493652) (lf 121510733439179) (lf 121510733439179)) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 8043618180232095678508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 107761266884616) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 9224119719063502241818) (lf 1827025) (lf 1827025)) (lf 3162451)) (node (node (lf 11678318759) (lf 1125988426656464904) (lf 11678318759) (lf 11678318759)) (node (lf 13490495625) (lf 9224254819355742208012) (lf 13490495625) (lf 13490495625)) (node (lf 16846332147) (lf 9076897053841562697766) (lf 16846332147) (lf 16846332147)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1006706695) (lf 6420223621556246741008) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 725164211931660302) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458639373) (lf 1098956382188765198) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641074869) (lf 111063828348996) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43432789811215) (lf 8043735262827291246616) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 17248321572) (lf 11879702673) (lf 11879702673)) (node (lf 990910679573217476) (lf 10066509844) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445881521099733975230)) (node (node (lf 963870386017198226) (lf 8043555122140730982430) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1531963) (lf 9002650693891923230728) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 7453232285785140805654) (lf 8389369947) (lf 8389369947)) (lf 3260709)) (node (node (lf 86441664369572614550798350) (lf 8043744285419708792884) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 7748272099076415275020) (lf 1548465) (lf 1548465)) (node (lf 16443547845) (lf 7748380198661611896868) (lf 16443547845) (lf 16443547845)) (lf 3408241))) (node (node (node (lf 9740061028098951421958) (lf 8043618164838932889616) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053944579064422538) (lf 141298250317844) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695947) (lf 7231817309306648477710) (lf 1695947) (lf 1695947)) (node (lf 140204444672183) (lf 9076743951245441122378) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9346855575561) (lf 9150296715071022415900) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053122248850) (lf 945849391041364010) (lf 133053122248850) (lf 133053122248850)) (node (lf 16577716439) (lf 1098968476816801812) (lf 16577716439) (lf 16577716439)) (lf 3318163)) (node (node (lf 972878685320454280) (lf 8855274911780210950174) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 7748308125674411048968) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 9002893895968383074326) (lf 6376087639) (lf 6376087639)) (lf 3391789)) (node (node (lf 1319069) (lf 9372026965513663807564) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 7453160222693544607756) (lf 178126521466949) (lf 178126521466949)) (node (lf 136354744303784) (lf 9076707901557701165092) (lf 136354744303784) (lf 136354744303784)) (lf 3506553))) (node (node (node (lf 13624254603) (lf 6862891440528599253016) (lf 13624254603) (lf 13624254603)) (node (lf 846773498580123812) (lf 747686058896179222) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448465) (lf 9076545759876487626766) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 137455463252086) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 7822203199355556839452) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544570728470) (lf 1107996569813041226) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16711884953) (lf 909834881834975252) (lf 16711884953) (lf 16711884953)) (lf 3408145)) (node (node (lf 8043492070650799079562) (lf 9298140884738121613342) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 7748380183268449107976) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 9224470997635414523926) (lf 14967038111) (lf 14967038111)) (lf 3260741)) (node (node (lf 1026915284316102788) (lf 725162012505718792) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1477229061658452036) (lf 7748380185467472363532) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15772278959) (lf 9076680881059448520742) (lf 15772278959) (lf 15772278959)) (lf 3506559))) (node (node (node (lf 95117487743115) (lf 7379481339386699038744) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819226795) (lf 909815645750247450) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 9076707889463073259534) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 30238247673863) (lf 8043699236229295472668) (lf 30238247673863) (lf 30238247673863)) (node (lf 3825655833) (lf 7231754255613330292744) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139035) (lf 1126034055449444372) (lf 138003542139035) (lf 138003542139035)) (lf 3195163)) (node (node (lf 121506572230797) (lf 9371864818334892130348) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325175) (lf 111059801817096) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 7453367395972985421850) (lf 1810641) (lf 1810641)) (lf 3293523)) (node (node (lf 22542605918217) (lf 725164211797442572) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 9224281840953506480140) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577880275) (lf 107763548586026) (lf 16577880275) (lf 16577880275)) (lf 6641530507245635469328))))) (node (node (node (node (node (lf 1138821) (lf 7895909104260166680592) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 882794047046451212) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 134149814779916) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 9076707904856236048426) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 7379535382582227583000) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226767) (lf 10805788698) (lf 12819226767) (lf 12819226767)) (node (lf 64327135043605) (lf 9224317870850037137422) (lf 64327135043605) (lf 64327135043605)) (lf 1153060609606975676)) (node (node (lf 47832447049751) (lf 8855419025868775440412) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 9076428662987640897544) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 7748326147769501958166) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 990895282853224588) (lf 9297996778346138517550) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516153) (lf 9002956938666584981512) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 9224254827052323602458) (lf 1777825) (lf 1777825)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 7527046280379342618640) (lf 2617434119) (lf 2617434119)) (node (lf 102816082665643) (lf 882794047180668942) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 6124994650483552600078) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298276040563618513108) (lf 9002956971651933814852) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961593105863934074886) (lf 6346391615862070296604) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879653521) (lf 1157518573862993958) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 882790193923571732) (lf 1761367) (lf 1761367)) (lf 1056881)) (node (node (lf 31337759301653) (lf 7822230222052832739358) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107355) (lf 765686706262409224) (lf 12685107355) (lf 12685107355)) (node (lf 8389369885) (lf 9224119716864478986262) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 7010483411371519295630) (lf 9371864826031473524794) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105529) (lf 747674506507747340) (lf 2105529) (lf 2105529)) (node (lf 16175112361) (lf 93469494558756) (lf 16175112361) (lf 16175112361)) (lf 3539313))) (node (node (node (lf 110510650499205) (lf 9150485859658302554128) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 107762944606228) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972559) (lf 9224065669270903930894) (lf 14966972559) (lf 14966972559)) (node (lf 1144050661371822294) (lf 9076897073632771997770) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 82209907429036952849072140) (lf 6420241642551826022428) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11363716799950966136868) (lf 909834887673495620) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385241) (lf 945847186716147732) (lf 5973385241) (lf 5973385241)) (lf 3482023)) (node (node (lf 50031738740763) (lf 7896107270340352737310) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 6125012661583527231496) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 9002920917566147346454) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 160531650773029) (lf 9298140914424935563348) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965060) (lf 9224047653772882788364) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16846250187) (lf 134151425392676) (lf 16846250187) (lf 16846250187)) (lf 3277179))) (node (node (node (lf 13624369291) (lf 6198817661073102192664) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1157540563022135318) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 9076563774274997141518) (lf 16174948497) (lf 16174948497)) (lf 1702428837122097210)) (node (node (lf 46731190542357) (lf 7822239228152575868956) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 1108000967859552338) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 945866977925742612) (lf 52232909905995) (lf 52232909905995)) (lf 3178773)) (node (node (lf 1286173) (lf 7379508369780556333096) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 7231889363602151653384) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 90170288537626) (lf 778321) (lf 778321)) (lf 3162443)) (node (node (lf 3154452519) (lf 882794046778015752) (lf 3154452519) (lf 3154452519)) (node (lf 1646789) (lf 93467883945996) (lf 1646789) (lf 1646789)) (node (lf 139654084542638) (lf 9224281855247157641254) (lf 139654084542638) (lf 139654084542638)) (lf 6346364587667236257808)))) (node (node (node (node (lf 9463472261) (lf 6346391609265000529936) (lf 9463472261) (lf 9463472261)) (node (lf 12416524455) (lf 10805673996) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173263995018) (lf 9224479999337111142412) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1675407239156768852) (lf 134151828045866) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7527046280383705464964) (lf 7896107267041817853976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 1125988427864424474) (lf 3288703017) (lf 3288703017)) (node (lf 134704738771155) (lf 9076897040647423164430) (lf 134704738771155) (lf 134704738771155)) (lf 2089087)) (node (node (lf 10256777044239291965446) (lf 6346436652957855711262) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 6051171642093026263048) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 9224065673668950442006) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077)) (node (node (lf 34636696870927) (lf 8043708253324154880046) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 135249057988616) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925349) (lf 134150754304026) (lf 1925349) (lf 1925349)) (lf 3440993))) (node (node (node (lf 40133315338247) (lf 9371720687753653223440) (lf 40133315338247) (lf 40133315338247)) (node (lf 129204227498123) (lf 10805690382) (lf 129204227498123) (lf 129204227498123)) (node (lf 990906280989720716) (lf 7748308128972945932302) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9298262528114529304756) (lf 135253084520516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198828687) (lf 7379409283991684235292) (lf 113811198828687) (lf 113811198828687)) (node (lf 12282405011) (lf 11140382753) (lf 12282405011) (lf 12282405011)) (node (lf 14564384979) (lf 1107970178647539732) (lf 14564384979) (lf 14564384979)) (lf 2105585)) (node (node (lf 48929945329673) (lf 8043600158137004769310) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325083) (lf 1107960283042840584) (lf 12819325083) (lf 12819325083)) (node (lf 14832853149) (lf 93468555034646) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 8191210140627843072142) (lf 8855419042361449857082) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445588753034933305504) (lf 1098955282677137420) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081609) (lf 107763145932836) (lf 16712081609) (lf 16712081609)) (lf 3342709))) (node (node (node (lf 900803498022609028) (lf 8043699229632225706000) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292621) (lf 1318932) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448841) (lf 90169483231246) (lf 5436448841) (lf 5436448841)) (node (lf 1144050111280234678) (lf 135254024044626) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 97316510998665) (lf 8043555121041219354652) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058213) (lf 1107993271278157892) (lf 12685058213) (lf 12685058213)) (node (lf 14564384969) (lf 882798990016725012) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 1270064576834289691) (lf 8043699237328807100446) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107381) (lf 9224065665972369047560) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 9002956946363166375958) (lf 8523603999) (lf 8523603999)) (lf 3473729)) (node (node (lf 95119098552453) (lf 93469293944874) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430101705) (lf 84671790792716) (lf 14430101705) (lf 14430101705)) (node (lf 16175161551) (lf 7231889380094826070054) (lf 16175161551) (lf 16175161551)) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 8043492068447412797464) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702699) (lf 738678859909857306) (lf 11879702699) (lf 11879702699)) (node (lf 185823505580115) (lf 107761669537806) (lf 185823505580115) (lf 185823505580115)) (lf 140204578660539)) (node (node (lf 1243039678521868309) (lf 8043618171436002656284) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12282290327) (lf 17248993398) (lf 12282290327) (lf 12282290327)) (node (lf 50033349713947) (lf 1126010965704917012) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 33537051025421) (lf 7822320299542938452008) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 9224137723566407106568) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 7453232287984164061210) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293515)) (node (node (lf 10846928735012546469894) (lf 17248092168) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564270217) (lf 7748515293456293724172) (lf 14564270217) (lf 14564270217)) (node (lf 1974481) (lf 134151559610406) (lf 1974481) (lf 1974481)) (lf 7526956208386795044880)))) (node (node (node (node (lf 13221601413) (lf 7526983229984559317008) (lf 13221601413) (lf 13221601413)) (node (lf 11342749833) (lf 1125988426924900364) (lf 11342749833) (lf 11342749833)) (node (lf 51132458688581) (lf 909805195020632078) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104664576181) (lf 9224471008630530801706) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 8043699234030272217112) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 909817295487451172) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 882787994900283412) (lf 134704738771141) (lf 134704738771141)) (lf 17114816759)) (node (node (lf 118209782210711) (lf 6420241643651337650206) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416524441) (lf 7453124191697502322696) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956382669815962) (lf 9224110709665224228886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 52228882882575) (lf 9371864822732938641460) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564833) (lf 5534662810227242549260) (lf 1564833) (lf 1564833)) (node (lf 2007269) (lf 6272640672762163413028) (lf 2007269) (lf 2007269)) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 7379508356586416799760) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064430763) (lf 88520752545812) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1712335) (lf 6051225688587089690638) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 9224480030123436720196) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354318991) (lf 7895918118056491204636) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16308986003) (lf 1107976778603741222) (lf 16308986003) (lf 16308986003)) (node (lf 14967038163) (lf 909817289648668692) (lf 14967038163) (lf 14967038163)) (lf 3252619)) (node (node (lf 828750302635278472) (lf 7822257243650597011486) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845856923) (lf 6272568599774962565128) (lf 16845856923) (lf 16845856923)) (node (lf 16980353229) (lf 7453367393773962166294) (lf 16980353229) (lf 16980353229)) (lf 3309867)) (node (node (lf 270361) (lf 9371864833728054919240) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 6051207673089068548108) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136355549839560) (lf 7748542328248197529636) (lf 136355549839560) (lf 136355549839560)) (lf 3424633))) (node (node (node (lf 9597722763) (lf 5829873772398985314328) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 137449758998548) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 7231871352502177021966) (lf 14027448525) (lf 14027448525)) (node (lf 16712130777) (lf 9224480037820018114642) (lf 16712130777) (lf 16712130777))) (node (node (lf 7674638256168252833928) (lf 7379481341585722294300) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 13557309514) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1098971775351734292) (lf 16711885013) (lf 16711885013)) (lf 3293453)) (node (node (lf 102814874558603) (lf 8043744273325080887326) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685058221) (lf 6272640657369000624136) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 135249997512726) (lf 14967070879) (lf 14967070879)) (lf 3178821)) (node (node (lf 125906229502117) (lf 725156514947497992) (lf 125906229502117) (lf 125906229502117)) (node (lf 1753294) (lf 90169349013516) (lf 1753294) (lf 1753294)) (node (lf 16174932143) (lf 7748515307749944885286) (lf 16174932143) (lf 16174932143)) (lf 3359103))) (node (node (node (lf 1207006483456327693) (lf 7379472332187444281368) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 96218744414351) (lf 882790193923629082) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771796639890) (lf 7748542316153569624078) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372081034554964132026)) (node (node (lf 17044108140551) (lf 9371783744745506291740) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802505322663) (lf 630578715964833800) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003542139091) (lf 16375513108) (lf 138003542139091) (lf 138003542139091)) (lf 3473689)) (node (node (lf 85837127663781805736280076) (lf 7527172396562072010796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325179) (lf 9076680864566774104072) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 7231889373497756303386) (lf 2105567) (lf 2105567)) (lf 3195219)) (node (node (lf 12215189671) (lf 725157614727577612) (lf 12215189671) (lf 12215189671)) (node (lf 1663051) (lf 7748542315054057996300) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 9224471006431507546150) (lf 16443662547) (lf 16443662547)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1543577607) (lf 7527028265980833103888) (lf 1543577607) (lf 1543577607)) (node (lf 1342104577880981547) (lf 738678859104550926) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724082885) (lf 1107963581577723918) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664461525) (lf 9002920942854914785348) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863553039) (lf 8043744270026546003992) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686383) (lf 1107975679092113444) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716114) (lf 1098960780235292692) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105473)) (node (node (lf 963870386419859607) (lf 6862972508620426952734) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624059232283) (lf 9076437670186895654920) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 7748380190965030502422) (lf 6241869853) (lf 6241869853)) (lf 3309861)) (node (node (lf 86441664369572614550765582) (lf 8043618185729653817398) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 78074720927756) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3441009))) (node (node (node (lf 9740205143287027277830) (lf 7527172381168909221904) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 91270269943828) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 7453178238191565750286) (lf 13893197967) (lf 13893197967)) (node (lf 136905775308983) (lf 9224317903835385970762) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26939175854093) (lf 9297870667660967264284) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053390684306) (lf 11409825834) (lf 133053390684306) (lf 133053390684306)) (node (lf 16577650839) (lf 1125990074983677972) (lf 16577650839) (lf 16577650839)) (lf 3326211)) (node (node (lf 1269787) (lf 9150422816960100646942) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 82472499068936) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 9076680872263355498518) (lf 6376087631) (lf 6376087631)) (lf 3457325)) (node (node (lf 1319065) (lf 9372062994310682837068) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 7748308127873434304524) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549610152) (lf 9224281854147646013476) (lf 136355549610152) (lf 136355549610152)) (lf 3539321))) (node (node (node (lf 10403045515) (lf 7379400274593406222360) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 765700457405693974) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432137) (lf 7231889366900686536718) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 9224480056511715786868) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1269907) (lf 8043564128240474112028) (lf 1269907) (lf 1269907)) (node (lf 12416639143) (lf 1126010968322555978) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 945863679390810132) (lf 1794139) (lf 1794139)) (lf 3440913)) (node (node (lf 8043618172539944263826) (lf 9371927861033094037534) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091053) (lf 91268592222216) (lf 16980091053) (lf 16980091053)) (node (lf 17114587343) (lf 9224480004834669281302) (lf 17114587343) (lf 17114587343)) (lf 3293509)) (node (node (lf 1026919682362613892) (lf 725164211529007112) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1477229061658451976) (lf 91268860657676) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 17114456239) (lf 7748542329347709157414) (lf 17114456239) (lf 17114456239)) (lf 3539327))) (node (node (node (lf 112711552835723) (lf 8043564126041450856472) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452175) (lf 1157536165243994138) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 9224281842053018107918) (lf 48933972369477) (lf 48933972369477)) (lf 68727732084829)) (node (node (lf 47830433718279) (lf 9371864809538799108124) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825639449) (lf 7453115184498247565320) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 1126035154961088532) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 121508719730843) (lf 8043735273822407524396) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 9002920909869565952008) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 7748515301152875118618) (lf 2105565) (lf 2105565)) (lf 3342675)) (node (node (lf 26940786647049) (lf 738678858970333196) (lf 26940786647049) (lf 26940786647049)) (node (lf 181424653697099) (lf 115458116829196) (lf 181424653697099) (lf 181424653697099)) (node (lf 2023667) (lf 9002893906963499352106) (lf 2023667) (lf 2023667)) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 1204357) (lf 8043483056850111528976) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 909815644810723340) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398221003) (lf 135249326424076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727597867093) (lf 115460130095146) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552835717) (lf 8043618169236979400728) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 17248239642) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 134149948997646) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513900345000124)) (node (node (lf 10256632915856673923078) (lf 9150566931048665137180) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416639157) (lf 9224002615577585745928) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 84672461881366) (lf 138003407855771) (lf 138003407855771)) (lf 3391773)) (node (node (lf 17044242358287) (lf 9371783754641110941742) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 9076743914961557405704) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 7748542322750639390746) (lf 2105553) (lf 2105553)) (lf 3318163))) (node (node (node (lf 1122313) (lf 7600833256674315042832) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 1157532865903755278) (lf 129204361732267) (lf 129204361732267)) (node (lf 990906280989769924) (lf 6272568603073497448462) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298276040563618513076) (lf 9076743947946906239044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961593105864873598982) (lf 6420178592157042720796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16174686377) (lf 882796797234806822) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 909811792090447892) (lf 48934106587159) (lf 48934106587159)) (lf 2105599)) (node (node (lf 48929945346069) (lf 8043591150937750011934) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845873339) (lf 882780298318872584) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 7231889371298733047830) (lf 14832853205) (lf 14832853205)) (lf 3424553)) (node (node (lf 8191075032088930599054) (lf 8043708259921224646714) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1450145) (lf 765688905285664780) (lf 1450145) (lf 1450145)) (node (lf 16711983305) (lf 9224137738959569895460) (lf 16711983305) (lf 16711983305)) (lf 3178869))) (node (node (node (lf 110512261177481) (lf 9298059812248247402512) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898317) (lf 111055640731668) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695887) (lf 7231862345302922264590) (lf 1695887) (lf 1695887)) (node (lf 1144050661371822262) (lf 9224471026222716846154) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 82209907429036952849072136) (lf 7379472334386467536924) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 945863684692525124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973286937) (lf 11140382740) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 1270046982769180699) (lf 8043681222930297585694) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094009373) (lf 7231817306008113594376) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 9076707893861119770646) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 160532187643941) (lf 9371927890719907987540) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026932878649892996) (lf 6125012663782550487052) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16846250155) (lf 135250937036836) (lf 16846250155) (lf 16846250155)) (lf 3309947))) (node (node (node (lf 13624500363) (lf 6862900447727854010392) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 10805755926) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9224137726864941989902) (lf 1728595) (lf 1728595)) (lf 1702429936633724986)) (node (node (lf 46732801155093) (lf 8043600157037493141532) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 1126015366369067090) (lf 12819292327) (lf 12819292327)) (node (lf 52232909905947) (lf 13556596756) (lf 52232909905947) (lf 52232909905947)) (lf 3277077)) (node (node (lf 15944730714125) (lf 7379517376979811090472) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 93467615510536) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 9002749782979330211866) (lf 761945) (lf 761945)) (lf 3195211)) (node (node (lf 2751782919) (lf 909815644542287880) (lf 2751782919) (lf 2751782919)) (node (lf 13490495625) (lf 9002776796880513089548) (lf 13490495625) (lf 13490495625)) (node (lf 139653681889454) (lf 115459861659686) (lf 139653681889454) (lf 139653681889454)) (lf 6420151563962208682000)))) (node (node (node (node (lf 11074084997) (lf 6641539514444890226704) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 17248124940) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173398212746) (lf 675618010907705358) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1675405039931916340) (lf 135251339690026) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7527046286980976582794) (lf 8043681219631762702360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 747687708901818404) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785989) (lf 9224470993237368012814) (lf 121510330785989) (lf 121510330785989)) (lf 115457138711704186634616894)) (node (node (lf 118207768879251) (lf 6862945487022662680606) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 6124958618387998687240) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 7231862349700968775702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359007)) (node (node (lf 52228882915343) (lf 7822239241346715402292) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 137448081276936) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 135250265948186) (lf 1990885) (lf 1990885)) (lf 3473761))) (node (node (node (lf 40133852209159) (lf 7379481334988652527632) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816082649227) (lf 17248141326) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 82472901722126) (lf 1695823) (lf 1695823)) (node (lf 9298276040562678857908) (lf 137452107808836) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 783713206245908618) (lf 7526983236581629083676) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12550840467) (lf 11141390374) (lf 12550840467) (lf 12550840467)) (node (lf 135804250415315) (lf 1125984577425457172) (lf 135804250415315) (lf 135804250415315)) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 7379535385880762466334) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845889723) (lf 1125974681820758024) (lf 16845889723) (lf 16845889723)) (node (lf 14832804045) (lf 9002776802378071228438) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 1318945) (lf 9150566947541339553850) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1107962482066096140) (lf 1613893) (lf 1613893)) (node (lf 16712081577) (lf 9002893903664964468772) (lf 16712081577) (lf 16712081577)) (lf 3252619))) (node (node (node (lf 900812294115631236) (lf 9371864802941729341456) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 103915460059301) (lf 2105364) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965257) (lf 9002749776382260445198) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710259286072) (lf 137453047332946) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7674566190327676371080) (lf 9371720694350722990108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443220149) (lf 1126007669787672644) (lf 16443220149) (lf 16443220149)) (node (lf 16711885015) (lf 909820588183601172) (lf 16711885015) (lf 16711885015)) (lf 3211529)) (node (node (lf 87421711769747) (lf 9371864810638310735902) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 7231862342004387381256) (lf 12685107373) (lf 12685107373)) (node (lf 14967070935) (lf 9076743922658138800150) (lf 14967070935) (lf 14967070935)) (lf 3506497)) (node (node (lf 125905692598437) (lf 111061479989322) (lf 125905692598437) (lf 125905692598437)) (node (lf 14362984648) (lf 9002704739286475030540) (lf 14362984648) (lf 14362984648)) (node (lf 16175161519) (lf 7748398214159633039398) (lf 16175161519) (lf 16175161519)) (lf 3473789))) (node (node (node (lf 42334217707533) (lf 6862945483724127797272) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 747686059164614682) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505596499) (lf 9002893891570336563214) (lf 185823505596499) (lf 185823505596499)) (lf 138005018534075)) (node (node (lf 1243039680132481045) (lf 8855274910680699322396) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16577388711) (lf 16778535034) (lf 16577388711) (lf 16577388711)) (node (lf 67626072694811) (lf 14093533204) (lf 67626072694811) (lf 67626072694811)) (lf 3277079)) (node (node (lf 51129237069837) (lf 9371864816135868874792) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325111) (lf 7453367386077380771848) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 7748380193164053757978) (lf 1827037) (lf 1827037)) (lf 3342667)) (node (node (lf 100617059377319) (lf 1098966828892192776) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646729) (lf 107761535320076) (lf 1646729) (lf 1646729)) (node (lf 1974449) (lf 135251071254566) (lf 1974449) (lf 1974449)) (lf 7895891089861657165840)))) (node (node (node (node (lf 13221798021) (lf 8043492064049366286352) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 88520215658510) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 945833992576466958) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028053) (lf 9224480015829785559082) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17043571204103) (lf 9371864807339775852568) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702701) (lf 945846092506480676) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 909809593067159572) (lf 134705007206597) (lf 134705007206597)) (lf 17114816735)) (node (node (lf 819742003801809042) (lf 6862963501421172195358) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622825) (lf 7748272096877392019464) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 6272640665065582018582) (lf 6241869909) (lf 6241869909)) (lf 3178789)) (node (node (lf 86441664234464075638292494) (lf 9298113875234985246772) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 5682236762817187397644) (lf 2105535) (lf 2105535)) (node (lf 1876165) (lf 7231871364596804927524) (lf 1876165) (lf 1876165)) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 7379517363785671557136) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981860438154) (lf 88521021014036) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448463) (lf 6125012664882062114830) (lf 14027448463) (lf 14027448463)) (node (lf 8523800663) (lf 115462277578826) (lf 8523800663) (lf 8523800663))) (node (node (lf 927837191354310794) (lf 8043492070646436053020) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 102266796671122) (lf 882798996258062378) (lf 102266796671122) (lf 102266796671122)) (node (lf 16577650899) (lf 945846087204503572) (lf 16577650899) (lf 16577650899)) (lf 3260675)) (node (node (lf 972878685320454294) (lf 7896044219945569435678) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001260044443) (lf 7231799291609604079624) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738461) (lf 7748515298953851863062) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 270353) (lf 8043735291414593568844) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 6124994649384040972300) (lf 178125984563269) (lf 178125984563269)) (node (lf 136355549839528) (lf 111061680865316) (lf 136355549839528) (lf 136355549839528)) (lf 3449251))) (node (node (node (lf 10403029131) (lf 6198808653873847435288) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 725164212468531222) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 7453232281387094294542) (lf 14027448521) (lf 14027448521)) (node (lf 16712114361) (lf 135256305746036) (lf 16712114361) (lf 16712114361))) (node (node (lf 10403111059) (lf 7527055294175667142684) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 17248632906) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 1107978974740693012) (lf 16711885001) (lf 16711885001)) (lf 3211535)) (node (node (lf 102815008776339) (lf 8855419026968287068190) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058205) (lf 7231871349203642138632) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 137449020801046) (lf 14967038159) (lf 14967038159)) (lf 3195205)) (node (node (lf 810742502202318980) (lf 725157614459142152) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 6272640659568023879692) (lf 1646665) (lf 1646665)) (node (lf 17114685647) (lf 107763280150566) (lf 17114685647) (lf 17114685647)) (lf 3383707))) (node (node (node (lf 1207006484530069517) (lf 7527046284777389129752) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11745452199) (lf 882794047985975322) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970819895442) (lf 111060204470286) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9298289549712696230074)) (node (node (lf 30238650343447) (lf 7527172387765978988572) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 6051162634893771505672) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 16509747220) (lf 121510733439131) (lf 121510733439131)) (lf 3490073)) (node (node (lf 85837127663781805736230924) (lf 8043699245025388494892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292335) (lf 9224254817156718952456) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 7748398207562563272730) (lf 1826977) (lf 1826977)) (lf 3227987)) (node (node (lf 12215238823) (lf 88520081440780) (lf 12215238823) (lf 12215238823)) (node (lf 50033081294923) (lf 111060070252556) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007283) (lf 7453367404769078444074) (lf 2007283) (lf 2007283)) (lf 6346382602065745772560)))) (node (node (node (node (lf 2617319431) (lf 8043537100045640073232) (lf 2617319431) (lf 2617319431)) (node (lf 163830319906859) (lf 747686058359308302) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082829) (lf 1125977980355641358) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104664461493) (lf 9076707919149887209540) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25840603750407) (lf 8855419023669752184856) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879686313) (lf 1125990077601628196) (lf 11879686313) (lf 11879686313)) (node (lf 1098997070630109380) (lf 1107967979624251412) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1056895)) (node (node (lf 963870386419851410) (lf 8043564129339985739806) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 67624193450011) (lf 9224011622776840503304) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820749) (lf 91269531746326) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 87421577519247) (lf 8043744286519220420662) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 9002650696090946486284) (lf 2105533) (lf 2105533)) (node (lf 15369543845) (lf 7231889378995314442276) (lf 15369543845) (lf 15369543845)) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 7822320286348798918672) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 141298384551956) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7748326143371455447054) (lf 14966972619) (lf 14966972619)) (node (lf 140204310421719) (lf 134153975529546) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 44531361898505) (lf 9371657643955939688476) (lf 44531361898505) (lf 44531361898505)) (node (lf 133053390700690) (lf 17248370730) (lf 133053390700690) (lf 133053390700690)) (node (lf 9076798002144061571222) (lf 765703198936973332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 32437673631771) (lf 9297996769550045495326) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 9002686722688942260232) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 9224254824853300346902) (lf 8523604059) (lf 8523604059)) (lf 3391797)) (node (node (lf 1319057) (lf 9372081008709192351820) (lf 1319057) (lf 1319057)) (node (lf 117111747289221) (lf 82472767504396) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056427) (lf 115459727441956) (lf 2056427) (lf 2056427)) (lf 3187075))) (node (node (node (lf 11476787339) (lf 7526974227183351070744) (lf 11476787339) (lf 11476787339)) (node (lf 846773498580123788) (lf 1157518572789252118) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027432081) (lf 7453250295785603809294) (lf 14027432081) (lf 14027432081)) (lf 69827377979451)) (node (node (lf 14161240211) (lf 7379508363183486566428) (lf 14161240211) (lf 14161240211)) (node (lf 12416639127) (lf 14094180434) (lf 12416639127) (lf 12416639127)) (node (lf 51133398278219) (lf 13153894420) (lf 51133398278219) (lf 51133398278219)) (lf 3457297)) (node (node (lf 8043618172539944263818) (lf 9298275992726942973982) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 9002758780282980319240) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 7231862351899992031258) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 1026919682631049348) (lf 738678858701897736) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039078920) (lf 9002758782482003574796) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139654084772046) (lf 111061815083046) (lf 139654084772046) (lf 139654084772046)) (lf 5756068777307456864272))) (node (node (node (lf 86321394720901) (lf 7379508360984463310872) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105872015) (lf 945844442769276954) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158341) (lf 115458251046926) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672658288700)) (node (node (lf 47832447000599) (lf 8043708243428550230044) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 7748263089678137262088) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356819) (lf 6051225692985136201750) (lf 138003676356819) (lf 138003676356819)) (lf 3277083)) (node (node (lf 121508719730829) (lf 8043744281021662281772) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 9076707886164538376200) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 107762474844186) (lf 1810593) (lf 1810593)) (lf 3391829)) (node (node (lf 10920724719606218145800) (lf 1157515273583230988) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459003467) (lf 9002956940865608237068) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846315731) (lf 9224254835848416624682) (lf 16846315731) (lf 16846315731)) (lf 7379400270195359711248))))) (node (node (node (node (node (lf 1204363) (lf 9371648630159615164432) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 945844441829752844) (lf 11342766245) (lf 11342766245)) (node (lf 981897982156300426) (lf 137448349712396) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727597867061) (lf 9002956957358282653738) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6346382602072256233604) (lf 7600959361861928157208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 1098966830100152346) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 135249460641806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153060609606779068)) (node (node (lf 10256777031044749778950) (lf 9298140883638609985564) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639145) (lf 639585915219591176) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 9002704744784033169430) (lf 138003407790235) (lf 138003407790235)) (lf 3440925)) (node (node (lf 34636696870935) (lf 7822338317239982850094) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 9224317867551502254088) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 111061009776666) (lf 1712289) (lf 1712289)) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 7822194185559232315408) (lf 13745036271623) (lf 13745036271623)) (node (lf 102815948431499) (lf 909815644944941070) (lf 102815948431499) (lf 102815948431499)) (node (lf 8117504253868195217548) (lf 7231799294908138962958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298276040563618382004) (lf 9224317900536851087428) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96216999387275) (lf 6641539521041959993372) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686353) (lf 909818394999078950) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 945840589646282772) (lf 65426781003799) (lf 65426781003799)) (lf 2105597)) (node (node (lf 31337759301641) (lf 6863008537417445982238) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399583387) (lf 909801896485748744) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 7453250300183650320406) (lf 14832853197) (lf 14832853197)) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 8043735281518988918842) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105521) (lf 945832893064839180) (lf 2105521) (lf 2105521)) (node (lf 16711983273) (lf 7453367401470543560740) (lf 16711983273) (lf 16711983273)) (lf 3277173))) (node (node (node (lf 110512261243017) (lf 9371846788543219826704) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068316686594672459788) (lf 111061479538708) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465229) (lf 7453223274187839537166) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 9224480033421971603530) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 82209907429036952849055752) (lf 7527046286976412385308) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 13154656324) (lf 12416622757) (lf 12416622757)) (node (lf 8120901657) (lf 1098969576328445972) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 1270064574955225115) (lf 9298059819944828796958) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107757) (lf 7748326140072920563720) (lf 8389107757) (lf 8389107757)) (node (lf 8523604047) (lf 9224281846451064619030) (lf 8523604047) (lf 8523604047)) (lf 3408193)) (node (node (lf 160532187676709) (lf 88520216551438) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026937276696404100) (lf 7231817308207136849932) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15772246187) (lf 137449960325156) (lf 15772246187) (lf 15772246187)) (lf 3342715))) (node (node (node (lf 1155085) (lf 7379409281792660979736) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 17248206870) (lf 34637770711055) (lf 34637770711055)) (node (lf 1522266157846528083) (lf 7453367389375915655182) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204713140459)) (node (node (lf 46732801187861) (lf 7600896313666168111132) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292311) (lf 16375881844) (lf 12819292311) (lf 12819292311)) (node (lf 67626341195803) (lf 1098989367538040852) (lf 67626341195803) (lf 67626341195803)) (lf 3293461)) (node (node (lf 33537051025429) (lf 7379535391378320605224) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 9002776794681489833992) (lf 4228243487) (lf 4228243487)) (node (lf 729169) (lf 9224110711864247484442) (lf 729169) (lf 729169)) (lf 3244363)) (node (node (lf 3691372583) (lf 945844441561317384) (lf 3691372583) (lf 3691372583)) (node (lf 1712329) (lf 9224137725765430362124) (lf 1712329) (lf 1712329)) (node (lf 1657395039200477232) (lf 9002956955159259398182) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6862873421732043227152)))) (node (node (node (node (lf 13221568645) (lf 6862900443329807499280) (lf 13221568645) (lf 13221568645)) (node (lf 11879653541) (lf 1098966829160628236) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 738668406630416398) (lf 1679437) (lf 1679437)) (node (lf 1675407238955171892) (lf 137450362978346) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7527046286980775231620) (lf 9298059816646293913624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 765702107411333156) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206611) (lf 9224480000436622770190) (lf 134705007206611) (lf 134705007206611)) (lf 14093889002893577273406)) (node (node (lf 118209782161559) (lf 7379454321087469649950) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 6272532570977943535624) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 7453223278585886048278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408159)) (node (node (lf 52231030431771) (lf 8043618184630142189620) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 9076897037348888281096) (lf 1564857) (lf 1564857)) (node (lf 1990891) (lf 137449289236506) (lf 1990891) (lf 1990891)) (lf 3490145))) (node (node (node (lf 40134925950983) (lf 7527055287578597376016) (lf 40134925950983) (lf 40134925950983)) (node (lf 129205167055019) (lf 1098966829294845966) (lf 129205167055019) (lf 129205167055019)) (node (lf 1504253957957607438) (lf 9076473702282449567758) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 2023543) (lf 9076897070334237114436) (lf 2023543) (lf 2023543))) (node (node (lf 927828394321764490) (lf 7600770212876601507868) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12550856851) (lf 11141128230) (lf 12550856851) (lf 12550856851)) (node (lf 16577667287) (lf 765702099425329172) (lf 16577667287) (lf 16577667287)) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 7527109338470707314718) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550758555) (lf 6051207670890045292552) (lf 12550758555) (lf 12550758555)) (node (lf 16980353237) (lf 9076563778673043652630) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 270367) (lf 9298140900131284402234) (lf 270367) (lf 270367)) (node (lf 46734412161093) (lf 1125976880844013580) (lf 46734412161093) (lf 46734412161093)) (node (lf 16174882985) (lf 9076680879959936892964) (lf 16174882985) (lf 16174882985)) (lf 3375481))) (node (node (node (lf 900812294652502148) (lf 8043708236831480463376) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 95119232770189) (lf 141303619682324) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 9076536752677232869390) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710125068344) (lf 9076897078030818508882) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7674638256168252850316) (lf 6715398554930970476572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16443154597) (lf 945866983227408458) (lf 16443154597) (lf 16443154597)) (node (lf 14564384921) (lf 945849385739436052) (lf 14564384921) (lf 14564384921)) (lf 3178765)) (node (node (lf 102815008792731) (lf 8043708244528061857822) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 7453223270889304653832) (lf 12685107357) (lf 12685107357)) (node (lf 14967070927) (lf 9224317875248083648534) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 99517145063557) (lf 2105377) (lf 99517145063557) (lf 99517145063557)) (node (lf 1687752) (lf 9076491715581447454732) (lf 1687752) (lf 1687752)) (node (lf 17114734799) (lf 93469628776486) (lf 17114734799) (lf 17114734799)) (lf 3506557))) (node (node (node (lf 42334217805837) (lf 7379454317788934766616) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 765700457674129434) (lf 11879702695) (lf 11879702695)) (node (lf 120410953392339) (lf 9076680867865308987406) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501134042)) (node (node (lf 1243039680132513813) (lf 9150422815860589019164) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16577388695) (lf 17249026170) (lf 16577388695) (lf 16577388695)) (node (lf 67626072629275) (lf 1108000964973576212) (lf 67626072629275) (lf 67626072629275)) (lf 3408153)) (node (node (lf 85837127537679366701088780) (lf 7527055302971760164908) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325103) (lf 7748515291257270468616) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 91269800181786) (lf 1827033) (lf 1827033)) (lf 3539279)) (node (node (lf 100067236446375) (lf 1107974028146950152) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027399365) (lf 9076680866765797359628) (lf 14027399365) (lf 14027399365)) (node (lf 16577896691) (lf 137450094542886) (lf 16577896691) (lf 16577896691)) (lf 8043465042451602014224)))) (node (node (node (node (lf 882795696314450053) (lf 6346436645261274316816) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1400875) (lf 725162012908371982) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9529622542) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 7748542345840383574084) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603766799) (lf 8043708241229526974488) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702697) (lf 11007172644) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834406084) (lf 945838390622994452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783967)) (node (node (lf 963857191877664914) (lf 7527046288075924013086) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622809) (lf 78074452492296) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 7231871356900223533078) (lf 6241869901) (lf 6241869901)) (lf 3227941)) (node (node (lf 86441664369572614550798358) (lf 9371900851529957670964) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 7231763265011608305676) (lf 1548473) (lf 1548473)) (node (lf 1876133) (lf 7453232293481722200100) (lf 1876133) (lf 1876133)) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 7379535378184181071888) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578930204810) (lf 90170758299668) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14966972619) (lf 6272586617472006963214) (lf 14966972619) (lf 14966972619)) (node (lf 140204444672215) (lf 9002956974950468698186) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1187857) (lf 8855148809891132719132) (lf 1187857) (lf 1187857)) (node (lf 133053390700724) (lf 909820594022334506) (lf 133053390700724) (lf 133053390700724)) (node (lf 14430134423) (lf 11006148628) (lf 14430134423) (lf 14430134423)) (lf 3293443)) (node (node (lf 7969822190145161576584) (lf 8043618172535514284062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227824150619963546) (lf 7453160220494521352200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298154428528259072156) (lf 107762206408726) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3375405)) (node (node (lf 1319071) (lf 9371900864724097204300) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 7231799293808627335180) (lf 178126521434181) (lf 178126521434181)) (node (lf 131956697792680) (lf 9002920925262728740900) (lf 131956697792680) (lf 131956697792680)) (lf 3473785))) (node (node (node (lf 11476770955) (lf 6346382606463792283672) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 738678859641421846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948559) (lf 91268994875406) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 137455329034356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237139) (lf 7600842270470639566876) (lf 1237139) (lf 1237139)) (node (lf 65424633159703) (lf 1098989370558283850) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 1125993373518610452) (lf 14564270233) (lf 14564270233)) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 9150566932148176764958) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091061) (lf 7453232278088559411208) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 9076897045045469675542) (lf 17114587351) (lf 17114587351)) (lf 3227973)) (node (node (lf 1026919682631073957) (lf 88519813005320) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933166948361) (lf 7231871351402665394188) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114685615) (lf 9002893904764476096550) (lf 17114685615) (lf 17114685615)) (lf 3473791))) (node (node (node (lf 1207006484530167821) (lf 8043555118842196099096) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 105015105904783) (lf 882790198017556506) (lf 105015105904783) (lf 105015105904783)) (node (lf 1089990970954113170) (lf 9002920913168100835342) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9372076526007534436538)) (node (node (lf 47830836387863) (lf 7822338307344378200092) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 6124949611188743929864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 16778215444) (lf 138003542139083) (lf 138003542139083)) (lf 3522841)) (node (node (lf 103914386186381) (lf 9298077842039919706156) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292319) (lf 7748542312855034740744) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 93468823470106) (lf 1810649) (lf 1810649)) (lf 3277139)) (node (node (lf 1384489) (lf 725162012774154252) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 9076707888363561631756) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846348531) (lf 7748515309948968140842) (lf 16846348531) (lf 16846348531)) (lf 6420169578360718196752)))) (node (node (node (node (lf 1543626759) (lf 6420241635954756255760) (lf 1543626759) (lf 1543626759)) (node (lf 163831125213227) (lf 765700456868823054) (lf 163831125213227) (lf 163831125213227)) (node (lf 121509793849541) (lf 5682272792713718054926) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664330421) (lf 9224281871739832057924) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43433863667727) (lf 9371927857734559154200) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 1157562554194542628) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 738675003700232212) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1056893)) (node (node (lf 1253401) (lf 6862999530218191224862) (lf 1253401) (lf 1253401)) (node (lf 67623924883483) (lf 675614712372822024) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241820701) (lf 9002758787979561713686) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 122606218076311) (lf 8043681238323460374586) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515697) (lf 9076437672385918910476) (lf 1515697) (lf 1515697)) (node (lf 974887) (lf 7453250307880231714852) (lf 974887) (lf 974887)) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 7896107262643771342864) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941055131661) (lf 93469293232148) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197967) (lf 84671925010446) (lf 13893197967) (lf 13893197967)) (node (lf 140204310421687) (lf 135253487173706) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 82208726765350394861289480) (lf 6346436651858344083484) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1482805) (lf 1107978977626996778) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 882796790993436692) (lf 5973401673) (lf 5973401673)) (lf 3416479)) (node (node (lf 50029859676187) (lf 9371783745845017919518) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074925) (lf 9224047651573859532808) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 7748542320551616135190) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 1351717) (lf 8855419056655101018196) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 9002686724887965515788) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925323) (lf 9002956954059747770404) (lf 1925323) (lf 1925323)) (lf 3219847))) (node (node (node (lf 13624270987) (lf 7822122132363240767512) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 882794047717539862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948553) (lf 93468018163726) (lf 16174948553) (lf 16174948553)) (lf 68727731871803)) (node (node (lf 1728659) (lf 6863008536317934354460) (lf 1728659) (lf 1728659)) (node (lf 16577405111) (lf 17248698450) (lf 16577405111) (lf 16577405111)) (node (lf 51133398278171) (lf 1107993268392067092) (lf 51133398278171) (lf 51133398278171)) (lf 3490065)) (node (node (lf 8043618171440365453450) (lf 7527046293573482151976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 9076545756577952743432) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 7453223280784909303834) (lf 778333) (lf 778333)) (lf 3424585)) (node (node (lf 1368103) (lf 747686057956655112) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 9076545758776975998988) (lf 14027399365) (lf 14027399365)) (node (lf 139654084772014) (lf 9002920926362240368678) (lf 139654084772014) (lf 139654084772014)) (lf 5829855753602429288464))) (node (node (node (lf 95117487743109) (lf 7822230218754297856024) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 1157540563290570778) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 9002956941965119864846) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227422780)) (node (node (lf 30238650327047) (lf 7896161312436369653788) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825541145) (lf 76974940848136) (lf 3825541145) (lf 3825541145)) (node (lf 122610245066907) (lf 6125012669280108625942) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 990895282853224602) (lf 7379508373079091216430) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325151) (lf 9224281838754483224584) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 9002893898167406329882) (lf 1777873) (lf 1777873)) (lf 3424597)) (node (node (lf 10920724719606218129416) (lf 747686058225090572) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 181425459019851) (lf 9076743917160580661260) (lf 181425459019851) (lf 181425459019851)) (node (lf 2056435) (lf 111062083518506) (lf 2056435) (lf 2056435)) (lf 7600761199080276983824))))))
set_option maxRecDepth 524288 in
private def p26727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193c38d86070389053e01283a3074e0204352828f12da085400185850af60ea41ce826101a625e44268f0d141a01a405c88fb145a06041398231029e02b2147c0250d4a16142c083a9074e0e8c14780d3109a00c479c428f8d521a944dd830103ee009404086a7137a1aac34d858107520e8c1ce8139112a16d426380310b262134168807d132623ec30387b081033cd400880811de20a3c04086a90d563cca147c0811e6a004477540819e6a019c0df86a50d521a9c4de86ab13721a6c04089b3089a05344bc81cd0b65091e35486a70b0215ec31286270be612620a6c28f068e091c2f48ea50e71020679a8067037e1a9435389bd0d5626e40408025008a21340da829308a2031c36c86bf0e7205344c981c912f20d1c123414d8d4a02040238895008a213435489bb0d4e26f4303814c81033cd400886a50d5226ec35389bd0b0215ec1d4839d0102180c3038605132626dc0e4815102fe126c02a819581be00220a8c58507520e9c048808f00a60342040cf350022019c0df86a90d4a26ec35389bd0b0a16041d483a70746054442680d100a6020447d808f0a460d240e4899305fa06540708f38832b06c439f40818b0a0e9c1d480d101263cd403381bf0d4a1a9c4de86ab13721a6c2c0857b07460e740408979051e0d1c4e789eb048e1cdc39d86c90d861c343e68139149a05fc3408895024204ec2af8a67032a06744a641519e6a00442bd83a9073a02dc0a881c90122022c02a817e82a31a942c083a90746264c79c814d8d521a944dd82fd0d4e26f41a18f35002206fc2bd83a9073a0b1407088fb02fe01540a686bf0e7a0b0a0a6c6a90d4a26ec17e86a7137a0d0c35589b9052606d434d87470716054400489a3029a0d844a642c58d521a944dd84c705fa1a9c4de83430d5626e42288293036a3cd403381bf0d3615cc1d48395058a1cf435f86d90dde1d1c061812d0716024c07881910356253272ec5c11cb93cd635285970d521aac2bd83a9073a060c47d8f350b693ce609c88949e6b1a9479a89930b0a0ea41d381c9039e084c4bc80d30ec2213279bc5970d561aa410385b49e6b1aa435289bb0d4e26f43038e7715d13cce0e985b49e630ed478a81c29e5f1aa435289bb0d4e26f41d1839d0c06181c3e5c2d113251c1638287cb0ddd1e76361879c80f301e40044f2d80160982795c3a7073a098402b82588ec3058c11d806901222832316c79f0ec1189e316858d0c4d3ca600880089e4f002c0044f25801a0022791c1bf05a13c8610981d89e3f02140044f1d81aa002278dc05900112b462778ad08f630d24291864f0d021ec43e4c7cb0f913c5e78b83b89e331aa435585b49e2f1d7438e81c69e2b1c6c789c7850eb51bde36386f69e23036c19b4f0f81b60022786cabd141a090c54c4f0b8af60ea41ce81829e130cbc15a46738b7a19ca783c5ff0666036c15e4e778b3617d473b4f0580b60582781c46d0eef00043bb87950d693c0619981569dff000401f86cb0d593bf638f86cb8f7a1b2a77dc4b707a53be606e8ef780b6002277ac2c1038d3bce274846a82a706e40bf815182a605440044ef18b2e0762777c1b902fd1e1e2b5868d1db61e1a3e9c6c90fa61a42776c1b9069e0db41d54eeb8b2e076a774c29504b9057602a800882b70574003815a9dcf17dc7564a39947228dc1d54ee58e8e0e2a3a2c74507153b8e2cf8cde9dc3082417b4edf8bf60aea76ec6c70f251e3e36087b28efb1f2c3be46c58d8a1e3c2b547458e8a3b6e3ea87d28df31be4375c7bf0dd53b660fa82149b8337042758dba9daf052c76ac7750df71eb437d4ed380ae0022768c595078d2a7e19682e50bfe0af24fec9fd13f60eaa54eca9d153e0eaa09bc1bb026e16041d5473f82ea0b1438387b50e7d3b3e2fb85909d9b0d4c14e83aa9d9716742124133837604ca51eca3b147a0eaa551caa115460eaa3b3c7670dd51cc637e87950e61290651f8a4107553b261fd8e759cea087a763c5950b213b162ff8590826f06ec09b41a3836e0dc40d14ec388d63b061fe8ebf8e5e1dd275ec5c50b213aee2e385909d7317042c84eb78f5a1b5a75ac5c708193ace2cb85909d6317fc7564eaf8b820cc411c4ead8b7a1642755c6930b7a1772348c69d0d213aa63e587049d4f1a8c2f3838b0f3a1e7c3a54ea58f961e62751c7750f831eb43e04ea180ae093c0434e9f8b36164274ec5fb0b211bb63ca86ec9d373a541104e9984ca088274bce790df53a060298e808d7b1af439a4e958e661ade00086b90d6d3a4e2de86a70d4a17fc338833103be1aac1d383950bba177c22282849d230ffc747ce7504413a360c2814b014a1be436ac7bf0da93a2e06c84b7023939ee27587739cf60ffa358c6b100011d9e3df87728e5f1eb43b346b38e5e070c35987168e3b1af438e4e898ea61dc2732c0011cca071a371c7bd0dc53a1e0b281488ef31e143bc4e858f2a1dda741c3e30b653a0600980089cff059407747158f7a1c52367c7bd0d9d39f61fe8e7b80021d9c73cc7ad0d6139de35486a7059e1892739ce73076939d6399876b8f0a1daa739c7630ea71ef43a94e718d521a9425a86429cdf014c06480b09cdb037c15e4e6b81ae0022734c1c51ccf0004732c7150f7a1ab203bc16500ed398e0058e6180a6002272fc7ad0e5d1c863df87209cbb1aac35282750bbd) (q (ReplayFast.packedGroup 6 0x1bb435a4f598d761db41fd4f57864a0aea7aac79d0bcd3d4e22e80d09ea30c6410f4201840207c27a7c26f03e101d605c80749e9b07dc0e14f4b85a607d23c9c7931e930ffc7a3c4a3085a0f4a7a2c4eb079e0f4421684a31e870ffc75f87928f6b13ac3da4f418d62000472f8715043e3cfe0e3879586321e5279ec3cf0eea3cee216872f07fd3ce600d86b69e6b1de438d4f33850207c2797c445079d0d6e1ad86888d6707d40f9826303ee1aca795c3d51e3b10b41e746b38d66087278cc47f0f593c5600c80b90d621b4403a4eeb8d6e1c6c3998eea9e170bac0fa4f058bfe035c17582bc9de31af4775c1c31dbb0874766c1f704c607c23a4c5f10e913ad611d81dc9d4b16f43d34e9f88fa11a24ddc6c50fb123ce16787bf8bfe0ccc3dec0db05751ed676087928f5b11a474483b88f4f17c474f46c980221b223d2c4db085a0ffa3cac2bf05751e4e275846c868f06cc1a3414d8d3e05323c8c0631375186e261861a8f0b1a7c479444d836211323a1c30d1d99193e350864e8c9b1a843264173836205ca0b8c1b102e105be0d8816e82eb06c40ba468d8d3a1a32347c69d0d1d02fe0da80be818306d406040c7836a031a061c1b5018504c60d98130825b06cc096412f836604ba33ec69f0cf919fe34f867e8e271e4438946bb8e861aea380c7430e011ba63a186e88dff1e1437f46e78f0a1b9a369c7850da51e0e3da87828eff1ed43bf475f8f6a1d7a3c6c7950f4d1bf63ca86fc8dcb1e5437246d18f5a1b42366c7bf0d991e2e3de87a48ad71e4c2b547898f1a15aa3a6c78b0ad51d2e3c4856a87171d341c546ad8e960e2a000c6ad00011aee35d8000832f06bc0cb4199835e0662062c1b50189066e0d7819a929b06f44a644218026108244ac1bb11291bc600a86f092130d3448447cb836a1f2a750c0111d41034e0de80d2819b06f406640d1837a0342067c1bd019d06060dc8180835706dc0d541a7836e069a09cc1bb027104d60dd81348d131a9c34446578d52195a0d2c1b7034906a60db81a88d331a9434c46878d4e1a1a342c6a70d091a0e353868292db06f44b6410f8376043a751c0651d691c963da87249d2f19e433a474f871615ac76e874e8ea30e2c3a8874e9cf311142f24e71833a02ba568c44507a529ee02980c90115299e06a819d1e09264e02d89928d73017435c49bd8b8a26f235ac6b50001293e13981f493d7017405a49cf80161b22357c6af000126f635386a50bfe26e21d4c3a90b0a0e9c068800b019d26ee281840c8f871e543e149b9866219c24dbc9b715a229fa4dbc4ed09d229ea4d9c4ef07fd26c63328ea308d91cd639a86650e861f1a4d1c65d0cb63a424c9c19d016921264178849013e204a418c989102a027c41849898132026c48e4979830a007c36bc0a5000239e436b461b8362038c17f81308c23184430d859092db118c15380d092b7116c29385888bcf1a8c2f3494d88c2033a49fc6a70622185c32b41838372060a484c2231dd123ee06f847691e70d2433f410f821e0c2444a4521836a01ac2908174919b06c41a2806902e922f60008e9702890d1e18184c70ad60d1c0964895899e04d2426c26104611ae6139823886031aac35483e30d7107fe18081fe905717e473844218842016404447d595d22a641608a4c8dbf1e4436f47cb8526114406147b3896e12623d8c5ef0f3f164c2c8479b896e045a147c00f051d1c2e3c8870a8ec317bc2c8475b8bea16423a4c5990b211d063a0890911e6050c45e47418e8224fc09f89b08e8f0eec2154741828204f44ad473f863e087a39ec6ab0d4a177239dc73b100e01bc415473b80d601b4466473987ca012a39bc0db02bd1c9e198850c8e1b11bc24c46f580ca0022378c59d078d1bbe02d8f1c8dc31e7c39346dd8be6188a364c0d502b91b1e3da86f08d8317d435486a70d81091e2c982468d871d241c546c18b26189235fc3a3073a0b4235cc5950b651a6e0d98131018e1bc43da86da8d031f543a046278f221bd22f4c05f0011157e35586a50502177a226c34902e90d1e37887b50f150b1636186dc85871f54386414f8d521a9425d8642826f163c31140818b36076a020c0811532010435486a7026e3cbc57485930bea189431182bf08f2053c0fb817f15920a3e1f883c482ff0ee40a8cf150389053e0408f2f15d2164c78c4137829e0104040857b07520e7409b80d700123cac02a817f02a104de4f586a5074e0e8c1ce839514ce04dc44a81211499053e02080810d4a0e9c1ce826112f2053c42687611e1623ea0a7c0810d4a0e741d3826112f23c3402085850752033c02e80090d4a3c2c47d8a0d149a059406d8a848083020435286ab0d5215ec1d483a7073a053c147826112f228344f5818311f601a44268041008616ea147c14f001627aa112c6c70dc1053e04086a90d4a26ec35389bd0d3616041d483a3073a00940a78139112a131c1818225109a01f447d8a4d0f62038430187ca844b1aa435289bb07520e8c0128581029e04e444a8303098e06cc0098067051e25b435389bd0d5626e41498451006626cc2d482c312f2020c47d8349044a264c123860701c2293a112c39d074e020412c86a50d5226ec34d83a305a2180c2fa864f0b221ecc11282290d8226244d1874906be0e2a161c69b029a17a4564879b076a1b043ad87b30d72) (ReplayFast.packedGroup 6 0xc0402086ab0d5216cc56483d50b6a07dc57487d5038a1c6c78983b7090629321cac39d072a3c440ae833690970ffc216904707a51d9618f82208abf3c4c1db43f780b639c21d4c9af027a241a1d3c5f51d7106a6030815381b60582020d05300822b520a7c4b708ed01061fb804102a6053c57741538082162c352858d0d4e19c4577414f842e0cd40d4404180820fdc02b90530b1616142bd814f1d9600441278153046d053e2c586ab0d4a177c1fb827b029e0ea40208005074e16342af87650575157e2bd839d04460cbc777808c87470b4415c414f874e0fdc72e858d0d521a941d1839502a6053c321855f05ee0adc3b2c5930d7d157e1fb804100ae39aa0a7c04107ee015c004903b0b1a0fdc02080570012036c352858b0d56128c1d385df04f6414c2bd839d1056053c4db8eef011202dc516858b0d561a942ef82630bba10b41ff87650ed21b5474280a308da007c531415380820fdc02b858b0d561a942ef8223011e054c00443a78b0a414c2bd83a687ef2af42c586a50d561774216858d0bbe098c8228aef0b261a942c586ab0bba10b42ef8263157a165c35385810af60e8c1ce859515922ba43ea84a1149a0b4424189951346265a1d3c595084901062c586a50d561774216858d0bbe098c02090450d4e19c419981a98d4a1a9c2c5858d0ce20c6433784db0d56177c13185dd085a414c2bd8573074e0e8c1ce83951d26142c4de8a711546157c0d48a211d1a2972020c5970081060609f891680830e741d3826107ee15ec2b990530082143c0c085850852162c35586a50bbe28345428aef09de25d447c8f0d00d209ec067884a808301041fbc59520bd01062cb906115de414c2c2857b085201042c586ab0d4a177c13185dd085a16544bb865b13462b2455e83f71cba1d8c55887530b3e0ee4575847d209925de82985850af610a41ce83a704c2162c35389771e1a418e030832f046d41862c98ae8a0bf2b2420a8a0ca0bb0bac08a4a7b801629ea82dc4eb08d541663c7874ca0af0f541db505588fa0eda73ace7507f91e5e14984510f2e179a37cc185003e052c37c810a9d1b007c7464927926a249c07e8864a0a7162c81b505180ca08da827c259010d41364158adea097093c00881d8a09317dc25e5043801a410a823c4a308d9411635386a50cde19c426d83191d21410e10281d8a083007474a503f8582071281ec77b1f0d3a2e3a9872a94bb29741758e8a9ee73dcc1fd4153800a15ec1ce8152a07716042b980df01ae12f2788c39d072a3c4281cc753076d40de35586a50872177239ac735044140ce3bc8f13206540d623e8466a06711f41db90319fba119a817c4151e31074600281d1057540b602180d2a0571f243a54fbd9f7a1dd2814c061066a08e23e9c32f04711e5e3e987969d8313a4760502784861c540e15025840a07c2811c299019e273c0684389836a1e243a682c50d8e03141c48130819b000c06780cd0546013a810c5250a1d407e00a83c4a03b082c0f9501b86f606a2023c047062604e280cc4d109920f32512ca23144a162280bc01d00462cd280ac5fd0a0a037423a5013816a02bc808c29901a5403e399877908d9403608f804ea017129c23450099cbe3e6a803ce95043d401610381f2a0070344045420384060b6c0f94eb59d6a087a800c01f01213ffe35a86fd028d3ff60d380b49ff70d4c14a83aa9f9319dc33885291f9128265048a07075529fe53f8a7d07553fe62f8861f0ce93f9674a821c9f433f943ab872f07f610b47d083d2998f11f46634f578bfe0b2c7ab4ff78f1e193a7fac2d3056d3fce22b83ce9fe3007435d47458e8a1a3a7f7c2cf05713fb626d846a9fd700447304fe9879e3f9e1ea8f9e9fcb0ec41ea83d11f43128c7d04fe38b2e3ac27f0c59704260fb42db4fdf88d23f761ea8fdb89460f427ecc20703e13dee20783c89ee73dec3b64f1d87c63c721f8c3f11ee53e9625b8efb07a211547d24fd787fa3f563b1875307713f4e13182209f4b0f447d283e909f93cae00d80918d623e7c3978f2a811b0244001808c9fa317f423a8473095613f27e7c4331ef13f3633b866f06a21a227e5c1ed0b753f261ab86889f8f174c2dd430b8616195a7e2c4331f870f9c1e74fc181be0aea7c8c3cf1f220f427dfc7171f7b397c10f4fbb8bfa0f9c1f484fd1f4a11d4259848f0b113ee62ca83e307893ede26d847508f23ed67b383b89f67007c35d4fb18e663ebe789876b076a3cae79583fa9f5b16f47634fab8b2a3ea62fe8eac8c5b18b43c444fd89e613f42c44fa781be11d27d2c5fd08ed3e8e10581f09f4311a43ba87710e5e1d4c1fd8f2b07613b06760846c9f3f3d9c1da4f9d8b7a3e127cdc01b0d610b8610582e103e53e6600d86b49f2f098c7854f9587fe3afc23547498b7a1d227c9c26f041207c27c8c44109793e3e00f8f409f1b00646134f8b82b206e40bc85889f13195c2dd4f87890211a27c2c5f10f3d3d0e2758f429f073afc1ff4f8185d607ca7bfc6570b693df63bb84689ef71af410e4f7987be0f3a7bbc3e3079d3dd60fc81c29ee7003c7684f7188520f02389c71307153dbe1f183d09edb16dc2d983151ed7133432b4f698b7a17fc7634f678ea600027b2c31905a60af27b1c4db07f93d86132821c9ebf07dc0f941d5840a07527aec0190d753d6e090801b0212))) (q (q (ReplayFast.packedGroup 6 0x42c285cc96b216a26440de81bb00a226d400b8a03000a06dc08b870d1112120c07390b7941e0b3c43e470d8b0615f438650b5837606dc4338005000606e40ac888d027e27e24b5c991037a06ec02889d3136a005c0028583036e15f407180e1024227dc08b90b500621ece3d9896aa16b160c0de857d107a20cc16784a092cb06f40dd8965110200c441a50b3936a280c0028583036e15f40dd82d3022a27dc16b8121142217ec15c82cf216312845078483111126464ff8005074206dc1cd81bb13ea2644169811513ee0b5c50885fb0572073c16885930f62194477ec6450b9317242d9499183ee000c0de81b7037626443f488671dfa42be1318097015a27ca77ec9b514060e841cd83a507263bf44e9800d13fa42bc0f580230b3e27dc1e884bb142142be391871f1e261c541db80e703893bf600e803f1dfa07aa4c8c1f7136a280c0028583074206dc1cd857d074a0e4c0dd80e301c205444fe800d039e274c4c8812109321e6c4fb48dd804a26d450183a1037a06e41d281bb0ffa216c01380311182397413190ab05a607b410a89ff039e07ac4fa88dd0e4603942af50ab837606e442d81b71156001408a88e101ea27da72ec1b9036e22ac0de87fd000602b485788d2936b003c00989d307260e941d0839b002a27f472e81f703f226d44ff4e5d801e004c4e989f52156048472e50af812e27ca72ec005037606dc00989f7022a397417790ad8b3e2842855c00f0026274c00a800507420e940dd886f042a2bac4fb8eff80363bfa854c6cd0d5d26d62c185950b6e16e40f881f305da0c2c2fa89b4a14f00140908e5ca14b17fc1928670a1470c3418281f2a14313b4236509f86460eaa84ec1570a56060a12fc3ed079d096e12d839904bd426e14984510bcd426620884130e9915762ae81aaa12f13b423550958b1e07d40f982b9057a0dbc14b830d059a0eaa849c4d109920f4212ac4b307a5094e129825507554246234908f9d120eda13ec05304fa02b41bb81f4a113017c844508d87a617842f185bd1381422e2df9089887e1022178c2f103e9421e374875ca10b07cc1ba83050081420e2ce81daa1030c240f9507f879e0f4c83ec4cb097941ee0e781f0930b093c4c250798b2e160282fc59b0ec1261611a8237130a417a83bc47d159141d6127842aa0e715443358698a0e319cc33b85f10d11156e2ad906f86f21a62836c5c71ff63a8c835c3cf07a624562a68914a0d3156480d505f8022093c825905120be0772833c4e91f2941962758f94a05740ac33e506184c608d282fc34b052e0eaa82ec755076d414e2988182a0a3093c008904b061a0772826c7010ed9411e0068205206d411614081f4a07714b42c4503783b20d4c0ed5033897604627fdc0650811075600681d49fa311640684fbb812e00e27d2c121007d3c3602e82730b821ae678686b89f1709a415281f09ee7170411b4f47841a07c279bc5c10bc9245626589149e230ffc75f846c9ddb07c477682389e1b07c4776c23506da3b6e183829c9d970ddc089855903553a4e02b82609d1b171c828429d853a0d341d54e7789060eda738c46b0dd21dea56fc1bd03762b7a72ec9ff15d627da577ca6d02ca28ea56fc00d15bd2bae0db81bb20b92ba60db81b9065e055a56fc20500912b560de81b715792b2655883b8957b09cc0564ab19d1211aa54cc60108e52a1613a81f494e315542c44a638d26190a52ec501081529362ff82ba945b0b3c15b4a218bfe0ae21acc0530192002c53d808906b23bba506c63b06152716264846f097927062ab89c0938702cc058855902260ddc02d81a693830de43208698918b009c03944d989b20c5c09c4821918a01ac0378820918b231403687fc937f0a9c06949bd89b204d24dbc5a90b2126d62e6859093471a1c2de89a19f0a1a224cbc4bb07a51c16382812c932b165c0eb46138c260d5c2c885bd0d0d261602b823506de08da4c1c5270a5a11d24bdc5bf00b2108c20440a5803e1b5437580a51e8e042a105c20b05c607ca020c0411ff525de0208fba92eb01047d2495b80823e2a48cc0411fa113f602084fc922b01044ad474380821d0a47cc0411dd916260208588875701041d548c786aa036c777482b9ece0eda3eac3a912b11eb609f88f08f0f16fc2c8473d9306261432d89808dbb3cd42354403880616420a8c151076d010602085bf206d1b0610281f28d7f10a4355c01308491aa62a5836b0f0d1a9e23e87ac8d4b152c1b5874e8b0b17f475e45818bee3af22bdcedb0d1d15ce47c894b027a26821cec0dd0a0a05620c0c181118d0e56451891902822452180c099012e3dca123c0c9009505362e28335046d01060a68aef00823ac20a6c247073a39dc0df8ad515be13a42bd86590ae614241808ac90b0a109435586a70d4a1604574849708fa26d44e289c3137e1054208905f0cba053400889a712f6093c1ca439d95aa2b7c274857b0cb215cc28483011592010435586a90b6a07dc353858115320e7438d81c5057e1b04574849708fa270c30389c0873b2b5435486ab008216cc1808ac909d20f543538f130ed640cc1db83ff15d211e421686230b1e1cf2123c3011592010435586a90b660f542da81f70d4e20ac575859f15623cdc54c8247057e071438d8f13076e11e436e86be848f0c04123882b15d6167c5588f371532) (ReplayFast.packedGroup 6 0x6e442d81b710ce02f409f888d027604f444180e50202000c0b7839b072615d40de857d0a1a0cdc2328687111e113438387090efe0b14242856704460234439840f051a3e7c04a80c282df06ec0db8867037a02b443c8097142904061d0839b0afa06ec301847d05a2292443e85010c121a1444740e5837622340db88670372216c2ba857d0a1e196433586691122223c2a5836b089a15ec38140bd837606e442d8029136a001400181b7146a0564072851f017903960dd81b710ce290c44483b70e1a1d4c08b888b1466040400040bd836e06e400280030e3e00a451a8159017a141400883a1073615f40dd80e50c060b44342887d0c12223a072c029037606e442d816f0e120b14383877f0e060b0c05e8465146a06dc4338005000612142b0856701ca06641c280c281cb06dc0dc81590a06291c26d81bb10ce025404c8772817b000c00281b9036e1c7c0148a3502ae05640dd886710b626d452185830aea06f42be8a490932222428f847d02de1c2c3e780ff0a12039405e8097013228fc43c88870446100404640ff8cb219a444780f9869219f205ec029037606e442d89b50e3e160c2be84991112147c0b78ea91492290c23d8003000a06dc51a81570632056426d88671392002c4eb81ad0a0e294c0728097017a1cd42a5874a81cb06dc0018029037a285405fc43f015d00a638f89b5017e06ec0db88670372216c0058011000a000c0de80e501f2055c441813d13b629ac07f8029003a006c04a886f14da295450c88dd022903e600180050022002c07281bb036e219c0dc885b01f20564446813f13b629ac07f8005003a006c5368aeb14a903fe3d9800101ce40e207cc0e5037606dc43381b910b6160c2be81fd01f20afc073888909321c34238888b01fe21bc41581010052276207fc1bb036e219c1d081bd074a07dc10a82b903da02b443c809713aa3bfc50b40f986320e841cd83a5037621f416885f5055203e452b89d901fe07dc76c81c50b26098c38b85911cbe08bc1108a5a81ff06ec43781f903e6296207cc1bb110206dc43380ff00021b2c38a80f903ee1ecc0f98a8d05ae259454d47b380021c540de81b91f3e071c20786d98476023207cc03f038a2772072c9e31522039407c81fd14be006c00086cb007e07dc0fc8aa503e60b4c7ed8f5a83fb06ec0dc885b036e045c08a870d1112039c154887c81f306ec0db88670372216c0ab8883027a29d2072c1bb036e219c0dc885b02b2223409f8a74817f1c7c0058011136a00140db81bb017e278c090803114be045c57589e30242297c2c183a1037215f41d282151182038c3d940bf8006001438f80110016243c46980f901ca0014018871f0016276405f802115d6277a05fc03105220bfc05f86db0e4a07940fe40f98e3e000c00280110016243c47080e101c60edc3ae871d038e0d144698291006226d42c181b70afa039407980f9003e03ec4a08921125202fc4a184a10c3e0aa436c870d0c06251c49687c9128a148c32f867c92cb0e841cd85fb05720b442c986510b71238600180050e3e004400588d30062243c0db81b9115625944708aeb05de277c4b3c59f13dd25964ec80f301cb06f40dc86bb00023e7c3ae8715081e0edc04680e50476071a470c1b9036e22ac0dd811511c203d44ec48d3921e0e840db81b9074a06ec85890b71156230410a88d303da045447080f513b2009c00049638bea0ae2469c1b9036e22ac0de80ad11a6025c4ea812115d6285a487c3a1037a06dc0dc83a503762774090803114ae045448788ab118208540f680ad12ca234a487c1bb036e27740908a57022a00c41d081bd074a03844878963124208540f680ad12fe259604b8a1a921f06ec0db8115074206e41d28aeb055208540ab8967121e04f4535471f936a0e840de81b703720e6c1d2839314063d7c38f8811115642d448789f501c242c449081cf13f923760f680ac8e3f00147af871f01e627dc0dc81bd11ba1ff4575896491bb06dc38f8003037a02544f98835888a02ba38fcf5f136a280c1d081bd03720e6c1d2839313ea1c7c82e87fd11ba42d44e9800d214e000238fc9f51ebe06f40dc871f0ffa20dc4c880e1106a0aa4419471f93ea3d7c4da8a0307420e6c1d2839312d642d472e89ff12ca42ac46e82d313a607ac006871f214f42dc4fe4e5d9ebe42d44fa89b514060e840de839b074a0e4c0dd90a713a62b7c02889fd216239740f690aaa14f077c4fa90a71ebd42de3a98715076e03940e250b5837a06ec0fb803100a2274a7afc1b903763d7c42d50b3885a02ba82ec005000606dc0dc8319027a055c4fc4f5f92ca26440dd8881216a00142ba8aeb05da0f444e281bd037625944c888810fd206dc433896b10f207b402889b5140622244fa848301ce42dc00b499192ca00140db81bb05a604544fb80f91ebe264207cc1b7037603fc07c8866932300140dd81b705a604544fb899112ca26d450190b3040a073c4e989f5024200fc43e86cd01ce4172859c005037606dc169811513ee26d450183a107360e941c989fd13ea42c443390b50206222c386888901ce39a2858c0e301c20542857cf390e3526460db81bb121e03d4437496592ca27d24b5c003037a06dc8574965837a06ec4c8805113a627fc4da8a030b060e842be8393002e42cc4b2896b0b2e42e417b85b90ca2)) (q (ReplayFast.packedGroup 6 0x1dbc3d186911d4e240c2e788fd0a92026421740fd8cf203f4339831b81822bb2162c1bd07360e940dd80510096084c79640fd8cf2160c2ba83a1072603f434c86570b7a17c433a40fd836e06e445a8631018206ec31c863711ca046c07a869314d103062ba81b703720e4c0dd865901821a6416286390c6e046c18d84a90c6203f409e89010712239207ec1b70376046c495895301fa2992254c1b70376046c49b89a913360e260818a64863719642ba83930d3218bc2be839b0d0e06dc0d681bb09c213b4273831b063a151434f873d027e0e24493893509821d343c184a88e7b06dc0dd811b037222a446f80f514c90c6e0db81b90e790b16060857d0736196434381b703720b1418d873d8286050432f88ba863719642ba83930d3218bc0de81b90cf60c6c1c4813f0ff6114422488ed0b9e239a18dc31b06391a060de81b7101e0a4c49c467b836e06e449d813f11dd15160db81b90f590e260de81b7101e114422489390b9e24c218ec1b7037206ec42c813f10c90c6e27384e1035a0e2216cc7cb02ca04b2162c6590aea0e4c06086990c5e15f41cd8687036e06e4162831b063a19ec16c8905027a255a16cc6310c5e06f40d681b90d420c0c263864d0f5e1edc3dd86810f3a1d4439e83890f1204f42a485450312201447e890105b20a242ed8641119d1e260de81b7102a426c14489550ba2247239ec1bd036e1a4409e8815213611244aa85cf129d1a460de81b9100a426c22489030b9e23f233dc31f0afa0e6c32c8687036e06e432d89070cf62b9c55d86618b821ec232dc13d0a462562318c1b7037206ec435813d10c10e263508303098e416432642c5837a06dc0d681b9037624dc41c89af11d622144d6869f0a460c0c263864d0f6e1ee43ce909b1356173c4d2854908921b12060c57d0736196434381bd036e06b40dc81bb0e821a74330865b126e20e44d788eb110a152c291863105260a4414489ab12d21cf42d685af0ba626b44cf89a5098e00cc22780990f120e241628165018118c60dc88eb0afa0e6c32c8687135e148c1a481b7126e152c1b581bb110a06f441c869d035a1f543a887db0d2221f44d58631135a16ac4cf844f098a1d3a43ec1ad0ea21e8c0de909b10711f560db89370a9606ec44281bd10721a740d682ff060625a44d685ad135611442d885e7133e1e8426286c48d5b031416286ac8cc306dc0dc86610cba1f5232dc1b70372196c3d6c7ad127921e62cb82d08b4f1a4c2de82ed0bf619140f985a70b2121ce18282f690df039c1dc486789b6103242dc3a5073606e40de904e908f0f3c1e983d509464242421c843197211fc6d648458b2616546b18dc309d63e54421c47d090232c2420c3ed1e8920fe06d8323057520f619082bb000e08da41bc243038520ce2e085e090233e7434c47e982261ece2ac81a68f3712fc2a0856a8eff171c7fd429f853e034a24ac493092a162239ac5c104f608e238fc3d108aa0f4a38bd0a109da3b5a388c40b08a61032355c08d010e149c355470f918a03aa386c3b70eb23a143424709859e17d4315470581b61c0e15d830505791b662e18fcc81030db40ee8edb01011a1623f846a8cd712d41e946698b7e1032310c6e50e3118262e2827b205115ee1f185950b6d159e06d8f00890b081c2db4471837a06e41cd85870afa0e94212808d08e2096223dc005011111c60de81b900220222226c47d211e40d221fc47f15910e062c3857d1d8e10aa161c1bd036e02ba0fec1bd036e09ec21f80b283f706f40db80be833728a42818a1882e307dc024416f81b62ba2093c4390811040613d80ac81ff06dc0dd80d90f3503960b8819705861c0a05ec5830aea161c2be8a2508fe28a2014c583037a06dc0dc857d037600144da871f002200a43fe87e9102202f407180e1107a20cc25086190c3e18843018843108a0c0c26383490a4603943868841027e05cc7fb870681cb06f40db881103761fa40dc87fd022e20fc07b8a5714be42c40fb85b8817b06f40db8029102206ec3f481b90ffa1c7c0058011136a001400183a107360e941c989d71392290c51c80bd02021c3407f883d1466147c2618115024e07f40728197146a152c0ab816f108d03960de81b7102206ec3f481b90ffa06b41c9813d106e05bc423854b0336006407287b305fe07ec1a0812d051b1b1c36141fd8e1e1c4475486c702ea0e1c096416f8c8241ca093c38107061c140ba4101837a06dc40881b90ffa0564420813f146903fe1d0871f07360e4c1d280111472002c4eb8003005226d452180ff03f228f40fb81f104c607ec0de81b7102206ec3f480f3024e001405e89c903721ff40d6870d107a147c35887b31cbe0d040e081750e160e2c0c88361142a086c55e8a3e81ff06f40db881103761fa407980fe817b06f40db881103761fa408b883f01ee28ca014c71f001600a44eb80bd0062009c1cd83a100220e941c98a39136a039452140ff87360e841d28393147203960de81b900023e7c38a840f0db2070a05ec71f136a00a400589d7000a06dc0dc81bb10b6219c05e813f111a03fc28f80e481ff290c0db81bb11120edc386875d022e1aec00d8a3281cb1c7c01489b5148602f409d81bb036e219c0dc885b027e04f444180e5111a0044080816f0cd203fc44787cf0e1611320b7c71f002200a44da8a430376) (ReplayFast.packedGroup 6 0x4c42d58681036e24e407c81bd101e16c44868031018e1b7c0964131836e06f440781b91152161c2be806700d61d1c49740f9836e06f44078451089e24e42d5892c804f03f40db81b9023622a428d81bd101e0c740d686c50e9615ac3e78ea90efa089437b8027127216b42d5890d125a0a4417f8496804f03f40db81b9023622a428d81bd101e0c74060839b0afa0a4c01386030d121e142a24027836e06f440781b911520e6c2be80f9127a1a2430a86171266247c17d8341092e009a097c68f1eaa1f5a08dc11b01820d843398aec823706f40dc80fd027e1fec0db811b11da17442e788d10166025c515411b837203f409f831d0182160c2ba83a1036e0e4c0dd812f0cf605d41ae88df023603d45348693051904be0de81b9027e1fec22882930d4614fc18e81ad098e04bc0dc839b0afa146447886870cce06e41cd857d0a32145447888e90c221a22097c6c5025b1e842f340fd836e06e407e8937025a26ac097836b06ce1d042e88980825f06e407e88eb036e24dc09689ab06c20ea41a485230376221409789ad098e0c0c09881bd107203040d681670e82152c34787d90fb61b143a88449051226942e9898082cf06f441c81b7126e06b42e885cf13022694144854908921d3a096c1bb01fa221409789ad098e0c0c09881b911d606f441c81b7126e06b41cd857d074a0a4c228818707521a1c34485f102d204b41a0834502ce05ac4c789710d361874018896903923af412c4169836e24dc0dc836b06361d02096c18b08a20a4c3a7838b02d205b436f86270f960614096418b8526062a0c3c293098e0c0c1a481870317063c0c6818907161b7c31382d8830f0d2429184510526131c181874f0ad6062c0c382250f9605941a3412f826203f40dd8885037223ac0de8839036e24dc0608583074206b41cd857d070604bc17f82f905f625a44cd898f0b5a05d44d5874108a2152c19d86890cae16c41d4862f133e148c26286a8867706ec44281b911d606dc49b81ad0c06186430b89a70752147c261902a826303f40db8937018206e41cd857d0d3a1a7c4e887410752199c4d0412f81fa0d941c1812f037622140dc88eb037a20e40db8937018206b41cd857d07163b9431387c9067625a4018861b134e04c434483a90a461e1219dc0fd06ca0e0c097833a86cb06dc49b81b906d60d943a0817513350e0e0dc80fd11d606dc49b839b0afa0d041a4898f0ae60ea219dc1bb110a06e447581bd107206b41c5833b0b62267a19dc6270dbe131424b41318c0618541d485230cf904be0de883905220a4c4b485ad135503f606081bd036e06b40dc863101fa04f419d8815025e15842b485650986130426284c712a2254c4a2895702620d743a0838307121d441488293122216bc4aa4389836e0bfc2d889108707160c1d081b70fb61f44346862f0cae180c30a848686bb160c2ba83a1072618dc146c8110cad04c60db81b906ba0d8c49581750e8104be0db80fd027a06f440a833b0c6203041d081ad03720e6c097891100620a4417f83830e820e244aa86a308a20a341ae892b02ea255c098869b018e038436d89250f1e1c9432781ff0c063c8a098c2ff052200c40db81b907360e94033806902ca0e5409882610de606fc37081fe851b0bfc148803107160a3436f83ba871306f40db8815035a173c2e8894f01662474224898906be271c35643838c620bfc0de81b7027a20541488031067606b434e8363051a1d441c581650fb61b7c06385630d1d04be0db80fd027a06f440a8631018206b40dc839b0afa0e24097838305f20c0c17d892b12ae24942d6895508a205d43a084a90c5e18ec4a985430d1a1f64362865b0ae7185c34444a9836e04f40de88150676160c49f830b0cb62564301867d09521f320bac5830aea0e4c31c8811061504be07e813d071206dc31881b902ea0e141af835d06c62474495874103da17444aa85730bae1a4432d812f0c3e2512348c57507261a6431fc5ff0ce9187e31f89b68ae70e6c2be86870a8f0c6c34445218b8a19d2097c1bd036e20542ed894f025e1bcc254c79d213504be0de81b7102a113c01983a1035a0e4c24b812f044a03c43cd82f70c82254a0bac0fd027a0e240de81b7102a03040d681b9073615f40ba8289052624744aa85cd0b5e174c2e88945129e1d04838844f0a8e1a1c347865b1375121e33e895882eb03f409e81b702ea249431881bd102a06b41c4833b0d861b1c1c586df092e1c2c3a887810fa20e6c2be84a90d12180c30f89510a3e009a0bac1ad01fa04f41c4833b0d861b1c31880e102ea04c2013c0e30262148424380271f3d12a607e813d018206dc32d878512b1125e019844f085f04c41ddc165018d0e260db86a30d4225542d6895682eb06dc07e813d073615f40ba869f134625620bac0fd036e04f431881bd102a009c35d875d00662514070833b0182160c0d681b90b0e15f41c5870b0a4215cc0ba895107660eec56684250b52170c2c88f850bfa125a0bac521037a06dc2c3857d0a3e23340ba80671e2a10a450a80bf80be02fa146c03105220a3409840fd837203f448383618afa0e6c4d1431b8aea0e4c33387b1102103f60db81b9116a0d840de88050c6219e419e80fd120a0c6c339838905120a4c46d85d112050e2633c867306061a7c0dc81bd100a06dc45a81ad0ea2)))) (q (q (ReplayFast.packedGroup 6 0x2c106900c8c2f1b8c16080ed02422c5a30acab1076d18163498644856f13ac1fe410385da181415b898d0346040c4914613841a013a308c3d10b4a0bb432346078b4a191a302c2ed01b60ae22f3c0df057112c61f484b107a11746292852d08150d3e1a785728b5b13ac1ff4573990e167c62b456b945e120c50a456986620cea2b2c23b20c1158e2928588869f0d3c6258563190a315c63e84b50ac22c5c00e81f900021c5481f8c168ac7131c62b8c7505b230b401186b51d0a11ac27484eb19121efc61f456187da0f422aec4b508e5152e2758e7c8a8f1db41fe454580461aea2a1c7591d0a11ac7b384e909d6008c685453d89d2310a29dc32f0f79127e1ea83ed02a207e4589449d893e15dc24e45158c1e1e3438c44ad82fe10f60fc8b1688470c641318238870b120c607435b884616221a7c51506b6163402c853b05723b7c1a7858d0d260e1463e434f85d2016429d834f087a31f21a7c0590b160cdc1cc834f050a108c21c84ad081a179434b850c8a77162c06f8a290951148e06f851f982a120c63f438580b20e121a7c399069a0d3c112c0590b161024112808c870b14041c284230db1145626384508a271024206840f09b62b22288c43904bd131e23e847f1831130e35d877b212d12b621c866a887b01642c6858b0a061e443888477087a3b2c25683dc892f136c24b44c18b1612a621c840908b341ac20644518872211a1adc45906b6114224bc40f0815121e0778ef502c608ec047445185b201642c584511452285c21c84b5004610241e6840f1fcd0d6e1ad846508723a8c4bd84510aea05bc286435b8b1a162c1ad424b849609ac11a4459943a11421adc693066219c474686770a520d6a228c43920d9113e3bb846a88931a74352431d8b360c72217c36d213d0f7602a895a8103166c04043bb9dda07d2100c2690401091e00582468753166c38443958c0223ea0a7c0d9029d0e2e7869044871315344e243858b8629721c1c05d15a90dfe06b8aea86ef017455e43738bee298a1b5c2751e6d06a619781a886d301843e943038b8e0c0a16cc0d705b10d961bb87e886c7017439a436186fe15720b7c06102dd0d7e2668a0c86bb118c4df414d80c205321a4c0df15310c5e18b89bc868f0dcc839404789ae011a1a0c6011cd90cf62ce901e867718047e0433989b6128c23b431d8bea0b3c51682b90632001475a431b862604d2181c06508150bfe175830321460bfa181c2eb01ae0bfc15e834b05a10bfe06b82b885f7144c2b6851084df09bc0fa42d98bf60bbc15c42938bea18a2112c45901a23c9c06740c58ad6089406241698066113c0b4856a852312ec1e8428d9cfe07fe3718000839306dc0dd8005022d063e02c840a831b1a4c33b418b8bb619ca0c3c1bd037220a403588ca82eb29b40b6c59f151105ae0de81b7129e213c04b898a82cf17e425a8476804f06dc0dc815b004e2a0a0a0c5c308721032098c693097904be0de81bb0e7104b60de81bb0426012208dc05f03f503f62c986510b6503e613a81f08187098c0de81b7085a02cc06140c780a60b0a061c09b143103062de863e804f06f40db81b9018203f4013814302821fc406188b70526114406380f90e820d8c09740f9818e06e407e8027028606f40db81410fe2030c45b84510d4606b41cd857d01f2426c3d086c50a32145445d88b10d0e1a24333861081f306e40db81bb10a6130426388b306ba22e2063c1b901fa009c0a08143036e0e6c2be80c7067a0ce445d88a70d12187430940c7804e03f40a18141036e06e429e87410a7622bc2ed88a506be06ec429853911660d7445c8303037a1fc406188b708a20a4c0d68ea6818703f40138141028606dc0dc80c30a7a14ec3a085cf115d030e07e80270286050406380c3036e06e41b088bb067a146434f81bd0fe206ec42980c10b060e840d686c50e9a1f3c394875f0cfa180c07c88ab00660f741d6811b117216b432b805113e21a4c339411b8c0606dc0dc85830afa181425088b081f3180c0db81b906c222ec0de87f10376214c1d0839b0b5616bc45c88a10c0e00c414881ff1e46229a063c1b7037606e442984c5098e22ac2d588b88187009c0db80fd028605040dc836111760cf434f81bd0fe206ec42980c1035a158c224844f115e22ac2e785d30b561d0445288b906c60a241818744804f03f406081bd036e06b40dc839b0afa0c7408d88a9101e04b4013867b0606030c2b18451089224e449885cf0ba6268c3a0891b0a8a0da414483490e89030e07e831d004e19ec2638303025a06dc0dc811b1152146c0de880f018206b406187410a7a1b142b587d9044a1bdc063868f070a125c0b4892d006216bc48640c3825a03f418e80270cf6131c0db81b9023622a428d81ad02ce15ac37b82250d8a1ee418181bd101e03e4498816b0ba20d8448d864f0a8a0a2404d8605092e030c4998131125905ae0db811b025a03f418e80270cf6131c0dc88a90a3606b40b386c50f4224e434085e682d31bdc112842e82cf046c0db80fd0a7624c407cc5cf018f046c0db893901fa06e4454851b037a203c0608361213615143cc87c90f09009e09681b7023603f40dc80f9018e009c29c853d126a0d743a0412d836e046c06081b9073615f434e869f13a21d042a3893c818f06dc08d80fd063a130c2628933125a) (q (ReplayFast.packedGroup 6 0x13ac22745378902113a123c24706370c6c02645358582120c0768513a10e0ee226bc10f0091131e2418fb489830c7c80344ad85320eaa243c005000e0b04243444986f6069a1c2c0070b16144a186c4eb0eee119a128c2ed1509089663f82c11829043e099813509ae0132081c58d0b16094441e40cb810e022c29a8eee8107040c04190a3021e037c32d83ad0b1a11241cc835506a6089423c8473019612d425b835f0cae0c340fb85a9079e10b406f858d08f211d426d847309460d2c15f8341070a0b4c0e2871b0ed60ffc260430d8c2e0c340464225844a043a17fc54f204108961d6844906960d4c1aa839b0732428c06f865b057e16341a0861105fe18c416984a309660d7c11284ad1f8a1864068808c8983304c6148f5b162512b66078c211eb62c2a112c35b0449107679d83d2821f131c087418b9f5e1c6a087c10f0316015463a841d07a20f4c1ea842d076e1d5c39783ff18fa13ac61f441d821e062c02a8c75094614dc1db8c7d07aa3d1461f435f84be08340f881f306be184a0c5c41d021e428c79384c705a20e641aa835706a60d2c25683d107a61c7c1ea85a901a20edc0f886ab0eb2062c0af8e8518fa11ac63a84eb0a7912b62c6834b057a0d4c1aa8399098e3c9c251835f0a86186c20785a9011a3f441e7441da146001c00282d1095a158420e44ad800a001c851858d05fe0b4444a841d041a19ea21ec71b069f3c4c3bc817d9fbe0eda087d0a30b160164168839b0951020e04181028197037c2c68473095612cc23a858b09e2032c1cd83a105a1032e02c835b0b1210c4204408398ae167c04180df075a163432d8631096a321a041c2bf098e312c041834f087a0f42041c083098e312c00182bf0ac20fb40be81f7009a013c065830f021d10f61ea8151087a315a1a7c4a318fa0d3c25d8572869f30b4234877b0d76008c62b417d8946071438d87790981043e041805700b2000c0be82bf0b1a131c168838d06aa0d5c1a9834b050a0af40878215189612b4207808d01a20c341af871e821f16342c5856107da097c087842d1896013c0fb85a3038a177c38d864113821dac64386750b3e136c1ff8c54861b25b406883e70b75020e041817d0b1a0c3426382bf05a20e641aa83530cd6312a186c311060a191c2b94083894605f42c684c701060d3c168830d06220c1462b859f0a6e321c1db864507aa16ec2e783ce869f0d541a582bd1d96055a041c08302fa1634339838f072e0c4418282bd066e0d3c2b946738946131c0be858d05a20e641aa835306960af41af80090016085430dc5430a6e103c1db808d07aa186a335c0091f8a002c068808d081e12b62568c568a870ee429bc7591d0a13062348c7c893f16342c58329057a0dd411c40838982312c0be83ad057e16342c5849d098e18fc16883a1061a0c4418282bd06620cbc3418c570b3e321c25d84af09720bec2c5800900163f142c48083046a184c1e783d5093e0edc0a8854303f22c52041c083010a14da31fc32106a608da260c17d0cd616342c582d1060a0af4198832f0872117620684090a9a149c28642ad810e3d4c047417d800a001c15f84c7055a036c22e83d107a61c7c2b083d5083a0edc168875d073e1c7406884c104b2021c0be8eee898310b4003858b046e08ec0e3843918922114623445d81ae131c0028007057e312c22e839706aa0d4c20e8895011e18fc33d445d875a19cc003800510b61304168839f061a0c3c12c867b0cfa15b42b8842508b919f62b98007000a216c2578fc501a216240be80868cf700141f6804e8983001c2604673855a131c003858b046e08e411d835305a20c341888613079e0f541db88470eba31fc6248c150e3a3bd2337c1b9037a021a20ec35506a610741cc835506a6034404341ef85da07ba335c35306963a32224d0a305a106be0d784488c0b0b44198830506810d3e2c68604869b0dd4020418f8d263f22081c34f0206131c0c7834c82fb05f429a845d84b2400a21bc37d0c891076047845d010d09561b683aa831f131c2b5858b00b218dc12a835b031e102427884310b110d6e20e835a84ab10dc12a451f841a07ca1c2c3851899131e263851e86df0db41b7465b8b1a196a333c3eb07a1196e255909308e5193e206871114e10dbe1b781f48c7f103c0fb817e8c771a4c33746398eba0eda0d2c55303490c2618481348c6311cc31c84768c3f0dec0d54103869e040c30f834c8c270f2c7e3434d875a18442c680df05fe0ae416d834d0c2e260c2d4842508a60f3a1a6c3ad0c6e18ec2c680df05720b4c19d836d05b6184c12f834c8c270eb431b863b0c62000c2c680df05720b6c09a82d306760db41e58613069918ee1a483950c731494250463181be0024005858d05720b4c19d836d05b60d361a6857d0b0e18c231bc4ab07d20f4230fc059075a163406f82ff05720024169800b0c3e10744c186310692424c2504631894612cc25585890c4f285c4ea8f5b1429187e02c858b024d0d367e28f9301a20eac47c834d011918462c684b50c21186e4b685ba8c2f260c30b84248c330eb4207898302fe10940fb86178afe17ac22d8f8882070d3c63e8c8518960eb424e858d05fe30b42c68c170582185c3ae87590dd23a1407684690242128c25381030ac22c6a30bc2c1076e0f541e884a308d21dc4371861701da) (ReplayFast.packedGroup 6 0x15d42c19048909f036c68546298ca218a241ec5fb1d711e9e12781dc8f3b17bc32886428f33174c2db431784260fb418b867a8f0313bc1fe476f80420242379c005040e07cc15581da8d5b170c76246ab8bfe3af218bc3170b711a5e8239025040a410c0f981db052a0dd485183aa8d1f00740484681888a097a310cfd9040e076c84281d88c2f17143d345a98b82261229ac01b1f49047e2228281211a4112088c111023d12a62df84a8844b19e41d4408b844a022c3be452389762b42289c0210d010896045822501ae036c682422581ae022c370847f108e10b411288111a81089604582250dc1114606f8d3e870b11fc423842d1021089623f8450834f3a5474c418b9d120ed2088c44504f62b4408889ea82ff008435d417188fe1e82045c0df0b2e022c1c28dbc82ab09944bc4047808e0f4208fc1550f39022e04580230a260e1406f876f0f01022e1c280df1bca022c073c0db06c9022e0b885130c060e1404580e701be06fc1128c150a4605fc08f417182e2144c1c2808b01ce036c06f80f10d2e30f46b68d751102006c5a381a70d5610540c586a882e3144c1c2808b01ce036c06f81bf01e2001c35682c1090614d40bf85a90c2e2f640b8835916b116a630180df023d14d653e8c3d04e635b2243c2c1090605fa1acc12110fa3e62073c3850116039a08fc0831731039e06f883c8117047c073801f06b21ac437d8eb70d6e1ccc0c280df070a3814800841517f6022c11d87991ec23792045c40f000a001c045411f803e0d6400086e30d6e1c6c7d9875d01be0e1400285130a6a0b04241828d207e3ed41db80ed03ee103c1ea811f0242121c0278afc81cf007c1ac86b70e360e1428980e710b608ec77a878081cf144c00f835900021b8c35b871b01be0e1429a80e709060a347da868f17e514d600380df070a162c6718a490951144e06f884e86b30e14123c0df0de505c60648171081e0d642bb83ed048d069e0d380c90d6605c411d862082ff1054289417189060b04002853502fe047c0b84147824216a2047c243082a3ebc38d87330d39022e045808f016e058c05083f5028d220624182c10d6e00047328fb50e361b8c20780ef090e01bc3554707896a2b42343c4151f5d108e2418cce881b120c1f5c12101d909f63af8706834f0014064827d034e07b4026804907d60c220d3c0c9000e39bc0568443034d039e00f858b0d0e108c073840c90fb1b9407648658b26321242dc01f0d6a1bf40c2858b000e08dc11a831904c6052c4bc83f52001216618c88bc909f0e14361484588720f4a21ac443086a162241ece350f9631f241cc3d51e8920a62ac80ae8ff7111462847e9804614f23edc5290a151d4627587508f2713ac35d87518ef61db43c943858fb60e1406d8751108e10b43f487fb102313ac407cf830d091fee2228c3e8fd310b48328ca88fb7007c3ecc6bb0ea21e823ebc4b90f7311041e947b7888a31d2283c50708150e163dc838518ea1f5c3db435f8ac2164c1af4385870a11fc3e58c168fab11f43d147b98f721f543ebc47d0e211f563a8838588720e123e9c47f0f6d1f4623f87a28d031adc34047cf8c3a19c23e6c0231f69108e2c58007003e061435a8fb50dfa103c205840909b610b40a5842312f10ade27582b70ec61da43a98e8520620ec23e5c58b000e11623dec35f0ac11eee00f8f9e8f733ecc3d047b7888a211a3d9c4a315a1011656884450502411479989c3008a0f3a3d7c6fd029505561b1827b088a05544f547ad86ea0a1222cc11b08b11e8e35d87a18ef61d740be44978772125c2354365800e2b441409045088a0d9405a479d800e11141b18ad104f602d41b887b28f3700140038439095210242be858710b610aa3ccc01f1dd51e462518f028ccf12bc3334459a11210ec22c478981ae34da3c2c0d719251e0e06f8cda8f03037c67646e181be1b823bec0d719311dbe24186f3051a1ad40008fb517f61b9438a868e8ea311f423f87188e9f1204235474786e2069a0d1c58d0b16068a335c0d70cd51b6e06f86da8e8b036c652474181be036c6c24621881e29ea30ac5970c2906962ca8620834706940d183610ced1c262cb87088e53165c394473d8b2637aa39ac5931c151ca62c98dc28e4b164c6a847198b2633ca388c5931c791c2e23e905a8a27144c73f47098b2636da37bc59319cd10360c280070d6a22f437e8319028e08e426d840c8de7036c6c446e181ae352236fc2431cc91b6e06b80db1a051b6606f80d717751b1e2c985951c451b162c98d8a8d87164c72446b989060a32356cc150c2e330a355c0db01be2f22354c2431de90a36160828c8d3711fc34d46a588fe11f467946a388fe11f45d5469d9dba20da28cc7c90a3219fa34dc47d19a51a5e06d8ca68d23098c7a3440d881a098c21689788d0f162c0038687030a10b43588e65081a1bec11d84db046e0c640a5468f881e121a346c50708191a1e2c580071cca15944bc46818e663d8233ec4db0ce73a5c3074617800e185a335c0db1a01190606d8d7c8c43164c714461b8582399230cc5931bad185e1c182738b1609cc35c8a4e8c2b16546d5461388fa1852308c04b00920f540fb8f308b9f0b0424085a88b773cd481f45a981da188481f41ff8242006c160848303fe03b2123c0c9000a091a2b9c4831c91150e19882368a7b))) (q (q (ReplayFast.packedGroup 6 0xcdc287802688f706f40dc800708f505ae0de81b7106205aa46fd057009521be2ba81b7037215f40ac8157066a1422429c3a107360e941c9897e844f15d42be822700c2237a153c40f0b0e15f41d6898120ea262406b823b131e0a9c1c280df13ce2a545548a61215e3dd2153c385000a08ec0de81b7037206ec1bb82a701be279c54a8a491452298453e801b02423ecc0c2875d1cca21bc429498f800a26360de81bb07da012a4c5c1bd03763e7c00083d50e2a3d34028498993020eb42c3857d20ea26241cd83a504c126264c4898100ca3c7a4c4c3ad084b161c2be84248c7717dc31d4985866227c24c0c39b074a01ec12e497f94523c54504497b803200844ef41fb843e287a042c1bd0376012a03dc97b00f6021411d819503f525c601385830aea06dc1cd8587072625c20fdc1fb00120e145548a290a262ae20fdc3ad03f611c24bdc96d00f602142cb86f3001125c619b80db07b925b61cd83a504b125ae26d8319004d19b62ba81b7037215f428585090cda055a308c1bd03761842425c7790ed6212a4b4c5fb057125962fa8fee92b714b424d49598b2a16e2149c2cf0b360a4a341c4151fad14be341868909e614bc327426d84da07c2187c30f0bcd255e15180d292ab165c7904951899214bc2c4494f80aa01642874947864a29324a2c9c307a512b61ba84ac83c3078435b494386da0bda231c05500163c3a067c463019d250602b824f046102062fa82cf010124fe01086b6927b165c0ee435586aa414a49dc48f122909561828254927312047388e7e869b0c142a1834d1d5d040e2c580570c7e040a178c27f05e124de02e8111001124d62fa82ba9267167c723427981be18047ad8f9905a61b9415c82bf07d509ae13c826a925f24bc498c93109d613b470f49319c4e13bc70b492f9b0635ec2748d78925b17047c585de925724a46b38d6109d2357a494cdc109de13b46d94927802a420a454c8a91bd235b42778dda915322a427684e91ad522a64548d708c9f18047d345d18ba2193a293c5270802143a492c2cf0b36075a439c34110e60cea491c9211ba6375c2408cbe924324846638cc29243120c23f8de6923f12f426583ce923b093416582370b16163c0ee80050575179e30085e6854f018478740cf854e033a48dc32906621a62040c081057500fe36581f9216e00fa48ac5f308e924461ba829b0755243e2e68fd8921b1654773464f8992193a31dc5bd0c75241e29284c90a9a1622481c903078d241620a83fc92070f2448a847491fb153c2c448fb878e0f14264903a8b670f9c7f985b2884711f421148f989da1eba478c5930eb523be15f82350572098c476c2d303d523ae12185128fb708ec289473984be27522d4c0570b51150e2e285428497015c125468d801e1ce2283c0630a0d06d6031868c82d306d40b445598192014c5688445015e39bc2ac844884d709ac1d5438b8fb619c21c1c38307152336607800d160d133608d84cc9143136c3d744cd80be12a2139c38304e50d7e1af84cc8c43165c31044cd84be15841f6820d0aaa16e426684bc912b1aec4668e429123015c4c2480f9cce3dd23dbc05909511e6e00681da84e7017413944978ef61d7424b478788fe11f4673445980be1162283c5c30a0d1a362e1868c836711a407d86b6836306c40d980ea8efb17bc75c47458ef6428222ec5fb0f0d0e16232808b01b6035c003845d0e8a1df4407847f02e21edc08883850f351ede04586ab01b6363c4238d868efb1d143db808b0d56036c67b877d19ea32a427684a708da1dec7d98111182d21f67d987508f6f022c41e87448f373ecc63a474581b61e6c078808b000e11743a28ce510fa05c47d987b68e8b001c04580f101b611743a283850ea2228435d8fb300462ca460b804519891d1644a874510fa05c42228890912b022c75880db195222946c7485b89d21a12427c2630ec91e6e04580070f3622540ef884f01ae216c6a0484f8efa0fcc407479b8efa0eb40df879b101f21f4216884f0efa022c407489581162252407ceb1101d225606b88951a39213e06b8d40901f2044407884e91d3007c46248e7918a33a2472ced51d0d19ee2cf8c04814b06140524109803604840844317882a2f6a086c3170ac2084c086867a91c3007446048df8a16009a312c5ef0c4923767ee853491b706140a548d3882a0242468c023003e315a467c47d108d2286275841c908f228442348cd88fa1e82465c4151f41231627488c18d763c0c45dc76d1e9122e620a82431ce9107600d8f031f36128c20e417d88fa05f245bc01d0a7920e641c88aa916b3fc43bd48b38d7a1d42309c4ed0c25203e274880e915711f4847870a915313ac6f148a787aa40e2452c47f10fa2286274842d1f2922560028d1114ca1882314c0d71a35189632886290c4a14bc24c48919f66036c61d44c180461302447c2bf1cd1199621d83d28217007c0c2810b0d6918d631a86648cf319e433147af803e06143d786b4823f1114799811f0b5e0f3a446c0db01ae3422445c40f1e31042e376810a8f3716fc3cd48899e562c82325c64b0baa0f4a443c01f110b129c781469795be1a5a441c2750b820eea440c5ef0c5121f623f8846909f035c427485b887216fc25483d30b220e4c1d285750b06046c14284bd0c7a179222ec4390b7e12a41e9859108ba) (ReplayFast.packedGroup 6 0x6e40a081cb00620234207812f00a6161c2ba80bf0b0606dc06b83dd004e06ec08b84a3063203fc0cb8a6f1572287c0d3c4eb00423c0a0cbc19714321ed451441978042069a018c0d7115e0dfc01880c2825f035c457812f028206dc0dc80d7017e05641bf8031039606f40dd80ff0012045c25181d3032e27fc5548013011a103c0e641d3837a06e45028acf00260234561888b148d065e0de81b9032e0234207859f15c627bc544801d0a9507363da8a751e3228d20cbc9f9140e274c275801d1e0504be06b837f006222bc735800b018742b44ff4031818620d41bf803100062632072c1b70372074a018c0d70062277c457896680632ab4072803104c602fc0138319003a3a6a072c3a5072600c413181b70376035c08a82d3039a0e841cd8aa313c22a3c0fc801d03d61adc3914031836e050406b80c3039a072c05f83a1037a0e6c1d28393015a016c457803113362a8a018c1bd036e02cc21683a5074208540188a8d0b3e2a6a018c027063206e412180e50062277c4ed89d702ca087c46181e10e6500c60de81b9037607e457787f50062215a072c027063206f40db81b912c2242c45f881700d604fc7648a788187073405f8027063204bc06189d51436287c1bf8243143a410410f40c3825e07340a081cb017e03c41d081bd036e06b40dc839b074a0e4c0dd837f050a085406189cb1546278454781f9017220743f987e11012206440b851b068a04fc29f828704ce03940cb81290e25030e1d281cd074204bc1bf821507260a1412b80c30282072c05f8027063206f40dd8301151a277413280b910321f9401b83e310590c060de81b70372090c10f87330da618444ef8265103e244c461806b0601184612181bd037602e403a87e3102e103c01b83e3104104be09780c284af030c0e68141039606f41d28393156e289c549837f050a2a9c132884913ca04be007812e8187019c0e68141039602fc0138319037a161c2be83a50726109c1bf82850186095c04d842d1036184455b8aa713ca19b45494611882a184240dc1bd156a2a944f18a910cdb09944244611874a0e8410a81bd0c222a344ee8a8f04ca02e44174611874206f41cd83a50726184455189e103f202e440d461184863b2212bc3a5074208542be858700ce109c0e589d51436287450f8a271446090c0fc841512bd030e1d2839306fe0a142be85870282019c21381cd0396035c05f8027063206f40db81b904ae286c50f8a271446090c45c84150c22208c4b781811d92000c0ac80c284af06ec0db814101ae045c25183a507260dfc142857d0b0e019c21381cd0396026c07f83cb010a19b412b859315a615f42c18499158e2aec20a826515ba1a944c347f7944e2854511902f145107360db81b901ae02fc3fb815903991fde0a081cb01ae02fc01381b70376000c08a82a9127907360e68141817e009c1cd83930282018c19b85c30fee21e621c84048fef02fc0138393073605040318337036e06ec06b811500b20ac42e18380828302fc01381b701ae0e4c0dc839b02b2050419b40bf837a06dc43c80bf0fed209e35a86fd1d0d095e1d2839b04ae15f42c18499074206f40dc839315522a844ff8aa5147a2a3423f82431e3223240358826909302e4121881e8fef035c45789aa813706f40db81b90fee212404d896f00d2235204dc097013625224d5c1bb036e035c08a83a507260dfc14288790aea0e4c2df8439211a0f3c2f285a10d5a1a6243cc5750afa03fc285850910f21efa4d4c4db135121e61d0839b1f3a21e475849a987fa0ffc21687f692e72b642cf8aa680f706f40dc866f00f6022247ac40f1f3d20ee2e2839b074a09d411c8e93046520860de81b9104223d441d806912e5269e2ba857d00c21bd428749a5839602321dec3bd08e9268e0fc8e68933f0f8c76847f9837a06e405c81650ff125fe031815692db0f8c148466d800a000c2ba81b7037215f407f896d02b219b4756850892db3ac44184927800a000c2ba81b7037215f401381570a15235e20a84c6915f06dc0dd898e904b2b5c52384c715851fde0de81b7104a22bc3fb806f1016027c40f47f7837a06dc0dc87f7013e1fc2457c1b7037201b404c806b11452096412806b115d20960de81b9104a01bc3ff47db840e0bb40f944718aea06dc0dc857d1062142406d81d380b605620e5c96d07360e940e585971d6225fc12e41cb92da0e6c1d280df0c02072c12e847100220cec00481d311ad11c64b68471039b3f8c41841cb8c02037c4b681cb039a267a238c7db12da07cc154892708e126864f28121148d267e00488d791ae16424c7c2ef022926261998505004d235e2ba839b0afa0e942de825d129e25c2457c1b70372235c04b88ae8e5b1cb439081ea8fb71f6c4188eb10b2e25b2418c575073615f41c988308fb70e6c1d280db0fb609744b6823b0b0615d40de81b70372161c00880551cc202241ee8157143e262451347db81b625b411d85830aea06f40db81b90736161c1d287db154e2a8412e801100aa02244c783dc9337167c55f47db81b625b42c18575037a06dc0dc839b0b0e0e940dd825d08e2004402a808907ba1a3420784db0fb62adc4f083fd13233fc43b6447187360e9412e805508e1263e0ab8989881e136c18c8e74906b06f40db88349303016c056497f8aea15f428489709063)) (q (ReplayFast.packedGroup 6 0x8b60e582d30c02037c0618583074a280c5488a2315860b3c521863109463ecc7ad876d13c626a456f87ac844f0c6401384db032e037c0d780030aea15f44a789a703c2021404a813f06762b1c2ba857d129e0afc50580850c02037c26d80c30486071c38d876b120a3e3c513413f81862ad409f8a0083c30c640cb80df004e06bc00189a70aea15f44a784db01860e841cd83a50726143c02f81e114de280450f81c902ca29020f0c319004e136c0618a83063e284c51881c902ca294a0e9c5bf0811073621c877e8393007c0c28ffe835f0c6401381b70372065c06f81570aea15f428781a78b7e049a0cbc0270aea06dc0dc857d0a1a142406d897e82eb0e14504416d81e61ada0b5c42d0ee504fe55b8a1f082a04f67d98546826307dc492408581ba0212095c5990eb504a6121821c8203002c0808088810b06dc0dc8084822f01b44644101854e19ba03dc1bd03720044750807a812b06dc0dc809481ff1aa41218fbe818700a4532409580b6055a042c50300c60562038c3d50de100d606d8ef6806300c401a8844806f00a453a8a230f5e297a01ac5c51f0a15f41cd80350b1a1a2401485830aea0cc401880270ce2140409840358052160c2ba85810b0a12f2018c5c51f0a1aac2cb8575073615f40b78331004e142c3028568805f17fc19882bc805b0cc41a0402b86620d8a014c5750afa00c40b7802b005a00bc0108029006e0cc401a802713aa0b0c21d80ff0a1500a6016802f004200ac01483d50062000c02e808513a900de018816f0aea15f407f850d004e06dc0dd80d7022a0ac401b802907aa0214005803100e2171c1c0840a80e300a41ea8037005e097c2168085001e00b4010803102de01c450a8a29144628644088a2680e306dc01881bd020100de0dd81b701ae00bc08b84a3005a0084015803102de276c4ea82c3087603fc21689e51e86279a017c0d7036e06ec4c7802d005600bc4b38035806200a41ea808500060b142a1402f805a00ac01483d5005e07240428966805f128c018816f005e2a2457886bb0ef6428407f8ae2805f167c016c37f155900ae01481bd0376009401a802d005e00ac04a87e0806b0dfc018816f006e29b403880ff006901c601483a506fe0e840128071042a030c01b8a8d147604a40708e68825300a4061837f006205bc5368575036e15f40dd8863027e04f4438886d066203fc286407186fe00c40b78037004a00a40de81b91d4227fc5778095018500de01b803102de00a41ea829102d900de012802907aa035c0db81bb01fe0a4408b84a3006a02540618037006601c443140c3837a06e40dd87f30066215204ac1b70376035c08a80ff06fe00c40b78575074215f41d282150b2e1aac286802705623ae201bc0ff006a06dc0dd80d7022a045c251802907aa0a44012837f006205bc2ba83a1037a15f41d2803700e2202410a85970d561434013881505520ac44068ebb01c2291c2758a4880e304fc2cf8f0315c500de8548038806b00a4018816f0aea06f40db81b90afa06ec01a80370fba1f7c09f813d0fde1c9c3f3403da15200f2014c09501ae0dfc018816f036e06ec07f8117094601c40148a29143228747f8801d0ef63c0c85084db146201ce1988026805300a406b803100ba0734004407181ae22bc1bf803102de05d40188095003206ec0db80d7022e128c07f807114923c0c26d84ed004e0cc452940718052035c457837f0186025400c81b70376035c08a8117115e03fc018816f0aea06f40dc857d017205943f887dd0ffa0004094812b07961b2c36787ff007a01c403984470516103c3bf850b004e201448d82a90a2e201c3fc833f035d00a60188057037a06e4750809501ae0dfc4578009002600a45598a5115962a6c00e8196805300c402b81bb036e035c08b8067001200a41e582c30026128c07f81bd03723a8404a837f07420e6c1d2839302d6167c51e416b82d6167c552416b82d62a54546847f116a11a20b5c16b017a11fc00c8aa9032f00fc000416b876e1d743ac8e8508d23fc45544095812a065c0e4800b0026128c4eb89e301fe07844f3409581ae00c40de81b707360e940dd80ff022e128c0b581cd034e074c346800d012a249c1308e8c812b0dfc018816f0aea15f418c83310a1a02545548ac5140e00847cf840f082a0c0c5674095806205bc04a8a3503c229d204ac03102de0dfc0de81b9044e13b438b8f03012a00844028aef13fd089e5298acd03c311fc84841d386fe00c40b789db13ce25ec78184db09da261401341cd800606dc0dd80d7022a045c07f8031037a161c2be82c3015a0f2c014811b124e0ac4111822f104216441df8426834f06ec0db80d7022e128c07f81bd145227543468a15144602f4848416b837606dc06b8117094603fc018816f0aea06f42c3857d0dea0024285805d044e009c198822d034e021434683cb084e05ac3fb89f282d70e841cd83a50726026c0b58a09140a13a450941a78062035c004805d0dea06ec0db8117094603fc1bf816f13b6279c4ef89e5034e27520cbc0d71da600c20a0c479069104be2e08ec68147028c2b28070811306f40dc800b011102fe0de81b700ba0402018c14101ae0dfc4578973037a06e40a081cb0062023420785870aea02fc2c181b701ae0f740dd811709460dfc0978a6d01fe1ed4554412f837a) (ReplayFast.packedGroup 6 0x279c09680ba811306f40dd887500d21faa022c037008a022435886fb016602fc09e841501f604fc50a84c70c2e28ba09fc415018606dc0dc8185115a0594525413d8186291c5138165022f06140a2896b039103ee51580c3036e06e40c280f3115a3c540b289d7131628da079c1bd036e06e407988ad00d2204a079c1bd036e06e4037806d0fe102ee54a88531316279a059c045011202ec0e58abb15a61adc39986bb0eda00a40de81b70372105448283fb09b613ac0c0842d004e090c18c8a9715ba3a6c1ca859b059e0c7413184a303ba0b4c04d80b3001a189a05dc1cb011201142c1857d094202ec2c1857d094206f40dc8a4715ae20940b28483022e200205dc6bb0eda105448284db09d6193c52484c715c102b626d8904812b10547da4089837a06e40d780bf011228ac06180370f5e136c0394089808a00dc0de81b90632000438a822701e602fc04a80ad13e6287404680571d4208ec0448140815b000438a81bd037202b405d808d00ae08ec04489e9152e3dd455640bb815a171401385750afa04ec285839b074a27fc05d826304c208ca05dc5fd0186167c4bc8a11085a12d47558693079a16ac32140ad837a06e475089ff0b3e41e4508409581e606f40dc80951d42282a04ac0f3063220ea022c0510186006c04a804513d10256061802315590146061801f145500de0618575037a06dc0dc857d012a014401b80bb027a04ec0b680f30a1e009c09f847b011a015c0808223015a03ec0b4c01b003e275207dc5750afa04ec28780c302d2061c0c280fb0d5e180423b86eb0946041c4d084ef15d9061e51384ef146105a606187af145504fe06181bd036e284c50284ef0f5e27cc1bb805d13fe008c35d876d216626ca09ec0bb006e01440de81b907360e9409e813f02de018c500808d00f6096209fc13d00a2061a09ec0bb00a203cc0b78a8281e706f40dc89a5140102ee04a803702da04fc41880bf018602ec20a8a79144e007c0c288bd02ca291a05dc5750afa143c06183a107360e941c980bb01e629e45458a1914fe13a409e40f3837603ec5138a3101e613bc44940fb818603ec567819b15c903ee06187af11f213ac56d40f38186289c51487b501f6152a05dc5750afa143c06181bd036e06ec06f860108ee193c251847901e6273456d8a79144e06143d78fb3003e042c45e88691026139c270875d05f202ec1d984c502d103ce2ba857d0a1e193c23c80c3036e06ec0cb8199143213bc4a5889301e639f20cdc4ef0f5d065e0618197146104fe028806702da04fc0b78ab7006e10540cd84db034e073602d8834834f01440b6816f156e00dc20a83fd0eda030c7d98a1e8337036c0b7822d0c9e287c23c81998186065e00f8fb4827f05bc55b8ac108e22ae4274813e82db05b403181a682db05b402f908a82db01440b68187839a29ba0b6c051012a030c1cd8393039a0cdc50f88a1004d050650d8f7513a900de0288095156a05bc0b68a03006e0c0c26d816f028100de53a80c3159a15d40de81b70afa2b0c28784ef004e00dc1bb8aa500461aec358876d0df60ffc1fe8149085a01bc0598223030d05b60288ab502de29d456680950aea06f40db81b90afa023402b816d1586143c2778027006e088c056416d8606136c0a0c1fd006d048e0de81b70372245c451806b101501465638217012a06f40db81fb032e20c40cd8123144e11c402d8035015e02b413182210e661cac789871500a205b44f24051837a06ec0068a93106e07dc02883d5076e0f2c0a0416d9e72030a091c2171062072c20a816d02460fec3b682670d7a3f4a091c41501b604ec0de81b7085a048c07280b309b6098c74789048247090c0618123143608843998f3913aa3a6c56f8023143905b606181b70376087c43a891702da1cca091c9c7018606f40db81ad037608fc1228a15033201a43f581231025066606181b7035a06e40dd88ad10ba048e1b385490332048c3894267842e20c40de81b7130228aa0cdc197042e072c0fd80950186007c0e9826304ca026c216819b082a3d620cdcaa703e207dc0cd8fd91525066e1218fbf106d065e04a81fb0236065c21c81d30b7e15d42be8409080a018c0cd850c83a7030c00f8e9a832f098c08d81fb042e02541cd83930872099c0cd8197066e018c0e9419b842e030c1cd839308ca021419b802709b6066c143801b0e710a1e4138a1484cf030c00f822f0135095e061801f215108b61cd8393004e039419b41fb812a08b40fd89f3042e06f40db811b1062281406d805b01ca02bc05684db085a098c74841fb842e030c2ba81bd037215f40468971129e08ec0e581010236275480481fa845b030c00f8095037a06e4113822d011a08be11d9006845b16fc21c80c3080a102426d80630f5e27e2113c21703c306f40dc81af8396023450540958186160c2ba81bd0afa06ec18c8027032e037c300833b06820b4c0d78003129e269c0f08085012a089c116822f13f627cc16789f50c62283c25184831f663d6c3ae88df13a508be18c8027032e0cec1a085750afa06bc4a780df0006269c0f08085012a136c113822d039608bc20a89050eda095c50d82cf0ad63f5a12bcfb3018508be18c819706760afc1a0860101be030c2c181bd03722b6c5138a93003e0b3c523863115ae270426384831f661cec3d5865d0c1d))))) (q (q (q (ReplayFast.packedGroup 6 0x11f47614051804e0f4c2a7871f08e6196c2b1404580b60684809403180160572014c0270a4a126425a871f11fa0f4a013c0bb006206e40de802708420154009808702de072a013c0bb004e018c2be80290b0e10a2013c02709b601ea014c0690132014405d81b70372009c26d815b063201cc035806d011200a474d84db00e606dc0dc80bb00de056a014c02709b601cc0e580b300a2030c35d876d0d6e1ccc0db81b90176056c1318097013e026c02280f7005201be55b84e906662b02014c1b7037202ec01384db02b60c640dd8031037a1a34061821f04862684232802709b600c401485830aea0e840de81b907360e941c984e907f601bc40183cb097a0cf40718a9c811306dc0dc80bb004e136c0ad8a0509d20ccc509406d80d6009c26d81b7037202ec0ad8319037600c40de868d01320144061806d1402274c4fa81211f321abc74d86ed0d9a098c13289ff03ea07c416981f7010b3eec082406d80d6009c26d81b7037202ec0ad8319037600c40de868d01320144042808900da2782044c02709b601cc0e5806b036e06e405d815b0632026402880c3017201140908a3f00db02fc74d4045837a06ec044806d008902fe01384db00e601ac0e58263013606dc0dc80bb01ba05640018031072a0f2c2ca83c4810b009c26d81b7037202ec0ad8319037600c40de868d00a2030c55c89e70172095c0e9826304ca2aa40f881f700720484524406b804e136c03981bb006206f4346809913e62754042806b145101ce03980ba810b06dc0dc80bb09b6056c51384e9066628c2035c0bb018606f40dd808503962854090806a80f701ec05d4027804e00c4038c4a31edd009e0138031037a046c0dd868d017e3c0c05d808515b9009e01380bb037a06dc0dc807100b60e7407086bb0eda02bc2168f0307fe2b3a070c0bb00b600c406181bd036e06ec00d80af085a1a344f38f1113c901c60138071022e00c40de81bb0d1a02fc07040718186009c05d8031037a06ec4c48f0705a63d6c34689e7017e3c0a013c099004e01a60b780ba804f072c0dd8031037a1a3405f80bb004e037406185750afa039451389a1156e01a40388a050026253c3374071837600c40de868d13ca030c4d0802901721fb43f186af096a0e2412186cd152601c401d40698176160c2ba81bd036e06e42c381bb07ba21843f7887700d22812072c1bb006206f434680bf0d761db41ff842d1eee00c204cc1cd0175009e05d81cd01ca06ec01881bd0aea1a342be8509004e02fc07a81bd03761fbc0db886b0c5e030c0c981910132025c44b887b0ba6176c44e8797113d03d67818a2881cb06ec01881bd0d1a030c4d08f77037600c40de85750d1a15f428480bb01b6039405f816a81c33c0c5244027804e02ec06180290b0615d40de81b70372161c0dd84bd10a2226c4a9890101ea267415782a902de0f744cc81cb01c225f403489f4817b10e47bb40bb817a15d40148583020212f405d4101822e040409185bf1061048e2e08100822f18047d68030820318047638030817b02f42de803101f717ec76340e380620e6c2be8ee70c76166434440bd817a0e6c1c980e3004e20f419b40e3817a15d42be845d0a1d031e27483fc817b165401840bb9ede00c201bc005077900ce25a8f6e806302ec019806300622b1c20781b70372036c0ac8401006e040406380bf1fd100de01885870afa10aa019c0bb023600c456382a7081e161c2be842b00b2040433780bf000a3ed423c8033146a131c23f8a8714fa164c2f98403122900ce56380bb0afa161c018842b00b20404153811b017e103c7cf83d50d5e1bac3588eb71f6a19bc00280c3006e02f450a8185079e038c2168033014102f61ea80bb02362b1c061812101c6061405e856a81c70f540618fdb020d02f623c80bb023600c405e891508020f3a01bc031081e02ec56382a70b0e15f421580590202046c05f8fb508f21abc375866f000a030c4eb89d5098e11fc0c2803713da279c07185f3020e128c23940e982423e6437280e881e700344aa40c589d210fa05fc169018502ee212803080e706dc0dc806300e501ee0db81b900e7036c0ac406b81120114035806d80de1f8a022c1bd037206ec044885700da1f72018c031158d00de061801f0d6a1bf408b4031806201ec1d2839b00e6019c0618037030a09740594037806e01142838a8280f700dc022850700f6046c50c407b806201cc01b8045018606f40db81ad03720e941c981bb00f6017c4e380bb017e03ec0798a15050a0594400885f116223dc46c81250242062420b84190512031207dc5830afa1262079c0c30052160c2ba81b7037206ec50a816510be22c407a80f711c623fc17684bc817f02f450a40bb8b86140443c407b808a00dc2e18126806300c401b40739416011401b81bd03720e6c1d2808d00b201ec0188258808b01145418073006e0e840db81b907360e941c980bf00c202ec1ce847b02e902fe03981e0817706dc0dc8061073a21ba039c073082a2b4a039c045006e01cc54181b70372016c2b340b381e6048a044c1b90376022442e4073945601cc56981cb0186007c35d876d15760fec1fe842d09b6026c013826306323a6a039c0c3006e0114515801f0d761db405980731ec629e2059c0c3003e019c0db81b900c2053419a839d0476055c4938f15070a) (q (ReplayFast.packedGroup 6 0x3c4200813b08ca164c24e80b5011606cc24081f703e607c415582db04c605bc3de813310fe04841b28b10880302d40f3840101b6164c0458d7f0f7a0b0406f8b451af612041ac4401811619aa0f3c5970116036c6ae41cd81ae34920d9d03f0e361de424081b30b9d05be00f8979085a05bc0f982d308f505be2c6858b136e0f3a05ac08b000e02d40708cd8816b022c06d8ca30f061e143a880b50a8a32fa05ac08b016a338406d8ca30f061d4435e848d19be0bb40fa82630eca100466540b58116123466f80db01be0fcc05a8ccb066205ba05ac08b01b6328c1f9878301be123466f80b5039a32fc0b783190ea21af40f38220839b022c24685a719bd02d60458495085a036c651878309d60fcc06f848d19be05bc04583d30946123466f81cd01b6328c06b87850f06001c18c87470df2304405a8263201e088224ac08b01b6328c3c184eb07e6037c3c2848d19be162c2d687690dfa1a4c0b783191d22236c1318e79182105be2c6858b02dd0dce2d28372891b022c00387830f0a035c06d80df094e328c0708cd90c5e162c7a18f45085a0f4c48f85a103950e2e23b8da682df1f5c349838b02dd11ee05286ae88ef001c0704471800e0f4c41483a088ab13c4036444986de0af2220c5ed0b690a5614a8299019510d615d809f12d110be2c58efc8757164c312403b803600ea18ac02106290ac606b82b0808b15c4022403f803a00fa130c481075505762ff826081b303640ae442981b63c22144c5fd0511060606d8180884f09a449644258a9e149a211c321123910860068696821b165c086441b8b2e1bca20cc5931101021e06c808685ff17e417f412781ba049a040c0d90101089e26882268497170412544178ca217bc2c9862306ae2202205c0d705d6046201dc1210075102600686f48807001409f4401800e04121ecc3af0a3a18b41ec43f19896090c5cd41cb8aaa072a1f7cc7518d610545cd43dd996e090c5d443c98cea154433843c3896a0f321dfc38909fe01b2179c5c1060a0aa431f814104710a16030832f06d20a1411b42c385de17ec161859085c70bcc171806a85930b24166806a877b141480a87bf066616f47fc43bb9e261de40be43b389da239484b41498e7e0c7c0a443ab8dba3bd2034c41500d10e962ff83311d5e001c15d413f87c604fa1d0c0af089202c2079c0070006166407941a7834e326c69c847f1a95069e0d38c97090634d20d3c48108fa324a0ccc1a70332381a1cec0db004d0e4e1c982b8854b106c036421580422c3a07ec6510b1603f42dc82a50429048e202812307a50e6e2f3839386de0d021bfc4311ef10dbe1a5836f04de0dfa1c4c47708ea0e06259848d00d90dfe851806a86fb115423080ae86ef16342c587bf06660afc339437185a6042a09fc59507a204fc1e7436787c60fb45b1435b81b20d36422815c806f166424885f3078200dc1e343458dda041a19fc0d704450cf600a8116837b11040de43358006038218ec06301c100ee854803a862b09943968e98860712ec422430181be009a020c2c700810bfe00282f5896a0b1623b847307a61c7c2a78525212601b2161c58f0c950ac625d82ef0c8e136481942af8bf212d4318411b8696046a153c4d50cad0a3e2ca816d801e15841f8828f04be1324296855502da01b204fc36d03ba076c183809e853b134c1b942178872026a0d5c445042e0d74846411da03604720acc1590356057a093c58d0a06049c23b428b896a12dc6a241278b1a162c2818063024e11d2028c58d00a211da144c50108e90a1e2c6858b05521f3a142c0db05761c14020426b8bfe018478381250a75099e152830700d50986196867706f20af212bc37d0d310956246864e84a70f0c1e080050b1a11d2122c405080e162c00183c8847f1654741857b062a3dac7b74027804e2592116c595078106460c88d62826f162c09b41ab86e206aa113c52d08b601b2111c2eb0b2617d40598590842f11144a241fd80c204120fdcfc50c6e01b425987b883c3122403641d38b163db20e6c4b907a5072e2ab85dc83930fa403641bd886601b20ddc3e700d906e6259806c836f090c7f241af908636a46df8483196906b615085e0834f108c6fb84811995066634d8dfa82931ccc37f8148832f06640cb86a50ae506667108e29090233720cbccdd0d4a33b20c9c2431b8d06465e582431aed06366ff84151bf10626121869c830f05940e4415d9df6053c25b80870962153c0ae871f09ea01b20bac2f5097605d20c0c32f057905d61e983d103ea07cc2d885db0c9105be2fb85bd031905b622983ef078904fe2aa83c508a604fa0aec47305fe11da079c5f30922057203cc00b01e6165c109810d00f201361f6804c82bb05742394169857a0ae41b7834b00d502062c6814f096e0142013c02701010576013890282b7009c2564141804e09aa09fc02711f504f60138950825b009c4884127804e1742092c0270699048e01389068237009c12a4117804e1882082c0271105040601385a881ef009c44840f5804e10d2072c02706b5038e01387b681c3009c25440c3804e125205fc02704a502ee013842e8167009c84a409f804e0a7204dc02720d9026601383ba8083009c0204089804e25da043c02712e901ee013891880e7009c27e406f804e1d0a036c0270b1101ae01383aa80d3) (ReplayFast.packedGroup 6 0x2fec23e8bbd015a07e41e883d502a20afc16c867a868b2ef425d867a86870bf4601808b0b1a11e423e855d17f50bf63018084814f12cc247806c81030b2424c404f81022ef2024c003009e01240538299129909ce2c585c884e3037c1c68399064a16f4200426981be14bc1ab8946847327042ad83d28383193c06e833b06aa057a0d2c4811ef90626235814f8ee2229c79e40e9811612d402840ad8b2e2f4a04dc097082242643a5878f0f92026c326838705fa19fc307409b8c1a182c1a1867e812f1a7c350860a810b028c432851d029e142c2c580970e7a021439a8057013209c41348103092a05a2042c0850136145c04b873d0a061c9438c80ad029e142c39481a50116163407481718f2a3a6a042c09b0a2e025c39e80a310ca098c0fa81f105a607dc28187250e3204847cc80010dda1b2c042409b812e1cf4348814f0a16022c051886500621b1435780970e7a05a428182d3014a1c9204bc14f0a16025c38880a310ca022c2c6809b0a2e00c479386c500ae1cd435d86af04ca3a6c18c82bd05a60294392875109f902b60518865015a1cf401080970e2202440d2414f812e1c440d28415014621940a7876f0e79053e0d280970e221054056c1a50146219404b87110a06400439240a38e52028c39e82730e6a053c38d8733015a062428540ad838202b428b80970e2206940b8809100361c920e0c0a30e7a022c38c80ad0a2e09cc39a8729034a16340b887250036000436580e902d23d0416981c111ba3d6a074c01b081e39941ac80e904760ebc0b1803b043702dc04641718146146a0a7c0ad0a2e028c39e8f390a0d02b6051873d04e61cd404b87110e5206940458e63011e142a051c0970e22069404580ad003a145c731850b082a053c39a8faf0145053e04b8711034a022c056801d0a2e398c285841500461c9404086c30e320adc14286c4815b025c38881a50116163404d85171cc6142c20a86bb1f6a1c643b6847908fe1b0c056847481471ccc38d8729106e078c094409b8e52069404b871103f2022c2c686bb0ef61db438c86b5000202443768715007e07141ea83af057e0f441e782b9094610b416983ff0212136c392814f08d21b0a04bc1a504361cd404b852500ca125a04bc21b0e6a019429281a50116162c362834508b23c9c432809b0a161c6421681650472000435786cf0daa028c04b897902e108e638c8525034a14fc0b8c725010205c204bc263012e216411c43458a2e140439e821b0e6a09cc1a245018a2e140439481f904361cd40328729011616342c580010d5e1c5439081c3038a08ec47744fd81021b0a10dc58b04361cf4293850b09fa23ac39445278a4e145c04585428437149c28b808b0436142c2a1c00b1e35086e10d85070a7f162c00f84fc892f049c36184970e31086e39482430116163400086b10dbe1c5472f82bf106e07dc0f8826304360c6415d45358486203a293c527068b219438c8525034a0d140b8c1710d850d16280808b024e020402886c50e4a128c1a244978b1611fc24b45278b161162292c58b09fa1aec28ec01f00421c9428dc5030e79145e2c98b888a1f099410d450b8b26300a283c7250a070bac0b445018b16006427ec45910c90ade23f82b6850b022c2c6858b00c2127c14244e7894e1a9a224c4490571138637481650e1e1aea26cc08b0b1a162c176891b046601bc15d44d5836e3b3441b44ad89b6236a250c2ed02d309bc045858d02d2428c15c4499928e288424ac2db00d510062ff82bd0cea0aec1ab830500d50f861f084ab07a10d160c28121068a3e620f3c1e702df008c0b741e783ce308c00e8b0883cf008400f81e68717008c0108c28862740fc79a8f8685570c4c84041e780322cc20b7c01f00362c32064c58d0b1619f423540b5803e3102045c59501be022c71080c9092a100405a816f003e0aac7d986b50ef61b940f3859301160e2c24082c11f0e0fac251856107a610e45b6438b9c36085c6fd41e7819212540b7887d03cd0aae0f3816f0192125400f85930b2e06bc29e838a82df035c0f3816f0b26032424a808b034e0aac68b80210a79079e045866b03ce164c06484950116007c06d8d7f016a120416083590d762d143bd8561091b128c7c344018802022c320440181921254200887d01161e22200c40101ae0aaa200c0c9092a022c003816f080209940708dd08803032424a801f016a022c2c581a5091a38621c5c08b07150aae045800701c234ca073c8b30ec903260b780c90556022c2cb8d948193039c04582ab0c32126404580e70556036c6b480df1ba613ac06b8d17016a0b04240840112720d642168bd701922d52155c2ab0942022c25684d5016a1204160859f01b63604797852307da34041ac8b4489ab164c04580db1afd13260fc8534895b1264045859f1e8a1d441f68ff116e615142918b34895316ec3a744a183ce126404585970ea23d147f883ed1699126604587cb1c31125604580df18d202d406d8c3901ae309c0b7859318a631b40118477090214f4633448d800e1aec4bc877b085a219c3a744019f061d3a064c0c908e10d96733903e82df022c00385970b26100409d816f0f7a03841b28b4d1b4e311400c86bb0ea2037c6d4416f811605bc3c4447b81ae34e20b7c16f0557022c06f8e2082df02d4045816f058206920b7c08b034a))) (q (q (ReplayFast.packedGroup 6 0x10545bc4161a13a05820d6c4ab01e9064e4cf840f08f20ff475f8ef282cb0dd42f141498c02037c162413582ca0522072c0e5096612ac09a843107960e04192825281cb3de425984ab026a0e04192824481a72fec1218dbc80bf017c192806d080e03944c180dd01a506466a18b7b0242339a0c5c5790afe126c1ef83c108a63de201bc3e3006d034e1d080d320220e447fe4135883e0a92084c31f0eca1cc446d40e386120c3c09a40bd81a6255c1ae839f1efd02d6377805b132602bc14c902c80c704243b38f8680b31c7c0e483d0809f13342df8439066a013c02c80b5079e0c0c1e980e3042e072c25185af04be16840d68063017a383c2768f0301c3317c00c8b64817b089c60381931912371c5c68513003212b46f740638b7e10e419a80b501c6085c1e78303039616bc2d081ad01c2018c0c8825f099a033c12d8f811ac602f45e7859f178902f661f8b491ade02e40fc8816816b11dc19a86f5063a02f405a8059009e10e42df84cd108a128c1e783d505120ed4202840f0856007c6328c3703164282215c43900b202d405e88450b7e0f3c1ea8289099a0ed447a8404876b0f3c1ea84a308ca136c2a6891f1e06007c011844d18a231842508760851302d469540bd817a02d410b8d25099a316c00f8059009e37f418e8d7309da1e4442240b581c602d20dac59f1ab502d602c85bf0872013c05a81b50cd2018c42284a3017a38b41138d7c836b0c7426d80b5099a02f469b8bed19ba31ac0c38d7c821f06d47cc40b5863a16fc21c805908ca211408783cf07aa128c266842b089a3c0c1da846d080a1dec2a6891f0512417c05a8d068513115460f8c33172a11d41444455803e00845d88cfd08ea33fa215c4390b7e136c20283b5887216fc02c8465075a21141e7845b081e043c25186a7085615b448f87b11b150a2600f80231869089e2768226821f016421c804f0b7e0eb442283cf07aa128c23b8335099a043c14484db09da101420786a708aa0ed421c85bf00b2119442283cf09b6101422d84cb20be12f42b685008513043c21c804f0b7e016442283cf07aa128c23b8335099a089c144844d08ab009c646428980b20eb4232804f087216fc1448405081e0f3c42283d508b61134215856d123e417c1dac7bb1ab10a2602c8465009e0a24286854d10890a2602c8465009e10e42df856d079e21141ea891f089a417c6ac8c09030e33e2087c059009e10e4266810f108a16fc20284db0946089c236877b0d76322400f80211a262f0c23a8d22844f0c7c85089b10eea1a2c72f884f0bc9043e02c8465009e10e42df84cd081e089c2b683cf108a0f54251891f0f620a24309831f2142043c27e8fbc851332243dd8d54844f10e411383cf09962112113c3ad087216fc1e7884508b61402032c31f11f1016611380e108720f3c0328059066a16fc14485af0b2e06b60ec903703590a261138845087216fc2ee81cb0c7a3aca113c04f01c2018c113806500b20a246de8e0517f639346c48e49063e03fc676434b857a0d2c15c42898b7e23c212bc59f1a99072e02784390b7e17842ee81cb04ad089e113843905120f3c2b8804f087216fc22f85e10bba0f4c25a825685130a24327432589f61152144c43909f613c403684ab07a5089e21c85bf079e2114259846f044e10120dace850e9d048e16b810a809f3e7421c83cf108a132c10b80e308ee06d42df84cd017a3f1409182890a0215b427b8405081e14cc31d84bd0d5a097c1e784a307aa02b40cb8085009e0ed43ab875d0eb21b447428e9f170236242708cec809f165c25183d51c420c94027450180da10ac2a6840489fb090c6e143b183f20712027c04f08d21dc43a983b11baa37e45b88c6b1b56008429a4123887216fc05e8fc5024614b4215432585c23e4c178806b064a03020e5c4390b7e072c1e9425da04e1caa0d6cee9035a097226ac37506da0e441c6884c895b399c26a447584861c74778445d87c63cba1fcc0d705d602ca149c5f5059e0a4c4b282bb083219544a143518b2617d40598f9305b60b9403582c905760d4431543c787723c5c3ab82bf1cbe3d4419d43c5878e256c1e243af89d63cf4233438781ae2edc06d8bc701be2fac045859f17de11745f483558a8a1d421a0c58b0bfe0cb41a0833b06f20a1c7e44345815a10541fc43398116163408583390f5d043e5df8b9d11f22f32024c16905b6140c045858d070e4094102800d00920d14165815b021d0d160ea8909057502b602880ac8687007c24a41e185760af44398305071a0b42093c4fb09e207841a44051809e2ef42c5834317ea11645cd801f075e0214045834517b612840b48c0505a612545fd812700a22f2c251810a868b0ebc1a18bf50a222bfc0278bbd0b1611645cd801f011616341a281f917f6049c5e58f9b1cd21bec15f859f0576301418c84ad02cd0d0e1d7847509fa30141a1835489fb167c23ac04f177a0ebc042860301162f6c3de84a102d22bfc60282d30036125423a8bfa892f3e4c035449588fa129c7be447580a2128c7ad8ba8809f0ebc0788503009e2f6a0c4c47d03110f0e00f8b9a875f16545f6438781163c92024d025040a01221aac34517f6013c01186bb0eda1d741db83d50b3e301404583c30f4a059a1a2c04f00460bf43ea8c02809f0d14027856115fd013e17e8c03009e) (ReplayFast.packedGroup 6 0x305c35b871b207e0c74642402982462c5c091802f0bfa167c0148c8685c70b8c0748584824700bc7d580210d6e1c6c01781230b3e3e747d4829d0772021214ec5fd096a0abc14e8472877333d45c581f9207d00a6147802882cf167c6a2402982ce12d4333802908e5048e01785fd009e077c1ec83b90bfa036412f8561085a128c25a8123028700840a141239c1a048c695414384ca0f0474d81430ee50ee61dc85fd03be0f6606c8561096a0b8a1dcc5fd01b2097c2b0842d094612d41ed8d270246380a1c8c59f16f9063e2cf8e1c805f00bc1c88c7c805f0e4401783d90bfe008470282651d360c642cf82bb1c9616f47ce818e87230ee40278c7507223e7463583df003a210458b43df8d761dec3858c84877300bc1dc83df07f3004c09f43df809e008435a8e8500021d4c2ff8e190b7a05f402843db82aa35021ecc057024b17fc092437386e607aa1e4c28f162900be7b4802e87230f8c7a2402f809e00bc710839117d22e5c1dcc0210f250e4663580211c3213ac4758df90d6a3a142ff833105760afc23684a30ac205a45b843458b3e38ba0a0c59f18f101463888590805f00bc0108c7d00460084028809709d6105421f84eb20ee306460683450721025e0278c7480ef0b0449c402f805e01460288eb0805f025c19284151f6a0004367841519da01dc12181971c0a05040174325809e38d204bc0970d6a3a14385828d810a3ac20c6c6bb0649025e02780970d6a3a14235847f19c9025e275804f17ea13ac02786b51d0a00043a986e30d6e1ea439983c907720edc1f7844b09be1394275804f031a0f6c1468e9f012e291425f874d0ebe0f1c15f8a4d06320cc41ec8ccc87b7339c73f82bf149a0c6419883d91c0106360278ce51cfe0afc49a8319066206341ecc2430a1d0f2623f847d1f3a339a1e3c9a307b50f0601082650dad0ed613180b086e70afc1b943a1803a008458843938046008461343918b3e306a10ac01d04290dce1698a2086df0b7415c4287850e070a1aec243043e071c18c82bf14990d6e1218415078d0c261758a84844f195c18583110571082e001810483df07dc0f740cf819e082c125818b880603f2067c24b0416089c23280cf1ede16541f1813f047e3ddc0c580130ba6155478584bd0aee424c7b840cf8416089c232824b0b3217d42c883f907c6100c06784931f21089e113820b0612165411f8f770b9616443008d88861300dc6c442278416092c113835b1b1a085c6b18d051b16129c654831303ee0c221adc7490417082c6be43258eda2412105c20b070a0c9407e824a864b0c946be435180322302192c20b064a0d44125420d841a3d1c3de83ed04be164c3cc43519b0e363c6c684e9023e0d4461f88871a090d461c282e109620bac785851f027204521a6c4e9066b129c00d8f02864b082c1258d87070a2a7c7ce8d8b0b7a3e4c08c84990552100426d8188842f035c2ff82eb042e3c12177c0571e4d01be03782328417362412580a70f7a180406f81490532128c169820b16923d6c65440a79f8a0bbc31b80df0292029c1a842ef8be61e7a104c2eb0a3d00b62c2808b0b8a17f41348331005a2a7c192827507920822113c24b00e63622104c4d901f101ce31b80df153e0a6416d8fc51f2601cc044c27100d5020631b859301be2a7c0a48089044e12cc1e7806d08ae16dc1048080835b01b41f381ac824b0494017424b821e35ba0b4c01d1345043e0b4824b05de361c486810f051e01e46c784e91b162d240fc84a91951043e232892b12da0a3c03c8cfd168235940878c9e85df092c0b480331b1101e614783e300f1092e19a824b08ca05a46c382ef125e360c6ae8ca314e629dc1488d0100461abc35887730d763c0c366872f085a15043bd84a507fa097c779844707b213245a242ef866a092c1778168868b17bc3cf8997097617543ce42ef9b0e0bbc2748d8e85df0a4417780231a090bbe35d877b0d0a32a2161c7771de5092e1a28d888207015c1258103093e01aa148c5fb05de12ec148860705850d161448168866b0cd46be433b80463d0219ac33502d2361c32c862f1f3a362c758833b08fa2a04682802303121f3400086bb09c613743a9878b0ef6026c82a84bf08d10cd619a8d88867712ec1b98290866b05a40748fa8864b09a44dc431d8b263ea218dc003027d00de1f18595092200dc7bb842507810c3e35d88ba850f08ec119420b841634120a0c6ab011617142f88331024a0aec02b82bf060a187414382cd0a420de40a0806b09b608cc150823b0bc2071c216871b0ed60d120b4c1691b1904961988125057506b60d683d085c71614198834110e5082e25b835a82d3167c6b7408981be022208cc1691d89045608a90690231030e32885ef0b2a3dbc18485b3041612e410482e30186105a184cf7703e2174c2bd430389423a72171c2e300d610dc0fa4213870a03f62fd82ed0891033e1a888f081530b2449a40798bde19443d880fd12b20c1c217404d801a084c12f80791fc2013405480ce8603003401342f583f200744474195840e0b3c1808925067600444848fd881e703cc0ca41ad835a0f3a152c0df0c0212dc1a642998c020e4a144c4b50291096e00a813e84a7174c2da409f8bce027c19d42458bf20bd2113c4f31275085e1b782b880970c6c02541cb9dc201aa0e4caff16e2)) (q (ReplayFast.packedGroup 6 0x395472c8cf5090607ec16088d7021e03b40718e0c82d7180401080df072a0d2431884db02d640620fdc4ef0f5e3d940854037806e0f8406e41e58b3e30ba03ac54500e9078e11f899f1ede17ac13e41b98b3e00b20d4c32f00c206a4211909c81bb3f3c06e416f81be180405140398b3a3ea2016c02d007204c62cb82070c6e045c17f8601032a16440f180b9921e16d201cc02d0b2e3ea401c40b181be1804149848f09160b147e281b8807300e4016825b1ba900e601c82a51a3901d63b689b2807300b4025816f0162000436586b10da21ad4372859702de2d6c62b81e5198a35bc01c8bdb00220e7404f8deb057e103201cc0b9082a235c03a80391bd608ec098410d8bf23acc17f84b501be009c157865307d2041e1398642816300b42cb8601016102260088026809704340254081882a1e02026c8d31789012e006804d001100b6025810707e600b40438c4b04823442016c02d08ca1b841cd8a9f05b607ec7c984f3011100b61f98fab005a0904635402d805a08342fe824b162e006c06f80811e820fc40418fa881d7058c075402d844e180c125802d18bd092e1f98241860a033c11ec1490736128c1b84227810a16140408e0a834706dc35b41078096021c68e8d9b07e6012c043829f060a092c7ce8fa90532068c25184ab096a37b404585fd0cb22aac55788d118ae09a41a082270d6a3d040c2810b10e61bb437e8241047a041c17c82d5063218cc0a58ee50a32257214fc2e31b9d0a667d4808b0bfa0b1201cc01b0071072e18381ca82bb0574200429587320a5209ec5fb0869040e2b6813c8187022c0814079818601e213ec489070109ee54f849884ab165c24241d38116127a014c1bf0051037606e825482e712ac0b940438b82010a0deca8504720daa0ddc0cf085a13bc3b9419b8036235a053c2d106a63dca025c601009607b4053812f1b9d056678e89b281633ae46e740a78162012c0f683f302b2033c62b860107e6036406f8dcf1a3a007c6f7819b0632028c15d82bd014e2f6a0acc6011b9e038e2e080cd850a1642058c1ed1ba9029e02b82f280db037c14c8637048a052430080a703c6074a02ec48304f1012e0f68d9b07e607b402580cf07e6180406c81e51a39012e30080df058a07b403683f30c02036425184ab09660f2c0de843309ea017405881590c9e000c23c80e3019a012c13d406d84be06ec1e783e3096612ac25183f30c0203641f3806d09ea0174327847904f709741ad8bda83770d241ca83cd09a213fc27a81ba82b3037c27a81590c9d097668b8b5504f232fa09ec529027a193a0f6c0df048a0a6411c814909561804053822703a707b41e581d30ba63f2a0e9c3cb03e2074c2d185cb0b21074e0e985de83db0f3c0f685a10b5e16442e681f083db42342ee81ed0b1616d212ac3bf09ea0e220f2cdef00fe315a0f1c657061640720dbcf8d166906ce0fd80dd036505662988158836713d449d40b189ea095203fc31f0335017602a80dd0ada05e427a8158808724dc2228f2f00ba09ec41980b1046a117c021807f053d00e60908038835b0df405a4189816a247a03ec59f1aa500a6017802880a3035c228402980a201f4304802882e712cc0d641518b3e327207ac243082a3c5a03ec051060a3da403e40b5833a02d203ec07d03ca01440a88b8080fb079403e805102a22dc203ec1e501ea05cc014805100b6002400b818908fe019c09d87bf00fa0afc0b480ed00462cea0c4c7bf057e05a4594417383ca01443df82bf02d22d920a8c2f50f7d03d60f28051009e1efc15f815080fb0ccc02d819d0962299c2b384f900fa03d41fb415182d22de2094c12901df1adc38d81b681db1aec35a8e651f6a1d743728241082610441db80ed01de13140b9827d078d01467b4802900a207940a88b710b7a11147978fa90b42178413181f9003a1adc0b4872306e505460c4801d03f216f47e284451e5e3ea403d83d50b4211e42f083b702a2098c3aa82bf0e4223b451041898bfa0b1425a859f171501460f280511c4200a40288f2f07aa2e0401fc01d000200fc67640a38d761db420a8fb71209014605180510bfe013c06781e50b7a3b1c3a88ff116e1028e028804f0bfe16f47638e1880a3078c0c4804f019e014427580290366028c23f825d00460c3c186425d89d6238459d40a3814622dc59440a388fa028c75841b3809e033c02884eb056206cc23f83ed0ac2128c1d741b38bfe00a473183dd06762e82028c04f03ca33942ff8d4116f207e40d985bd00a1062602780cf0052062412e42b1920a1d8c3b687150d7a0d7212ec04f04ba05a415f859f05b238fa12ec5ff009e0794158839083cb1a0401441e383ca0ef40278029019e09740f18f9d0d361fa469543bd8052078c1dcc04f1bfd0d9e00e87d483cb0d9c0f2414f829e1a121b3c029009e033c0c4825d83c61d447a28ff106cd06262758eb10312028a0f2c04f0052078c2cf85231c05078e02e8124824708ec30d4029809e00a409180db019d06de0db81e3106d04a60f481e504ba04a21bcc01d16290326042847d0191026e209809a863b3f541fd43058a0a0ef419982690181048e758804f0052033c2c9858d0b16077c3df8f0706660c147e483790d2a1a4c17b84b11f8a01b427c840107320b42014c029005f022c7584029805e048c01481f9003a) (ReplayFast.packedGroup 6 0x43e6a38d31011e2f0a086cda71a1a2d346d7834d1b6102ee20a8ec0816f13a4781403d816e00f2059c8f101660b9416d80bb0151040e0f285b681e713bc482904d1d0d03be23f853c81db14ac28440a780c20cbc29d8705014d03a60098ed281cb17d406640dd8592258a06ccb11003e06da05cc6bb0171030627484791ef60ff205ec019016b1aec7be876d016902e63bd876d07c63dbc7bb84a3085a11a405ac3fb08f2103c11640b188fa232a057c4e906a1028e1f380b4814300b4676409f881e1ac437d8eb7030a1ebc0a283f502c6086c050408788fe232a03dc4e9120901b6121821e80cf0f0c5de405f89d2105401b8fdd1d810176274884a809b016c01683f707a602bc0d0891e8077167c729403980ae0412016c2a5005a1c1c01c845d005900e60168043005a180406f82c502e6128c01c8637009a017c01d85970b22028c06080671c3a2df46a28ce900ba390a033c03b005a180406f804d00720b14251805f1fd605cc31b85970b22028c06080671c56354c011806d00f6180406f82c5094609e42418e5480f701ec5d6406d96562c0c46b8b8e80cf01b45ef8cc91bc22d7c690819b1be100ee02f802d0c02037c16281730af2040c01c804d0076019c70e8b7d1b72351467481f9010e390c1608483028d021e2c9848f05ea18aa033c04d1aa6013401d80b103be017c0168dc5013e019c00b80b91df2021a04fc60101be013401d8e2b0162077c02f802d058a05cc25180b9010e04ec27a864f08f202f404f827919e902f67088b6903fe335205cc02d0c02037c16281730af2040c2c9848f0c560afc0b48b8a816301340148dc480db376403682d30891027e0118b2b171e0b0424180ec80db027c69d404d8b3e00b402180b1005a037c0368feb0c0218dc01c859700960b142c884a302e615e405180c1017a02e4026805b09ea193c0e08479063203645da8d15082a037206cc02d01b21054072827901ba2d4a072ccbd01bb3ec418e8221085a0ed2026c02d01be3fac01c804b0b2e180416284a30c6e16440b980a3018202e47f1804d1a4633fc5da8c9101ba347a026c60101be0b1425180d9082a2224072801b1f360134263872f0f0237ca072cb6116862d7406ec4ef09061a0a06ccaf7174601745ee40c181be123c14940b99a3233045ab805d1bbd02c62cf802d01be01b47f586010c6e165c02582c50b22128c0b980a316aa345c5eb8cbf0036037c30082791eb611e4169864f057a136c27a8319104e35a2051c5970406081c0ca865701710276277831f1d0d01ee011816e80db00b4021859f0077017c06f8601005a0b140b9898300f601b42228f2f07aa027477c81b30146005c06c8179065603a41cf8259011a02dc5ad8cc50076347204ec5790206037c04388f11276123c04e81370b5603bc1a383370506178a036c05f00f6180406f806c8147037c02d84f5064605ec0af409d8c02164c24782cd0c5501ee016860101be0b140b985790206128c279807b018209c423c8319065a027412e8dcf088a3cbc75885bd07aa16842f0826302d6088204ec44905b6072c136806a810f037c30080a301b101ce00887a680bf1a0401640398c6e00b421d84590cca06e412f858f0966017a01bc4151ce62412019c09d029500b60278033005a00e401b8131021a050462a4033806600dc00a80f30c02043a01cc03700e6005401c8033010d00e601b803900e700b403980b1054a0a240b340b180e6008401b81310096165c01680f10c02037c14480b11d72063c2cf8e0316fa390c674826509063a6c3ca835880e700dc0988226806f013c01b8073005a00cc63c80dd0b3e315206ec0731f5607b201bc04f006e01cc01680e5048100de06e802900e600cc300803681cb167c06ec07301ca180401681e1006637840a483e1051608f406e80ce81cb0dfc072812707290786317860100e6078401bc037021d09060198db883c33eac039c04f00e506e62188fc282d73a2c1db4073805a01cc623816b051236e20b5c16b03da06e2036c149089212cc837806c82d70a94687824102d60782039c02d00e60a2471f4227805a3772039c073005a167c6ee4073805a07b403980291bb907ee1068b3683cb0a9c2da41e3863e3a6a0f0cdb90373167c6cb41658b3e36e2077c0df0c020af443989c102c903a617b83a28147028c1b682f7072e0cda06cc0df0c020782051c2b906960b441c78336813f2dcc7ad8cde810f00dc0f1407d89de0422016c289005a01f404f82a503c901f606f824500fa096c016802301e2027c03e81df0b3e31bc0588086813f037c12282a500fa00b40ef80b100fa00b404f825b01b1027e03e802d0042167c043c2a50c02037c0518d531caa30142cb804b00222e2c04f8cf5057e120c1ac40378be600da03ec07d005a00a40438fa90b3e03a4627408780fa021c7d4802d1f5603bc0b5c5bd1f0a3ea4045829c81df0fcc18280cf068200a40ef88730632344419c82d71b8901f606f8245005a167c643807d005a06e447885c11c1a3714132802107e63a6c72c831f019e099401080df0c021adc0778e9b0e36301418c805505763c9c15f83b1171501f6300802d021e01f42cf8dc4821f08fc76383e30b960f3a03ec02d00fa03662cf8e2a80fb00b4087860107e6036403e410f8c02037c016816b0946167c01081df07e6)))) (q (q (ReplayFast.packedGroup 6 0xcc2fa8d4901ae0bac2244033820a013c00080311c6a00cc01c80d705d63c2c178826f03e6098c0fb805d1c0a023c359813904763ebc20782e11f8a01ac8118bfb02ee023202ec20d028900e60008d48806700040278105061207f401c8d4b019e2eec2438c96806300cc0178001009e041402e80cf01b6052c082800101b601940478bfb1c9200c45c081ff0141019600081fd1c09017600f862f1f661db4048841500ba381403f8e4c80bb06f401c842d13663002019c001064900be000802f042e3522017c04f000238d4019802f153e16f407885ff009e04140478591023202b416982db00ba033c24b80550f7e05dc1ab856706c2429202ec01f1e821abc048823b014a086404f403380de3812000c105009e0004019806518ea020c1c2809700ba043c6164097870a062c61883bb021d020e082838501fa013c000803300ca31d40418c2f191e0bac22485f5119e322a041c033000201940bd8105009e31d41c280a9119e061461240658066000410b8c2c80670004082838501fa321c0278001006631d464484e9066a083458b4033806601940008105011e3ac405682fd010501960008096806704141c280fd0066000408280650192318c647805f00722e7a064c04f000200cc03280c918ca13a41068335161d032625381fd019e3d0c21681bc80cb00040378c5e806700040828385009e317407e8c79094e01bc63d82750b8207f407c8a851f46033c0fb82e504724284213877100d61c541908286800304141c280fd020a00cc0328001021603241c2814700ba354c087c2eb1e1607cc131810e828f0e146ad82eb1e1605cc0f982630776043e0fb813881930e1400f81490191042e082838501fa0414019810b042e354a085cfb30eba1dec758817d010900060328033020a0e14000810b01fa0e14087816f1a5e0bac178826f01ba233c0b3410f8612356c01c805f1781042e1c280fd000203264748e58800301bc2d385bd042e34bc00f86b500023a143a9817d02c501960198105009e0e1407e8e3e8067042c082804f01920e140a3803302960414027818f01920194085814700660e140ab847d021e0bac78581f304c607dc0ae410f820a0324027818f00ca042c0a3803302ae11f41c287a3119e006459f8031021d055e047838502ae0bac78581f304c607dc679847f02bb0d3c09cc71b0e6604e20abcd59177e13a40188351167900ce06784eb0f261d441a8870102ae039c18f8032828f042c082804f031e03240328385028e052c0b5801902ba0eec38d8733032a0bac78581f304c607dc09c4195966e325401886a9177105ae3c387a2828f042c082804f031e03240328385019e051c00c816b02ba17d422482eb03f505ae1dd871b0e6607ec1758f0b03e6098c0fb8765207e33aa0aec20d16f5051e3d1814708fe33aa085c105009e063c0648065070a042c0ae80cf0296065400c816b1a5a384c5b3805f139e2f920cac1050faa2314709415d870a1e4c00c816b02ba17d422482eb1a5505ae467816a82bb08345b3410b820a013c0c780c900ca0e1469382eb05e209bc0f980dd03ee380423e8ccd087a40fa032c4a7003e042c4428f7d08fe0194067815d11d233da0aec4a7003e3df41c2814b0f0d019603284eb19d5042e08588e91c1d042e253801f1efa11fc66640c98216085c0c78105070a013c7588195019e0ccc3df82bf0336057404780ad00622cec00c80c88337085c3df82bf06663ac40648019041a2cca064c6b51d0a1e3406441959d62013c082815d1e8a0f54455808482bb085c6a0410b820a013c253801f0b7a0464169810b019e0ccc3df82bf0b7a0e144428e6909b607dc7a7815c831f0414027827503fa033c0c780a9861201bc2e082750c5e0e141d681f103ea08e47d181f705ca109c0358321046602a411d81c30e3a069c3d0418f894e3d2c085418b9862088c646418585d60bc4184826f01ba31820bdcc31061231920b9c2eb02ea0bc413780dd1cb505be69881751c2905ae5b582091a61059e69681751c21058e4788e108273071411082bf027105262fd82ed0291055e1068b8c829325a415e82bf0291052e7c980b282930c640a44105820a31ac09fc18b027d0496355808b0249052674d8e6904c607ba082c105027717ec18182ed03ea07cc2eb85d90c8a16c41e74105820a04fc710413986320ad2082c105027e04ec0a4814b09d2055c0278f93041a058c78580d705d60bc417084b104c607cc03581f702720ad418c8323044222cc067413985c20cfc15f81c502721c6c20587790946065c2334163829613a4474820d06a22cd20abc20d06a22d8a0a5c04f1c310526716813f87c63ddc09f8f911e160cfc2e9823e827f04fc1f18fc5009e15dc84986bf0459051e18f84ed0d6e3c0c3e28634820b013c09d825104ea17040fe810501f22a1478580cf000607dc16982e50472177c1338321046608ec2d7820d027e0f4425181c30216068c38d414581ae045617581148277013c01782170b7a169c2ff81191f5a3e747c9827b057e0aa47e4815d0d2a136c83f842d0bb607c40fb81c50e361dac1ff8e171c3612a466c406f805e2a7c2de8275066203e403783a4826f04b40814131863208ba08ecf6720a904560fa8115055604e42b784cf023902d67b78f77094610b405a407789d601da093c19d02ad) (q (ReplayFast.packedGroup 6 0x361a04ac02d1c760144002896505a60b3c49a8319062a31cc0068b77003a3a6c13181aa80df00b471d8051001a2ddc00e8005059e04c449a4051859e166c01381dd0e8201bc028400380be0b3c12d81bf000602540508385004e259449a8011001a0b4c18c80eb124a07dc18a80dd003a2bcc4668b2d0f6602ea06ec38512ca0c1c167893506da009c00885f501ba2ebc20a854b022a32b206ec38501ba009a075c385059e24d418c8027001a08ec10f8e5f0d62007459682cf070a24d418c823b043e1ccc3b58027002213a44828ba8812b33840168cdb012a0034592801d01b90256167859b004e0e740ee878500de328a001c05f059e17d412d80eb00060e140138965126a0044006836d012a00740798925060e04145828415056e04545a5410583920312079c095003a0e1416789350632009c006847f0476087c39987791de62e3204ac385004e004423f80dd012a301a001c05f059e166c01680030022009c1ce81dd01ae08ec6a48d8909823932001c0eb00be04140868005059e24d418c800d005a007401180b915fa2e1c59c80f30522000c5a3410d805a009c06b810500461b646a786db063e03ca082c02d012210545fd40eb80be0b3c2cd825b005a051c0758011004e0e740ee80d7125e08ec28988c10046405c2ac8c2681d703ac716800d01ba00745b840eb859e166c0168027073a07741c3892f047638b44608023026a19aa06ec4e9059e001449a83190d620b0c3e0809d88f20894331406f8476130202fc12100be004406e809d070a1e1c730806f19ce391463b802104ca1aec74d84c30d6a1dec18c8d870dca1a1402a86c909b63c9c0af819101d501be02f8121013a037400883851cc201bc63a409d813a037609080dd020a33cc08288cf19ed041623f809b108e395a04dc47f0b3e233c0258b8d003a3fc426386b50ef61d743d586e51f0e39dc0d883d7013614e401c40dd80be048412d8cdd0022037471884e9118200840118c6d08f6398206ec011005a12042cf80dd1c660a442cb804b1a7a2dd41ac8039057e24bc06d813c81bb120408682c30eea008401181e91cbe1d943358e610012015461c405f80be38f4090805f01ba012c1b38b7881bb017c04ec25b1c31017e090809d00be03745d58cf9020a1db405d817f09462b4460c40dd88fa232c5d4405f81ba012c02f40dd814611fc4658c08814711fc46788cb180d0276090825b19ba38a4716848109d20434161906700721dd43bd842d0df6012c01183a115f2037404e83cf01462d12090c02d19da096c09f802d1c6a0514016849d1c9200b400885970272012c241814905f6167c5c08d891c96393414884ef0266352409088988293120c01680db0d92167c6a4801117020d6415f813d1c9504fe016825b027e388c71b8bfd082a012c3478b82827f00b471a802d028e33b4025802d17f604fc5c0414784b605160168e20827f105400e84c68273165c163821103b5049e00e8023167d03067f882c30eda030208cc4c31b0d04560e7820f107e01aa087c2c700d503f602a8011050a0cbc21190510302250407e837500d5014e0298e6a814b0294692410d89d21d3a085ce2d118a3862001c003005a11147978ad10216011483e410b833a3cbc22281ac80f7335c03d8ccc820b33e403d8ce680bf017c27488c1119e007458040fd8492076414b823081f3165c03940e780c209341938f7281bb3fc459a40d589d21a0a064c01d012902e601083788167013c70b40af882a02b2054c59f009e3872052c3851a51027e010801d16350266010801d1625025e2cf8c8e811f0354093408d81b606a2041cd9900ff047c000402f989600bc03ec02d1b7900be000802f1b35019623f84c2805f00bc7ce807d005e019402786030b3e36e4384877c80fb00bc7ce804f005e00840328dbb1b3e099403e81e3019d01f60278d9f04ca013c30180210bea036c74d86b706321c8c49a82bd0b3e0b4c3848db903d6194417481f708820b22032c021118a371a017c04f005e36dc0328da700df00843ea402f805e3ac4042802f1d62019401681af009e008449f853d0d761ea4067877b1fda0dda032c02f0b7a019402785951d9e0592032c021017100e67f8877b0e9d00be0178021005a00e40d782c31b8d017627480478042230201cc02f0042231435d8f6f1b9232ec3bd848c806313a40c98fb8805f013c6da401f8bf60332000c001005a04fa000c02d000236f4000801f005e084c622402f84a2169c176802f042636c46ce804f03ea03f46d3826301b601f4067402f82ea084c686401f8002312c0008dc508ca013c0008031005e00e4078801f06be043200fc039003e129c7be849508fe32cc06d88e91f2602cc6e4403980ca00e45978d0f015e344a01cc2eb03e600e42518047081500e606d82eb05e209bc06e88431efa00645a8402f88ca00c40278001019e00e402e802f1b6234346d38d9d1f2e039a017c00108ca013c018803912560194017838502290196232851f05d60d7a02ec30904ea17046898d0f1a1a026402b805f176500e6000804f006224ac44340318002085c688803106860a32018c6151d6100be6878351165d0006016800118fa00bc0008031009e00e472581751a9100e600f8e4b05da094407e81f501b6098c0678e4d03c63812019cd3f052238e2018c0010062) (ReplayFast.packedGroup 6 0xce2e088f0804b16540198035004a17ec6758ebb0016335a019c037003a00cc0278e4507c600b405a8e50806700cc01bc28f171900ce1f1803303f200dc0388312806f00b414783e3006633c4728807b170d00d6016803b009e24cc1f1800b009e08fc00183cf1e8a172c2e980cf06d2383a019c0031e5e00ba012c0030b2a002c012883d1b4900c6021802e804f14f407180ce804b00b401480fb001600942e08e08804b002c1488029051e049c0128b6b19ae384c0fc8364804b17ec1f98003014e033c78e8e7a802f316400c8b5e80270c44323400b8016167c00b804f004e004c01280311c7e321c0148e590066233c2fa8e5480630e1400e804f0bf600c463a826502e205a2018c5fb0066007401481690d760afc3bd8c891de6233c23c84191909009600b800b004e167c0168e4b0bf600b40198c7c8027009c012804f0b3e00c401a8013006e31e2009c04f0052004c01bc26503f2007401481690d6e3a6c15f8723063207ac16982b5080600da009c01d18de323c0098595018100d62fd803d18d600ce13281f9003a05a435b8e9b057e1c8c18c8ff503d500c62cf802d1c9600b401e8e20804f0094027859f0052000c013803100662e2c2b0825f08c6128c21680cf1e8631e4723817f0e8900ce027802900060a44019856104be118c251842d019e3d0c1c58f0309da3902019c04f16f22c5c014817f0ef62e34779847f165100c6012804f0b3e00b40018031170a320471c825f08c610b40a180ce806300b4027802900060a445c0825f08c610b4067803102aa050c019403198e6320c03a8c2a804f0094027859f0052000c013803500622dcc70e884108c6033a018c28f00262df40188b90806b00b4712828f1709009e012804f0522009c01e8029005a00d41328b7108c60fb4497808d1e8a387c0848d32807b17ec016800300260f8c07d859500f2267c1e284d3095e041a01ac035051e118c1f68c671e8a30e201acb11163a2c4c0098030804f0a440278029005a009c5c08265005a000c14784631c4e34d4067892f0211009e01683c918d10096027859f005204a4013802517ee2e7c02e8c0a804b013c014829100ce0092013c02d00062e640698512804b2fd44628c068017013c0058017004a167c01387d315a2128c79784cb07aa00740149091006a239c67d4035805a0eb40b482bf07561a92013cf2f07aa00b401f4025802e002c013859f006a07e400e8029004a00dc74080d7007900de70e88c51c6500960fc801d004a0a4401e8e81005200da01ecf2f07aa111406d803d08e100d601683f91c41009e7978ad10946009c094801d00520f8c5f480b717e1009e09480348017013c00b802900a6002c1c2807d0fa6398c0498041004e2314596407d8d0204a457f400b80fa002c3d9807d0b3e00a41fc8b7316ea2db414884e9202e3c0a03ec6810252117457c4053802e00b4029800b1701014e340805280db1a1c0364053805a04a457e403796e20074085400b8016118c0298558806b00b422e8bea802f013c04e8003005e005c01a83851cc6000c0178f2f07aa2d4465b847f1fe218e201ac00300f9005e04e802d0136000c0178681000600bc56884a31e5e0f541d6802d002e00d40678037003a047435d8f030ea224a43848eb0806f2bd45a784eb006d0276001809d0176028400e80a31f3a03246d388c51b610326001845d005d02ee340802e8147000c0178ad1094611746588dad1fe240f2050c02f08ba2d3204ec02f005a11746d4409b800636f204ac47f0e1901b6399871b04863cfc036404180822c9a046c003019d01ee1608168804f167c00e8023004e2c7c2918b2a80e7035c163836e8097165c10781d90542040a001cfe3000501067318c1280070104001859b074d0106027804b0b3e000c01680950082023404d8597013a3a7471f800300e6167c03d8cab0146364204ece9d1c950236001859f0b82165c12d8e9d1c550106039808d01ce01bc2e0906306d209241bd861f00d6010416e842880df15b42a9818300dd026e2e08002812b010c001407b89d601ec358853d0e5e2414351407b8042007458e88cf163101a6274806880e700441278057084601cc2c5828503a608d407c8295021d01ce02b8423049e004407b807320a2412c2c780fd01960a8c0358329128209dc1ba82ad01a20af42bc88c680df0cbc06d806102bd017e035832905ce0af2001c04f000500e62408e2e804f008400e8b068007000c6ff80390006025402f8385004e0044006806f174a2c8c4c8807a80df025401c805f070a009c0068011000611fc0378be701922daa037c47f070a009c008806e812b000c668803900be000c016825b0332211c04d8e1280df13a477987750e5e24145f1405f800601460168e048073000c12d8dfd007237d40168df700a2036c0e683551ae50146167802d1bee13a40138935001a0c645b18ff10ef61f1c04e8ef2807300b46fb8199199637d46fd84e920ce00e4216825f16c5000e0018ce504b6017c0018e19005a01bc0088027070a014471d406f84b6017c0018e19059e17d4037838508fe009c4b28935001a0c641b68095124a0c1c05d87d1003a2dfc1d980a0817700345fc8afb003a045408c409580be096c0018e19070a0b3c49a8319004e003411d9007003a2de2037c06f124a07dc04a40a1822a))) (q (q (ReplayFast.packedGroup 6 0xcf46fb4037809e015402c803d006e372c1068b62806f014c01b859d02da0cf45a9405980a6015401b808b067a37d201ec055007a01640298055006e3f8c6fe403d80aa13a402c8dcb023e00f202cc05304b600da02ac05300060172029c04f00aa014c02840559bf206fc03f803f00aa0084014802500a223141dc4055851e06fc03f803f00520094028804f08ba317410a88c480a737fc66888a5037e01fc01f80291c1d00fe0278053007e0fe45ed40539bba0224662805300aa37bc274806b1ba9014e0048dce807f02240048087009e3774044803f00a601147bb8dd480a7013c6ee8f7700da375201fc04f1bba090c044842d00a600fc3b583ff07f613a420a8def1ed23752029c0890bea17fc6f58def00a6331202ac02d1bca3754662847f07e606fc03584db09d6033c78387bf06660afc07a8bdb00aa02840a9873716b605e41ac8d1d0226067c02c406b88fe053a01fc71b0e66071c01f821e80a7090c07f82c104c2120477a865f0a29012602484d70596014c360406385d6401202fc07f040e07c41e785d304a901760178043088a3ddc6ce405b805a00246e6808717a9012e23f8cc48037036400d81b6808b17fc2fa8def00d237aa01fc2bf0632023a01dc01f1c6500c62cf87d50d761d444788e42800f001c004402b8056018a00cc04b00d5003e0978cd8801300ec0188009001e08042e08275150a00640ee811b0465006600482751f46003c100824d003100ee10580088063165c007401980d6003c01f8008801f00ec004c04f1bba022400c8009019e003c6ea84eb1e8a0f5404a8cc4801f017c0078089009e006400480cf1bba17040218c57025613ac6f58f4506a20f94590807715ed003e00c80308013013c6ee80091baa09ac6f78045011213a403083170142003c5ad4045809e377404480c51989003e1a8805c80130184004800f00be013c6ee808904d637bc274802d16b623041a8801b18ae3474148832f008a299c02d844301d9006600c8089805a379200cc1bf04b6006200ac015001100160028088814700140b040a1800a3c9a04fc00512d102760028e60813700142f44097800a3d5a004c0050011024e00282b8811f001415d406d800a01b2025c207009501c62cb8070802f027c00b408d805a02ca02dc05b011d022e0018ddc800300b40004083800a0bba03ac0050e0501ce049802e80bf001407440199baa010c0178019049a093c124805f00e6020c7594073805a17d46f58921000a01cc6ee840903ce1f5202fc02d00be17d4490807500e70c5c7d0405f800a01cc02f4083800a163c115822903a2002200cc02f18ae020c045804f1bba006435d877b0eda025c046814d013610540638dee81372e8c42d8be0812f13ac0c680ef174502366ee802d178a32840c688d7011a22a2045c075000a2d6c1808deb0162233c5f080ad1d61020e002802f00ae3ca201ec35118b5001e0018030800b025c01e800501ae037c045883d0106001c12b40838106025c014803d01ae0014045883d0369001e0028097007a035c045883d02a20014045883d012e00f4003859f1119001e0418005000e170405082b3046e08ec2fa8097007a035c045883d09da09842cf8d56812f035c01e809d01be18a41c280a2810702740418003007a035c68e40838136001201ec04f013a037c04b80830006330c052800501b6022c00381250b8200f408088a918ae061c5ec4083812e027400280df000e029c66180830b82028401e85f5056623446f38123046d029e0118097000a037c0458007107a1704050803d0bea0acc01782370476167c677861b1c9d02961238097812e17d4050c00501163ae204bc403070a02840528097068902961c284030142029404b8ee2814b0e1420180a1000a036c0458481107a008c2cf8d810a7a02a2050c403070a027406d80df124635a404b8dd920163a140278ddd10823e645aa409b822200ba04bc005011620f2002c005013602841c2809708063752051c4031a2d028604b809d01be379204ec0050137045c03f40978806025c00580df070a381204bc0d701be002c052802301b635cc6fb804f0f2637d2046cea51bd5013625381a4808b00b40268045079e0f4c2308188810f013c6ee8cbd011a021c6e5408d851e2d4c1f183d1079e128c21680bd0ff501f618c86788083036c0204075809e3772033c47f105501760218c568097165c0258103053641ea029c20302b607c2024c205040601740f981d500920b9405f400180ce00043ed820300f2014c1658071840e401409b8fd880a7000412d807d000201d403c8c8508421f6c0298203011a0b9417580bf00e231f423e8097172603540278c28812f321c273804f07dd01c60278070811b4014000407d8002081c0eb405380ea320c647800100a6321403cc2cf040e106c7ec89950112242449a40538002019c2108b1d200a0b4c1758c1d00a630c203ac07900ea321203ccea5000101d600082030c061f6c1038597200a106c7ec81031eae04b2038c02d18d231c45888c67184e13a420e40678b2e0002031c003005200ba02ec2050f35014e253806280830154794403f84fe3f6201ec08b06c60acc2c8403b8706000201bc07f1b2500d601b8043003a077c3408034806f00840118c310522025a01acb6100162daa012c59f0006009403c800b1c2a) (ReplayFast.packedGroup 5 0x3e016804f002200240158007002e24c42cf8043001e31bc5f78d3b030e337a007c02d009e0044021801d002e00240038393005624c422785fb107a164c0d3802318ce003c0c38be880471e4c00ec02d002e001c00e8b6f0022010c0048003005e167c66d8e25107a01ec363401d805a004400480170086001c6348021011a00ac7138003009e17042cf8e25003e06ec12f4017851e004400480430b820074027802b01f6167c0ef8017004a231471f401d805a0044004804f000600740678285107a00da00ec0110012010c015801d025e004200ec02d0b1a17ec0b680b90d761db42cf8e3902b2394a003c011003a00b4004802b000e0084013859f0046010c01a8c81114a306a011c0090042008c14880310052010c6064031805a010c6154029801200ac4528034804f002400380210046013c0218c2905220502003c007009e00a40198031004e0a4404180090056234c004859f175a22946054031804e0a4400480310b3e17040728894804f009c01e86bb0ef61f54028847f1fbe019a028c6f7107900f6041800903be00f4018c0091b0e17040184027804e020c004800303be1e4c067803d80c200f42c78051071a0e5c31f82f708510146016803d0b1e0da41978061014601bc30f80ab20fd00f619780610012000c0ef803c804f020c00480030bf6009c07180cf0a9610545d440278bf611fc0048003004d00f60c0807509aa0bda019c02d010600f40198ce2807b00b4004859f0106000c0198e3917e617ec2e08661019a38dc35c80ce806700b4004859f11a62ffc41e80af012100a601480090056000c021859f009e00cc01e80cf050a014441e88a51721014641e8b2a807b13ac0358b288067013c0048003005600cc0678b7f013201945934033850a013c004859f107a2df2014c02d1701007600885c1009e00240158029006600742cf800703f2010c60d8c79191e23c427484a919090076004800300e607e4027801d019e418c11d81c3127e1c6a00ec0090066013c014801d006100ce0048029003a1f6474e4029809e00b400480290e3600cc021893f182900ce0168033007a0a44014871b00a21b9c00382c109060fac6a44051805a3ce46a54029801200f42fd800703f200a400e800307620afc41e80e3013e033c16f80c30d761db4028903f010901460168ce319e202045d3403d805a002401bc59f1c9500460088051006e014c01e802f195e026c04e847f1b3e232c5e8403d80a200dc001803d197a013c6ee88a51fc637ba01ec117002333440288037007a000c008805b00be0f547ec800d05020384033403d80a6368a01bc02d006e014c6d080031b9a)) (q (ReplayFast.packedGroup 4 0xfc000400380fe06fc000c00b0002005418d80018006002c0008fd904c601e4002823b000e0f5402f4007800e00b410e8733032e157a000c00b0006018c0068b7119ba0514031800d023e04ec101800f0002006c7ae877b118a00443018f8709460f4c1e882a70b2e081c1298fd8802304ec101807900e2025c718400d840600341028048801f003c031804f1a65003e03c808d040e3ccc10680f1003604ec0278cd91c3a013470d40058276080c1038597200a075c17282cb0031000e002800b00063752002c00b0026002c008800f000637bc00288f31bd602c40208bda800b000c00b8deb000a012c18b8fd709d635ba00bc8391add004600580110027013c0454011805a000c0078011114a2e8c0028923108d0046274800300d203544828deb08f21da402282cf07521f0c03e808e801f00b40018de48017002403f8d9a8013002c003c00700220024001802b002e1704021804f003a167c00780cf003e039401d80a918de337c71784e9004214da007c02d003a013c0088043002e002401580071262003c02b80a107423c0c25180230bf620f406182df0026024a011c0110012005c00780570142010c00383a10b3e00742e080a919be23c401c853c801f00b40278011001200ac0038017126200742cf8043001e0a44054804718dd) (ReplayFast.packedGroup 0 0x90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26727 : (runProg 6 (evenMask 217) (s26727,get4 s26727 0) p26727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h54 h57 h67 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26727 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4761,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1016,Z6054,Z1016,Z1016⟩,⟨Z1899,Z7021,Z1899,Z1899⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7664,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z287,Z4992,Z287,Z287⟩,⟨(R u119 Z1193 119),(R (R Z6329 u54 54) u118 118),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2146,Z7156,Z2146,Z2146⟩,(R Z3184 u54 54)⟩,⟨⟨Z530,Z5178,Z530,Z530⟩,⟨(R u32 Z1431 32),Z6728,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2338,Z7297,Z2338,Z2338⟩,Z3449⟩,⟨⟨Z721,Z5537,Z721,Z721⟩,⟨(R u32 Z1627 32),(R (R Z6864 u54 54) u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),Z7451,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4803,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6124,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1957,Z7054,Z1957,Z1957⟩,⟨Z2992,(R (R Z7749 u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z322 u5 5),Z5057,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1242 96),Z6402,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2188 u74 74),(R Z7189 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z567,Z5237,Z567,Z567⟩,⟨(R u89 Z1497 89),(R Z6751 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2363 48),Z7330,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3500⟩,⟨⟨Z765,Z5720,Z765,Z765⟩,⟨(R u96 Z1653 96),(R Z6901 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2666 116),Z7505,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3831⟩⟩,⟨⟨⟨Z179,Z4863,Z179,Z179⟩,⟨Z1100,(R Z6188 u74 74),Z1100,Z1100⟩,⟨(R u119 (R u99 Z2020 99) 119),Z7079,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z3044,(R (R Z7811 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨Z375,Z5078,Z375,Z375⟩,⟨Z1327,Z6490,Z1327,Z1327⟩,⟨(R u48 Z2249 48),(R Z7219 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333⟩,⟨⟨Z628,Z5270,Z628,Z628⟩,⟨(R u32 Z1531 32),Z6779,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2406 48),(R (R Z7372 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3572⟩,⟨⟨Z894,Z5844,Z894,Z894⟩,⟨(R Z1759 u97 97),Z6930,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7551,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4916,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1147 u118 118),Z6266,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2074 112),Z7115,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3121⟩,⟨⟨Z471,Z5128,Z471,Z471⟩,⟨Z1394,Z6642,Z1394,Z1394⟩,⟨Z2305,(R Z7256 u74 74),Z2305,Z2305⟩,Z3399⟩,⟨⟨Z670,Z5322,Z670,Z670⟩,⟨(R u32 Z1575 32),Z6817,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),Z7404,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3656⟩,⟨⟨Z942,Z5982,Z942,Z942⟩,⟨(R u99 Z1846 99),Z6970,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7610,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4768,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u116 Z1022 116),Z6076,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1920 u97 97),Z7035,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2965,Z7672,Z2965,Z2965⟩⟩,⟨⟨Z295,Z5014,Z295,Z295⟩,⟨(R u32 Z1209 32),Z6342,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2164,(R (R Z7166 u54 54) u118 118),Z2164,Z2164⟩,(R Z3210 u118 118)⟩,⟨⟨(R Z536 u9 9),Z5186,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1445 96),Z6732,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2342,Z7305,Z2342,Z2342⟩,Z3455⟩,⟨⟨Z737,Z5558,Z737,Z737⟩,⟨(R u32 Z1636 32),(R (R Z6875 u54 54) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2487 112),(R (R Z7469 u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3759⟩⟩,⟨⟨⟨Z147,Z4808,Z147,Z147⟩,⟨Z1077,Z6142,Z1077,Z1077⟩,⟨(R Z1974 u118 118),Z7060,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2996,(R (R Z7760 u54 54) u118 118),Z2996,Z2996⟩⟩,⟨⟨Z330,Z5062,Z330,Z330⟩,⟨(R u89 Z1281 89),Z6422,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2212,(R (R (R Z7197 u54 54) u74 74) u118 118),Z2212,Z2212⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z579,Z5248,Z579,Z579⟩,⟨(R u89 Z1503 89),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2377 112),Z7336,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3514⟩,⟨⟨Z774,Z5738,Z774,Z774⟩,⟨(R u96 Z1657 96),(R (R (R Z6912 u54 54) u74 74) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2670 116),Z7524,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3848⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4868,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1122,(R Z6206 u74 74),Z1122,Z1122⟩,⟨(R u48 Z2039 48),Z7088,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3050 u115 115),(R (R Z7824 u54 54) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z380,Z5095,Z380,Z380⟩,⟨(R u89 Z1337 89),(R (R Z6552 u54 54) u118 118),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2269 112),(R Z7225 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5277,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z6788 u54 54) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),(R (R Z7378 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3616⟩,⟨⟨Z920,(R Z5887 u74 74),Z920,Z920⟩,⟨(R Z1763 u97 97),Z6939,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u119 Z2815 119),Z7565,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3874⟩⟩,⟨⟨⟨Z261,Z4928,Z261,Z261⟩,⟨Z1175,Z6290,Z1175,Z1175⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7130,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3141⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5141,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1399 89),(R (R Z6680 u54 54) u118 118),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2312,(R Z7270 u74 74),Z2312,Z2312⟩,Z3420⟩,⟨⟨Z678,Z5368,Z678,Z678⟩,⟨(R u32 Z1581 32),Z6827,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2466 48),Z7413,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3666⟩,⟨⟨(R u51 Z955 51),(R (R Z6010 u54 54) u118 118),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6993,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R (R Z2866 u52 52) u54 54),Z7617,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1030 116),Z6094,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1925,(R Z7043 u74 74),Z1925,Z1925⟩,⟨Z2978,Z7685,Z2978,Z2978⟩⟩,⟨⟨Z299,Z5020,Z299,Z299⟩,⟨(R u32 Z1218 32),Z6362,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2170,(R Z7175 u74 74),Z2170,Z2170⟩,(R Z3236 u55 55)⟩,⟨⟨Z551,Z5203,Z551,Z551⟩,⟨(R u96 Z1452 96),Z6738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2346,(R (R Z7315 u54 54) u118 118),Z2346,Z2346⟩,Z3463⟩,⟨⟨Z741,Z5610,Z741,Z741⟩,⟨(R u96 Z1645 96),Z6883,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7486,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3763⟩⟩,⟨⟨⟨Z158,Z4821,Z158,Z158⟩,⟨(R Z1089 u81 81),Z6166,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u99 Z2004 99),Z7067,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u51 Z3004 51),Z7767,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z349 u67 67),Z5066,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1293 89),(R (R Z6432 u54 54) u118 118),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u99 Z2224 99),(R Z7205 u74 74),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3321⟩,⟨⟨Z591,Z5260,Z591,Z591⟩,⟨(R u89 Z1510 89),Z6766,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2387 112),Z7342,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3522⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5746,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6917,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 Z2674 116),Z7530,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3859⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4889,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1129,(R Z6226 u74 74),Z1129,Z1129⟩,⟨(R u48 Z2050 48),Z7095,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3080 116),Z7831,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z404,Z5104,Z404,Z404⟩,⟨(R Z1359 u74 74),Z6604,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2279 112),(R (R (R Z7233 u54 54) u74 74) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3375⟩,⟨⟨Z650,Z5293,Z650,Z650⟩,⟨(R u96 Z1549 96),(R (R Z6801 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),(R (R Z7389 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3620⟩,⟨⟨Z926,Z5951,Z926,Z926⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6947,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2822 119),Z7589,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4947,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1185,Z6304,Z1185,Z1185⟩,⟨Z2115,Z7136,Z2115,Z2115⟩,Z3153⟩,⟨⟨Z512,Z5146,Z512,Z512⟩,⟨Z1403,Z6710,Z1403,Z1403⟩,⟨Z2326,(R Z7277 u74 74),Z2326,Z2326⟩,Z3434⟩,⟨⟨Z694,Z5459,Z694,Z694⟩,⟨(R u96 Z1601 96),(R (R Z6843 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),Z7422,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3697⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6026,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1860 116),Z7000,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2924 113),Z7630,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4785,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,Z6110,Z1044,Z1044⟩,⟨Z1942,(R Z7050 u74 74),Z1942,Z1942⟩,⟨Z2988,(R (R Z7743 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z309,Z5037,Z309,Z309⟩,⟨(R u96 Z1235 96),(R (R Z6384 u54 54) u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2184 u74 74),(R (R (R Z7183 u54 54) u74 74) u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3260⟩,⟨⟨(R Z562 u67 67),Z5217,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1466,Z6745,Z1466,Z1466⟩,⟨(R u48 Z2351 48),Z7324,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3493⟩,⟨⟨Z748,Z5638,Z748,Z748⟩,⟨(R u96 Z1649 96),Z6894,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2556 113),Z7494,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4854,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1094 u81 81),(R Z6180 u74 74),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z7072,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z3032,Z7801,Z3032,Z3032⟩⟩,⟨⟨Z354,Z5070,Z354,Z354⟩,⟨(R u89 (R Z1304 u81 81) 89),Z6466,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u99 Z2232 99),(R Z7212 u74 74),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3326⟩,⟨⟨(R Z617 u74 74),Z5264,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1520 32),Z6772,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),Z7359,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5813,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6924,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7544,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4910,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u118 118),Z6242,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u112 Z2065 112),Z7105,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R (R Z7848 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z5108,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1383 u25 25),Z6622,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2287 112),(R Z7249 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3393⟩,⟨⟨Z666,Z5305,Z666,Z666⟩,⟨(R u96 Z1559 96),Z6811,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),Z7396,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3637⟩,⟨⟨(R Z932 u81 81),Z5966,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6964,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u119 Z2829 119),Z7595,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3885⟩⟩,⟨⟨⟨Z276,Z4969,Z276,Z276⟩,⟨(R u119 Z1189 119),Z6318,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2136,Z7150,Z2136,Z2136⟩,Z3158⟩,⟨⟨Z520,Z5160,Z520,Z520⟩,⟨(R u32 Z1419 32),Z6721,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2331,(R Z7291 u74 74),Z2331,Z2331⟩,Z3443⟩,⟨⟨Z706,Z5480,Z706,Z706⟩,⟨(R u96 Z1605 96),(R (R Z6858 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),Z7445,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3704⟩,⟨⟨Z992,Z6042,Z992,Z992⟩,⟨(R (R Z1893 u5 5) u33 33),Z7015,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2933 113),(R (R Z7647 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,Z6062,Z1017,Z1017⟩,⟨Z1905,(R (R Z7028 u54 54) u118 118),Z1905,Z1905⟩,⟨Z2946,Z7665,Z2946,Z2946⟩⟩,⟨⟨Z290,Z5002,Z290,Z290⟩,⟨(R u119 Z1194 119),(R (R Z6330 u54 54) u118 118),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2156,Z7157,Z2156,Z2156⟩,(R Z3206 u118 118)⟩,⟨⟨Z531,Z5183,Z531,Z531⟩,⟨(R u32 Z1432 32),Z6729,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,Z7300,Z2339,Z2339⟩,Z3451⟩,⟨⟨(R Z723 u74 74),Z5540,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1628 32),Z6866,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),Z7452,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4804,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1070,Z6130,Z1070,Z1070⟩,⟨Z1959,Z7055,Z1959,Z1959⟩,⟨Z2993,Z7751,Z2993,Z2993⟩⟩,⟨⟨(R Z323 u5 5),Z5058,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1244 96),Z6404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R Z7192 u74 74),Z2189,Z2189⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z568,Z5240,Z568,Z568⟩,⟨(R u89 Z1498 89),(R Z6752 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2364 48),Z7331,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3505⟩,⟨⟨Z771,Z5724,Z771,Z771⟩,⟨(R u96 Z1654 96),(R Z6904 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2667 116),(R (R Z7507 u54 54) u118 118),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3832⟩⟩,⟨⟨⟨Z180,Z4865,Z180,Z180⟩,⟨Z1101,(R Z6194 u74 74),Z1101,Z1101⟩,⟨(R u99 Z2021 99),Z7081,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R Z3046 u115 115),Z7815,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z377,Z5088,Z377,Z377⟩,⟨(R Z1329 u25 25),Z6538,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2255 48),(R Z7220 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335⟩,⟨⟨Z634,Z5271,Z634,Z634⟩,⟨(R u32 Z1532 32),Z6780,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2407 48),Z7374,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5845,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z6931,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2724 113),(R (R Z7558 u54 54) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3870⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4921,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z6268,Z1148,Z1148⟩,⟨(R u112 Z2076 112),Z7116,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z472,Z5131,Z472,Z472⟩,⟨Z1395,Z6646,Z1395,Z1395⟩,⟨Z2306,(R Z7265 u74 74),Z2306,Z2306⟩,Z3412⟩,⟨⟨Z671,Z5342,Z671,Z671⟩,⟨(R u32 Z1576 32),Z6819,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R (R Z7406 u54 54) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3661⟩,⟨⟨(R u51 Z943 51),Z5990,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z6977 u54 54) u118 118),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7611,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1024 116),(R (R Z6082 u54 54) u118 118),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1922 u97 97),Z7036,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7679 u54 54) u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z296,Z5015,Z296,Z296⟩,⟨(R u32 Z1212 32),Z6346,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2165,Z7170,Z2165,Z2165⟩,Z3211⟩,⟨⟨(R Z538 u9 9),Z5193,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1446 96),Z6734,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,Z7306,Z2343,Z2343⟩,Z3456⟩,⟨⟨Z738,Z5561,Z738,Z738⟩,⟨(R u32 Z1642 32),(R (R Z6876 u54 54) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2507 113),(R (R Z7480 u54 54) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3760⟩⟩,⟨⟨⟨Z148,Z4812,Z148,Z148⟩,⟨Z1078,(R (R Z6150 u54 54) u118 118),Z1078,Z1078⟩,⟨(R Z1976 u118 118),Z7061,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2997,(R (R Z7761 u54 54) u118 118),Z2997,Z2997⟩⟩,⟨⟨Z346,Z5063,Z346,Z346⟩,⟨(R u89 Z1283 89),(R (R Z6429 u54 54) u118 118),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u99 Z2217 99),(R Z7200 u74 74),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z580,Z5253,Z580,Z580⟩,⟨(R u89 Z1504 89),(R Z6762 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2378 112),(R (R Z7338 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3517⟩,⟨⟨Z775,Z5743,Z775,Z775⟩,⟨(R u96 Z1658 96),(R Z6914 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2671 116),(R (R Z7526 u54 54) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3849⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4871,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1124,(R (R (R Z6214 u54 54) u74 74) u118 118),Z1124,Z1124⟩,⟨(R u48 Z2041 48),(R (R Z7090 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3051 u115 115),(R (R Z7825 u54 54) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z391,Z5097,Z391,Z391⟩,⟨(R u89 Z1338 89),Z6562,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2273 112),(R Z7228 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3351⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5280,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z6792,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2411 48),Z7380,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3617⟩,⟨⟨Z921,Z5907,Z921,Z921⟩,⟨(R u99 Z1796 99),(R (R Z6941 u54 54) u118 118),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u119 Z2816 119),Z7568,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3875⟩⟩,⟨⟨⟨Z262,Z4932,Z262,Z262⟩,⟨(R u119 Z1178 119),Z6294,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7132 u54 54) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3147⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5143,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1400 89),(R (R Z6684 u54 54) u118 118),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2313,(R Z7271 u74 74),Z2313,Z2313⟩,Z3424⟩,⟨⟨Z679,Z5375,Z679,Z679⟩,⟨(R u32 Z1582 32),Z6828,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),Z7415,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3668⟩,⟨⟨(R Z957 u17 17),(R (R Z6012 u54 54) u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u99 Z1853 99),Z6994,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R Z7624 u54 54) u118 118),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1031 116),Z6098,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1929,(R Z7045 u74 74),Z1929,Z1929⟩,⟨Z2979,Z7686,Z2979,Z2979⟩⟩,⟨⟨Z300,Z5024,Z300,Z300⟩,⟨(R u32 Z1221 32),Z6370,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2176,(R Z7178 u74 74),Z2176,Z2176⟩,(R u119 Z3248 119)⟩,⟨⟨Z557,Z5208,Z557,Z557⟩,⟨(R u96 Z1456 96),Z6740,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2347,Z7319,Z2347,Z2347⟩,Z3465⟩,⟨⟨Z742,Z5624,Z742,Z742⟩,⟨(R u96 Z1646 96),Z6885,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7489,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3764⟩⟩,⟨⟨⟨Z159,Z4828,Z159,Z159⟩,⟨(R Z1090 u81 81),(R Z6170 u74 74),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z7068,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u51 Z3008 51),Z7768,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z351 u67 67),Z5067,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1299 89),Z6442,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u99 Z2226 99),(R Z7207 u74 74),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3322⟩,⟨⟨(R Z612 u74 74),Z5261,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1511 89),Z6767,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2388 112),Z7354,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5760,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6918,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7539,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4904,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R Z6230 u74 74),Z1133,Z1133⟩,⟨(R u112 Z2058 112),Z7097,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3086 116),Z7832,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z405,Z5105,Z405,Z405⟩,⟨Z1360,(R (R Z6610 u54 54) u118 118),Z1360,Z1360⟩,⟨(R u112 Z2280 112),(R Z7235 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3378⟩,⟨⟨Z652,Z5298,Z652,Z652⟩,⟨(R u96 Z1556 96),Z6806,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R (R Z7390 u54 54) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3632⟩,⟨⟨Z927,Z5954,Z927,Z927⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z6954 u54 54) u118 118),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2823 119),Z7590,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4956,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1186,Z6309,Z1186,Z1186⟩,⟨(R Z2133 u97 97),Z7145,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3155⟩,⟨⟨Z517,Z5147,Z517,Z517⟩,⟨Z1404,(R Z6714 u74 74),Z1404,Z1404⟩,⟨Z2327,(R (R (R Z7284 u54 54) u74 74) u118 118),Z2327,Z2327⟩,Z3436⟩,⟨⟨Z695,Z5464,Z695,Z695⟩,⟨(R u96 Z1602 96),Z6846,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),Z7424,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3699⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6030,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z7009,Z1871,Z1871⟩,⟨(R u113 Z2927 113),Z7631,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4790,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1063 u5 5) u17 17),Z6114,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1951,(R Z7051 u74 74),Z1951,Z1951⟩,⟨Z2989,Z7745,Z2989,Z2989⟩⟩,⟨⟨Z310,Z5042,Z310,Z310⟩,⟨(R u96 Z1236 96),Z6394,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2185 u74 74),(R Z7185 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3264⟩,⟨⟨(R Z563 u67 67),Z5224,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1476,Z6746,Z1476,Z1476⟩,⟨(R u48 Z2352 48),Z7325,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3495⟩,⟨⟨Z749,Z5658,Z749,Z749⟩,⟨(R u96 Z1650 96),(R (R Z6896 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),(R (R Z7496 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3828⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4859,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1095,(R Z6182 u74 74),Z1095,Z1095⟩,⟨(R u99 Z2016 99),Z7074,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3035,Z7802,Z3035,Z3035⟩⟩,⟨⟨Z356,Z5071,Z356,Z356⟩,⟨(R u89 (R Z1305 u81 81) 89),(R (R Z6474 u54 54) u118 118),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u99 Z2235 99),(R Z7214 u74 74),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3327⟩,⟨⟨Z618,Z5265,Z618,Z618⟩,⟨(R u32 Z1522 32),(R (R Z6774 u54 54) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),Z7360,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5815,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z6925,Z1749,Z1749⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7545,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4911,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1144 u118 118),Z6246,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u112 Z2067 112),Z7108,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,Z7852,Z3108,Z3108⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5110,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1388 89),Z6626,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2295,(R Z7250 u74 74),Z2295,Z2295⟩,Z3394⟩,⟨⟨Z667,Z5306,Z667,Z667⟩,⟨(R u96 Z1560 96),(R (R Z6813 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2435 112),Z7397,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3639⟩,⟨⟨(R Z933 u81 81),Z5970,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1843 u35 35) u52 52),(R (R Z6966 u54 54) u118 118),(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u119 Z2833 119),Z7605,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3886⟩⟩,⟨⟨⟨Z283,Z4974,Z283,Z283⟩,⟨(R u119 Z1190 119),Z6320,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2138,Z7151,Z2138,Z2138⟩,Z3164⟩,⟨⟨Z521,Z5164,Z521,Z521⟩,⟨(R u32 Z1425 32),Z6723,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R Z7292 u74 74),Z2332,Z2332⟩,Z3445⟩,⟨⟨Z707,Z5489,Z707,Z707⟩,⟨(R u96 Z1606 96),Z6860,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),Z7446,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3706⟩,⟨⟨Z1001,Z6046,Z1001,Z1001⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7017 u54 54) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7649,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z6070,Z1018,Z1018⟩,⟨(R Z1918 u97 97),(R (R Z7029 u54 54) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2958,(R (R Z7668 u54 54) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z292,Z5007,Z292,Z292⟩,⟨Z1195,(R (R Z6332 u54 54) u118 118),Z1195,Z1195⟩,⟨Z2159,(R (R Z7164 u54 54) u118 118),Z2159,Z2159⟩,Z3207⟩,⟨⟨(R Z533 u9 9),Z5184,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1440 96),Z6730,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,(R (R Z7302 u54 54) u118 118),Z2340,Z2340⟩,Z3452⟩,⟨⟨Z735,Z5541,Z735,Z735⟩,⟨(R u32 Z1629 32),Z6867,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),Z7461,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4805,Z141,Z141⟩,⟨Z1072,Z6132,Z1072,Z1072⟩,⟨(R Z1971 u118 118),Z7056,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2994,Z7752,Z2994,Z2994⟩⟩,⟨⟨(R Z326 u5 5),Z5059,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1245 96),Z6410,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2193,(R Z7194 u74 74),Z2193,Z2193⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z569,Z5242,Z569,Z569⟩,⟨(R u89 Z1499 89),(R Z6754 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2375 112),Z7333,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3510⟩,⟨⟨Z772,Z5727,Z772,Z772⟩,⟨(R u96 Z1655 96),(R Z6905 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2668 116),Z7511,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3842⟩⟩,⟨⟨⟨Z186,Z4866,Z186,Z186⟩,⟨Z1103,(R Z6201 u74 74),Z1103,Z1103⟩,⟨(R u119 (R u99 Z2022 99) 119),Z7085,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R Z3047 u115 115),Z7816,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z378,Z5092,Z378,Z378⟩,⟨Z1333,Z6542,Z1333,Z1333⟩,⟨(R u48 Z2260 48),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3337⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5272,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z6783,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2408 48),Z7375,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3614⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5846,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u97 97),Z6933,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2725 113),(R (R Z7559 u54 54) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3871⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4926,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,(R (R Z6274 u54 54) u118 118),Z1160,Z1160⟩,⟨Z2083,Z7117,Z2083,Z2083⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z475,Z5133,Z475,Z475⟩,⟨(R u89 Z1397 89),Z6650,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2308,(R (R (R Z7267 u54 54) u74 74) u118 118),Z2308,Z2308⟩,Z3417⟩,⟨⟨Z676,Z5353,Z676,Z676⟩,⟨(R u32 Z1578 32),(R (R Z6824 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),Z7408,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3663⟩,⟨⟨(R u51 Z946 51),Z5998,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u99 Z1848 99),Z6979,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7613 u54 54) u118 118),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1025 116),(R (R Z6084 u54 54) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1923 u97 97),(R Z7037 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7680 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z297,Z5016,Z297,Z297⟩,⟨(R u32 Z1215 32),Z6350,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2167,Z7171,Z2167,Z2167⟩,Z3234⟩,⟨⟨Z542,Z5197,Z542,Z542⟩,⟨(R u96 Z1450 96),Z6735,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2344,Z7310,Z2344,Z2344⟩,Z3460⟩,⟨⟨Z739,Z5591,Z739,Z739⟩,⟨(R u96 Z1643 96),(R (R Z6877 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2508 113),(R (R Z7481 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3761⟩⟩,⟨⟨⟨Z150,Z4816,Z150,Z150⟩,⟨Z1082,(R (R Z6152 u54 54) u118 118),Z1082,Z1082⟩,⟨Z1977,(R (R Z7063 u54 54) u118 118),Z1977,Z1977⟩,⟨Z2998,(R (R Z7762 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z347 u67 67),Z5064,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1286 89),(R (R Z6430 u54 54) u118 118),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2218,(R Z7201 u74 74),Z2218,Z2218⟩,Z3317⟩,⟨⟨Z588,Z5258,Z588,Z588⟩,⟨(R u89 Z1505 89),(R Z6763 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2385 112),Z7340,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩,⟨⟨Z777,Z5744,Z777,Z777⟩,⟨Z1712,(R Z6915 u74 74),Z1712,Z1712⟩,⟨(R u116 Z2672 116),Z7528,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3854⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4875,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1126,(R (R (R Z6216 u54 54) u74 74) u118 118),Z1126,Z1126⟩,⟨(R u48 Z2047 48),Z7092,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3077 u52 52),(R (R Z7826 u54 54) u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z401,Z5101,Z401,Z401⟩,⟨(R u89 Z1340 89),Z6566,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2274 112),(R Z7230 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3352⟩,⟨⟨Z645,Z5284,Z645,Z645⟩,⟨(R u96 Z1547 96),Z6796,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2428 112),Z7381,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3618⟩,⟨⟨Z922,Z5923,Z922,Z922⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6943,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u119 Z2817 119),Z7571,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3877⟩⟩,⟨⟨⟨Z263,Z4941,Z263,Z263⟩,⟨Z1180,Z6298,Z1180,Z1180⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7134,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3150⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5144,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1401 89),(R (R Z6686 u54 54) u118 118),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2314,(R (R (R Z7273 u54 54) u74 74) u118 118),Z2314,Z2314⟩,Z3427⟩,⟨⟨Z680,Z5389,Z680,Z680⟩,⟨(R u96 Z1599 96),Z6840,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),Z7416,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3670⟩,⟨⟨Z967,Z6018,Z967,Z967⟩,⟨(R u116 (R u99 Z1854 99) 116),(R (R Z6996 u54 54) u118 118),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R Z7625 u54 54) u118 118),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4779,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,(R Z6102 u74 74),Z1036,Z1036⟩,⟨Z1931,(R Z7046 u74 74),Z1931,Z1931⟩,⟨Z2984,Z7687,Z2984,Z2984⟩⟩,⟨⟨Z305,Z5028,Z305,Z305⟩,⟨(R u96 Z1229 96),Z6374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2179,(R Z7180 u74 74),Z2179,Z2179⟩,(R u119 Z3251 119)⟩,⟨⟨(R Z559 u67 67),Z5211,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1457 96),Z6741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),Z7320,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3488⟩,⟨⟨Z746,Z5636,Z746,Z746⟩,⟨(R u96 Z1647 96),Z6886,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7491,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3823⟩⟩,⟨⟨⟨Z160,Z4839,Z160,Z160⟩,⟨(R Z1091 u81 81),(R Z6174 u74 74),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u99 Z2010 99),Z7069,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u51 Z3016 51),(R (R Z7798 u54 54) u118 118),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z352 u67 67),Z5068,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6454,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u99 Z2229 99),(R Z7208 u74 74),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3323⟩,⟨⟨(R Z614 u74 74),Z5262,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1512,Z6769,Z1512,Z1512⟩,⟨(R u112 Z2389 112),Z7355,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5797,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6919,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7541 u54 54) u118 118),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4905,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1138,Z6234,Z1138,Z1138⟩,⟨(R u112 Z2061 112),Z7099,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3093 116),(R (R Z7846 u54 54) u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u65 Z443 65),Z5106,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1379,(R (R Z6612 u54 54) u118 118),Z1379,Z1379⟩,⟨(R u112 Z2285 112),(R Z7236 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3384⟩,⟨⟨Z656,Z5303,Z656,Z656⟩,⟨(R u96 Z1557 96),Z6808,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),(R (R Z7391 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3633⟩,⟨⟨(R Z930 u81 81),Z5958,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z6959,Z1818,Z1818⟩,⟨(R u119 Z2827 119),(R (R Z7592 u54 54) u118 118),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4957,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 Z1187 119),Z6310,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2134 u97 97),(R (R Z7147 u54 54) u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3156⟩,⟨⟨Z518,Z5148,Z518,Z518⟩,⟨Z1406,Z6717,Z1406,Z1406⟩,⟨Z2328,(R (R (R Z7285 u54 54) u74 74) u118 118),Z2328,Z2328⟩,Z3437⟩,⟨⟨Z697,Z5476,Z697,Z697⟩,⟨(R u96 Z1603 96),Z6847,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),Z7427,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3701⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6034 u74 74),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1873,(R (R Z7011 u54 54) u118 118),Z1873,Z1873⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7644,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6118,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1954,(R Z7052 u74 74),Z1954,Z1954⟩,⟨Z2990,Z7746,Z2990,Z2990⟩⟩,⟨⟨Z317,Z5047,Z317,Z317⟩,⟨(R u96 Z1238 96),Z6398,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2186 u74 74),(R Z7186 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z564 u67 67),Z5230,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1482,Z6747,Z1482,Z1482⟩,⟨(R u48 Z2359 48),(R (R Z7327 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3496⟩,⟨⟨Z761,Z5693,Z761,Z761⟩,⟨(R u96 Z1651 96),Z6898,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2558 113),Z7502,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4861,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1096,(R Z6184 u74 74),Z1096,Z1096⟩,⟨(R u119 Z2017 119),Z7075,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3037,(R (R Z7809 u54 54) u118 118),Z3037,Z3037⟩⟩,⟨⟨Z360,Z5072,Z360,Z360⟩,⟨(R u89 (R Z1306 u81 81) 89),(R (R Z6476 u54 54) u118 118),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2238,(R Z7215 u74 74),Z2238,Z2238⟩,Z3328⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨(R u32 Z1523 32),Z6776,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),Z7361,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5816,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1756,(R (R Z6927 u54 54) u118 118),Z1756,Z1756⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7547 u54 54) u118 118),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4912,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u118 118),Z6248,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u112 Z2071 112),Z7110,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3109⟩,⟨⟨(R u65 Z450 65),Z5117,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1389 89),(R (R Z6634 u54 54) u118 118),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2300,(R (R (R Z7252 u54 54) u74 74) u118 118),Z2300,Z2300⟩,Z3395⟩,⟨⟨Z668,Z5310,Z668,Z668⟩,⟨(R u32 Z1573 32),Z6815,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),Z7401,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3641⟩,⟨⟨(R Z934 u81 81),Z5974,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1844 u52 52),Z6968,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7607 u54 54) u118 118),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z4733⟩⟩,⟨⟨⟨Z284,Z4981,Z284,Z284⟩,⟨Z1191,Z6322,Z1191,Z1191⟩,⟨Z2144,(R (R Z7153 u54 54) u118 118),Z2144,Z2144⟩,Z3181⟩,⟨⟨Z522,Z5167,Z522,Z522⟩,⟨(R u32 Z1426 32),Z6724,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2333,Z7293,Z2333,Z2333⟩,Z3446⟩,⟨⟨Z717,Z5494,Z717,Z717⟩,⟨(R u96 Z1607 96),Z6861,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R (R Z7448 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3708⟩,⟨⟨(R Z1014 u52 52),Z6048,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7019,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),Z7651,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1019 116),Z6074,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1919 u97 97),(R (R Z7030 u54 54) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2959,Z7670,Z2959,Z2959⟩⟩,⟨⟨Z294,Z5013,Z294,Z294⟩,⟨(R u32 Z1203 32),Z6338,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2162,(R (R Z7165 u54 54) u118 118),Z2162,Z2162⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z534 u9 9),Z5185,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1444 96),(R Z6731 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,Z7304,Z2341,Z2341⟩,Z3454⟩,⟨⟨Z736,Z5552,Z736,Z736⟩,⟨(R u32 Z1632 32),Z6868,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),(R (R Z7463 u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3758⟩⟩,⟨⟨⟨Z146,Z4806,Z146,Z146⟩,⟨Z1076,Z6138,Z1076,Z1076⟩,⟨Z1972,Z7058,Z1972,Z1972⟩,⟨Z2995,Z7753,Z2995,Z2995⟩⟩,⟨⟨Z329,Z5060,Z329,Z329⟩,⟨(R u96 Z1247 96),Z6418,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(R Z7195 u74 74),Z2205,Z2205⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z573,Z5247,Z573,Z573⟩,⟨Z1500,(R Z6756 u74 74),Z1500,Z1500⟩,⟨(R u112 Z2376 112),Z7335,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3512⟩,⟨⟨Z773,Z5733,Z773,Z773⟩,⟨(R u96 Z1656 96),(R Z6910 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2669 116),Z7523,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3847⟩⟩,⟨⟨⟨Z187,Z4867,Z187,Z187⟩,⟨(R Z1121 u54 54),(R Z6202 u74 74),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2032 48),Z7087,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),Z7817,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z379,Z5093,Z379,Z379⟩,⟨(R u89 Z1335 89),(R (R Z6550 u54 54) u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2261 48),(R Z7224 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5275,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z6786,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2409 48),Z7376,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3615⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5883,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u97 97),Z6936,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2726 113),(R (R Z7560 u54 54) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3872⟩⟩,⟨⟨⟨Z247,Z4927,Z247,Z247⟩,⟨Z1165,(R (R Z6276 u54 54) u118 118),Z1165,Z1165⟩,⟨(R (R Z2105 u9 9) u33 33),Z7129,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3133⟩,⟨⟨Z478,Z5140,Z478,Z478⟩,⟨(R u89 Z1398 89),(R (R Z6678 u54 54) u118 118),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2311,(R Z7269 u74 74),Z2311,Z2311⟩,Z3418⟩,⟨⟨Z677,Z5363,Z677,Z677⟩,⟨(R u32 Z1580 32),Z6826,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2465 48),Z7410,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3665⟩,⟨⟨(R u51 Z954 51),Z6002,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6981,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7615,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1028 116),Z6090,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1924,(R Z7039 u74 74),Z1924,Z1924⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7681 u54 54) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z298,Z5019,Z298,Z298⟩,⟨(R u32 Z1216 32),Z6354,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2168,Z7172,Z2168,Z2168⟩,(R Z3235 u55 55)⟩,⟨⟨Z548,Z5198,Z548,Z548⟩,⟨(R u96 Z1451 96),Z6736,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2345,Z7312,Z2345,Z2345⟩,Z3462⟩,⟨⟨Z740,Z5603,Z740,Z740⟩,⟨(R u96 Z1644 96),Z6881,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2515 113),(R (R Z7482 u54 54) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩⟩,⟨⟨⟨Z151,Z4817,Z151,Z151⟩,⟨Z1083,Z6158,Z1083,Z1083⟩,⟨(R (R Z2002 u35 35) u55 55),Z7066,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2999,Z7766,Z2999,Z2999⟩⟩,⟨⟨(R Z348 u67 67),Z5065,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1292 89),(R (R Z6431 u54 54) u118 118),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u99 Z2223 99),(R Z7203 u74 74),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3319⟩,⟨⟨Z590,Z5259,Z590,Z590⟩,⟨(R u89 Z1509 89),Z6765,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2386 112),Z7341,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5745,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,(R Z6916 u74 74),Z1723,Z1723⟩,⟨(R u116 Z2673 116),Z7529,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3858⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4878,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1127,(R Z6224 u74 74),Z1127,Z1127⟩,⟨(R u48 Z2048 48),Z7093,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3078 u52 52),Z7830,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z403,Z5103,Z403,Z403⟩,⟨(R u89 Z1342 89),Z6602,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2275 112),(R Z7231 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3372⟩,⟨⟨Z647,Z5287,Z647,Z647⟩,⟨(R u96 Z1548 96),Z6798,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2429 112),Z7382,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨Z923,(R (R Z5934 u54 54) u118 118),Z923,Z923⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6944,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u119 Z2821 119),(R (R Z7573 u54 54) u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3878⟩⟩,⟨⟨⟨Z267,Z4942,Z267,Z267⟩,⟨(R u119 Z1181 119),Z6302,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2110,Z7135,Z2110,Z2110⟩,Z3152⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5145,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1402 89),(R (R Z6688 u54 54) u118 118),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2315,(R Z7276 u74 74),Z2315,Z2315⟩,Z3433⟩,⟨⟨Z693,Z5422,Z693,Z693⟩,⟨(R u96 Z1600 96),Z6841,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R Z7418 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3688⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6022,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u116 Z1856 116),Z6999,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2921 113),(R (R Z7626 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4784,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1042,Z6106,Z1042,Z1042⟩,⟨Z1937,(R (R (R Z7048 u54 54) u74 74) u118 118),Z1937,Z1937⟩,⟨Z2985,Z7741,Z2985,Z2985⟩⟩,⟨⟨Z308,Z5031,Z308,Z308⟩,⟨(R u96 Z1232 96),(R (R Z6382 u54 54) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2183,(R Z7181 u74 74),Z2183,Z2183⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z560 u67 67),Z5213,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z6743 u54 54) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),Z7322,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3491⟩,⟨⟨Z747,Z5637,Z747,Z747⟩,⟨(R u96 Z1648 96),Z6891,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7493,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3826⟩⟩,⟨⟨⟨Z161,Z4849,Z161,Z161⟩,⟨(R Z1093 u81 81),(R Z6178 u74 74),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u99 Z2014 99),Z7070,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3031,Z7800,Z3031,Z3031⟩⟩,⟨⟨Z353,Z5069,Z353,Z353⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6462,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u99 Z2230 99),(R (R (R Z7210 u54 54) u74 74) u118 118),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3325⟩,⟨⟨Z616,Z5263,Z616,Z616⟩,⟨Z1516,Z6771,Z1516,Z1516⟩,⟨Z2399,(R (R Z7357 u54 54) u118 118),Z2399,Z2399⟩,Z3527⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5801,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6922,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7543,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4906,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z6238,Z1142,Z1142⟩,⟨(R u112 Z2064 112),(R (R Z7102 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,(R (R Z7847 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5107,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1380,Z6618,Z1380,Z1380⟩,⟨(R u112 Z2286 112),(R Z7237 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3385⟩,⟨⟨Z665,Z5304,Z665,Z665⟩,⟨(R u96 Z1558 96),Z6810,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2433 112),Z7395,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3635⟩,⟨⟨(R Z931 u81 81),(R Z5962 u74 74),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1833,Z6961,Z1833,Z1833⟩,⟨(R u119 Z2828 119),Z7594,(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4961,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1188,Z6311,Z1188,Z1188⟩,⟨(R Z2135 u97 97),Z7149,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3157⟩,⟨⟨Z519,Z5158,Z519,Z519⟩,⟨Z1411,Z6718,Z1411,Z1411⟩,⟨Z2329,(R (R (R Z7286 u54 54) u74 74) u118 118),Z2329,Z2329⟩,Z3439⟩,⟨⟨Z705,Z5479,Z705,Z705⟩,⟨(R u96 Z1604 96),Z6856,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R (R Z7429 u54 54) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3703⟩,⟨⟨Z989,Z6038,Z989,Z989⟩,⟨(R (R Z1892 u33 33) u53 53),Z7014,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2930 113),Z7645,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6122,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1955,Z7053,Z1955,Z1955⟩,⟨Z2991,Z7747,Z2991,Z2991⟩⟩,⟨⟨Z320,Z5050,Z320,Z320⟩,⟨(R u96 Z1241 96),Z6400,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2187 u74 74),(R Z7188 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z565,Z5236,Z565,Z565⟩,⟨Z1486,(R Z6748 u74 74),Z1486,Z1486⟩,⟨(R u48 Z2361 48),Z7329,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3498⟩,⟨⟨Z763,Z5712,Z763,Z763⟩,⟨(R u96 Z1652 96),Z6899,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7504,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3830⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4862,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1098,(R Z6186 u74 74),Z1098,Z1098⟩,⟨(R u119 Z2019 119),(R (R Z7077 u54 54) u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3038,(R (R Z7810 u54 54) u118 118),Z3038,Z3038⟩⟩,⟨⟨Z374,Z5073,Z374,Z374⟩,⟨Z1307,Z6486,Z1307,Z1307⟩,⟨(R u48 Z2247 48),(R Z7217 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3331⟩,⟨⟨Z622,Z5267,Z622,Z622⟩,⟨(R u32 Z1530 32),Z6778,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),Z7370,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨Z883,Z5843,Z883,Z883⟩,⟨Z1757,Z6929,Z1757,Z1757⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7549,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4914,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u118 118),Z6254,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u112 Z2073 112),(R (R Z7113 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3115⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5127,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1390 89),(R (R Z6636 u54 54) u118 118),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2302,(R Z7255 u74 74),Z2302,Z2302⟩,Z3397⟩,⟨⟨Z669,Z5318,Z669,Z669⟩,⟨(R u32 Z1574 32),Z6816,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),Z7403,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3654⟩,⟨⟨Z936,Z5978,Z936,Z936⟩,⟨(R u99 Z1845 99),Z6969,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7609,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z4734⟩⟩,⟨⟨⟨Z285,Z4984,Z285,Z285⟩,⟨(R u119 Z1192 119),Z6324,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2145,Z7155,Z2145,Z2145⟩,(R Z3182 u54 54)⟩,⟨⟨Z529,Z5172,Z529,Z529⟩,⟨(R u32 Z1430 32),(R (R Z6726 u54 54) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2334,Z7294,Z2334,Z2334⟩,Z3447⟩,⟨⟨(R Z720 u74 74),Z5511,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),Z6862,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),Z7450,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3710⟩,⟨⟨(R Z1015 u52 52),Z6050,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7020,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7662 u54 54) u118 118),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z4760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26727 ok26727)
