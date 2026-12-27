import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28315 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9297969744653746339864) (lf 2113540) (lf 2113540)) (node (lf 102816082665643) (lf 1071939182068416520) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432133) (lf 909811795312066586) (lf 14027432133) (lf 14027432133)) (lf 131407411798191)) (node (node (lf 43432789811215) (lf 7379508364282998194206) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450129) (lf 129750157590536) (lf 1450129) (lf 1450129)) (node (lf 119311307530437) (lf 7748398214159633039398) (lf 119311307530437) (lf 119311307530437)) (lf 115457138711704186097745982)) (node (node (lf 819742003801809030) (lf 129753177489416) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8389107757) (lf 78073513803790) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867210) (lf 1071950177990721578) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195179)) (node (node (lf 270367) (lf 945847192018108454) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 747680009300525078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 115456909148242) (lf 1925349) (lf 1925349)) (lf 3424633))) (node (node (node (lf 1351813) (lf 7526983236581629083676) (lf 1351813) (lf 1351813)) (node (lf 12684992683) (lf 1071946878649925640) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967755) (lf 7453232293481722200100) (lf 131405666967755) (lf 131405666967755)) (lf 8121131093)) (node (node (lf 7600842271574581174406) (lf 8043744273325080887326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 846777897163456660) (lf 7305604285601620901902) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12617996333166656897046) (lf 891803993872318502) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3318163)) (node (node (lf 972878685320454292) (lf 725162013311025172) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4228243487) (lf 738671710936793108) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 945863681672626244) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 99517413531813) (lf 107762945048644) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 7453376400973216923670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958119) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 8043564128240474112028) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318524510375) (lf 1062942977795899400) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 7453367401470543560740) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139653413519542)) (node (node (lf 46732801187861) (lf 8043618180232095678508) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282290327) (lf 7453250295785603809294) (lf 12282290327) (lf 12282290327)) (node (lf 5973385289) (lf 1071947978967466022) (lf 5973385289) (lf 5973385289)) (lf 3440913)) (node (node (lf 981886983818403978) (lf 882787998994300950) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 499761) (lf 909808496374530068) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 8560235114981610897478) (lf 6375989279) (lf 6375989279)) (lf 3260747)) (node (node (lf 100617059360903) (lf 115457378910290) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 1071939182874443798) (lf 128107668906181) (lf 128107668906181)) (lf 16712016041) (lf 6862900443329807499280))) (node (node (node (lf 13624500363) (lf 8043708243428550230044) (lf 13624500363) (lf 13624500363)) (node (lf 8781442908838841073806) (lf 108859839004680) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399313) (lf 909817292870205476) (lf 14027399313) (lf 14027399313)) (lf 8255135803)) (node (node (lf 47830836387863) (lf 9371927876426256826426) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624059232283) (lf 8560199055398266290190) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 7748542331546732412970) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 34636696870935) (lf 1062938033081122842) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630403) (lf 7305604289999667413014) (lf 1630403) (lf 1630403)) (node (lf 729169) (lf 8781695125257353756746) (lf 729169) (lf 729169)) (lf 3514795)) (node (node (lf 128104447402149) (lf 1062927584632881160) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 765696606833295386) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980484269) (lf 6862891440528599253016)))) (node (node (node (node (lf 1138823) (lf 8043618169236979400728) (lf 1138823) (lf 1138823)) (node (lf 129205167022219) (lf 1044919782924828680) (lf 129205167022219) (lf 129205167022219)) (node (lf 15906480325) (lf 8781695098869074690074) (lf 15906480325) (lf 15906480325)) (lf 16040960209)) (node (node (lf 1216014782356914191) (lf 7527109338470707314718) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1523892) (lf 8188231688) (lf 1523892) (lf 1523892)) (node (lf 117112149942421) (lf 765703204305715238) (lf 117112149942421) (lf 117112149942421)) (lf 1056895)) (node (node (lf 963870386419851398) (lf 725160913396727822) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107357) (lf 7231817312605183361044) (lf 12685107357) (lf 12685107357)) (node (lf 990912328639266970) (lf 8560181070686570725444) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326251)) (node (node (lf 1319071) (lf 91270270631974) (lf 1319071) (lf 1319071)) (node (lf 1468220762757857351) (lf 7453250300183650320406) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 128658297356482) (lf 127551537053800) (lf 128658297356482) (lf 128658297356482)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 9297870667660967264284) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 882796790993436680) (lf 12684992677) (lf 12684992677)) (node (lf 122609439695047) (lf 747687705881919524) (lf 122609439695047) (lf 122609439695047)) (lf 68727597867061)) (node (node (lf 10035389090458612408334) (lf 7379481348182792060968) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639143) (lf 7231862345302922264590) (lf 12416639143) (lf 12416639143)) (node (lf 14564384967) (lf 909818392381833254) (lf 14564384967) (lf 14564384967)) (lf 3449251)) (node (node (lf 50031738724379) (lf 765700457271476244) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 747678909788897300) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 1044942873474957380) (lf 14832804045) (lf 14832804045)) (lf 3293509)) (node (node (lf 810742502202318980) (lf 1062958374515998790) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535120453641) (lf 8781541974282720559126) (lf 44535120453641) (lf 44535120453641)) (lf 1892519) (lf 1135026965952036954))) (node (node (node (lf 9740061028098951421956) (lf 8043600157037493141532) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403519221927) (lf 891820483057057800) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465225) (lf 882795694703280164) (lf 5436465225) (lf 5436465225)) (lf 113643749955257345633878072)) (node (node (lf 10182981059645553156100) (lf 8043708253324154880046) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639513) (lf 8781415869095107444750) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 7748515309948968140842) (lf 8120901657) (lf 8120901657)) (lf 3277077)) (node (node (lf 10478164982626875818004) (lf 1062938032812687382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564861) (lf 8781596016378737475604) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 945864781586907206) (lf 17114587355) (lf 17114587355)) (lf 3359055)) (node (node (lf 1035927981128999046) (lf 127554154299496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874766045382) (lf 7453223280784909303834) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16040960235) (lf 8043537100045640073232))) (node (node (node (lf 11611119761) (lf 9298140883638609985564) (lf 11611119761) (lf 11611119761)) (node (lf 3288719377) (lf 111058459639816) (lf 3288719377) (lf 3288719377)) (node (lf 6107603027) (lf 945846089486581796) (lf 6107603027) (lf 6107603027)) (lf 68727732019261)) (node (node (lf 1252047977422454807) (lf 88520215609352) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 8707809036785230168078) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 909820591405088810) (lf 67626341195803) (lf 67626341195803)) (lf 3178789)) (node (node (lf 86441664369572614550798350) (lf 747687708901818404) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 6125057705276382412822) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 1062960570519355466) (lf 1827037) (lf 1827037)) (lf 3309929)) (node (node (lf 828759099802173604) (lf 765693303332175880) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535388921925) (lf 7748515301152875118618) (lf 44535388921925) (lf 44535388921925)) (lf 1957999) (lf 6715326495137909162008)))) (node (node (node (node (lf 1089541) (lf 9371873814539030609944) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422538) (lf 747687700647411720) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 44535523139655) (lf 1062934182240288794) (lf 44535523139655) (lf 44535523139655)) (lf 130857723298000)) (node (node (lf 113809185431687) (lf 8043618172535514284062) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 666610818363850766) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 8707745999584586399782) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 882794047180668942) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 693635714663006228) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 891820486546735172) (lf 6241869901) (lf 6241869901)) (lf 3359031)) (node (node (lf 1351717) (lf 945849391041364010) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 7305793441184017317910) (lf 118211393167559) (lf 118211393167559)) (lf 15906676933) (lf 3416479))) (node (node (node (lf 11208417415) (lf 7379454319987958022172) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 1044926379994693640) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7453250307880231714852) (lf 122609439694991) (lf 122609439694991)) (lf 17114800311)) (node (node (lf 14026940559) (lf 8043618178033072422952) (lf 14026940559) (lf 14026940559)) (node (lf 12416639143) (lf 8560027918612425900046) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631447) (lf 945847189400862758) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 1270064576834289691) (lf 945844442366623764) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292319) (lf 765693308298412052) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 1071964471239229508) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 1026919682631049348) (lf 945866983227408458) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485877768) (lf 8781559988681230073878) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 197919140020264) (lf 7379382255796850196496))) (node (node (node (lf 1269899) (lf 7822257242551085383708) (lf 1269899) (lf 1269899)) (node (lf 131403384971431) (lf 1071964470836232200) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448525) (lf 8560181053094384680996) (lf 14027448525) (lf 14027448525)) (lf 136904768684216)) (node (node (lf 117110136283269) (lf 8043618185729653817398) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622839) (lf 882783600075374606) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 882798993640816682) (lf 14564384921) (lf 14564384921)) (lf 3408153)) (node (node (lf 103914386186389) (lf 738678859909857306) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548473) (lf 1044916485598543892) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 8781713137456840015942) (lf 14967038111) (lf 14967038111)) (lf 3424599)) (node (node (lf 57727112241189) (lf 666610811518697480) (lf 57727112241189) (lf 57727112241189)) (node (lf 181424653697099) (lf 738675009471676442) (lf 181424653697099) (lf 181424653697099)) (lf 16040943787) (lf 8043618164838932889616))) (node (node (node (lf 774704907479498884) (lf 8043537107742221467678) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 11879702697) (lf 1071972167417741320) (lf 11879702697) (lf 11879702697)) (node (lf 117661972979906) (lf 1044925281691566116) (lf 117661972979906) (lf 117661972979906)) (lf 114852675792886373586534460)) (node (node (lf 100615985504407) (lf 90170758299656) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295844155546) (lf 8707908115977032499214) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 67626072629275) (lf 945849388424118314) (lf 67626072629275) (lf 67626072629275)) (lf 3326245)) (node (node (lf 122606218076303) (lf 909817295487451172) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857246212) (lf 7748371183765775745046) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810649) (lf 8707908153360427843666) (lf 1810649) (lf 1810649)) (lf 3244399)) (node (node (lf 1044936280432255140) (lf 945837291111350280) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12249124504285802504260) (lf 7453376403172240179226) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 16040943823) (lf 8043492068447412797464)))) (node (node (node (node (lf 2483200005) (lf 6420178592157042720796) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865974057410596) (lf 909817289648668680) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 61028197556239) (lf 84670583570458) (lf 61028197556239) (lf 61028197556239)) (lf 1007733)) (node (node (lf 6420178585566483398790) (lf 7600959365160463040542) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058197) (lf 675618017215954958) (lf 12685058197) (lf 12685058197)) (node (lf 990910679573102740) (lf 8560181054193896308774) (lf 990910679573102740) (lf 990910679573102740)) (lf 3252619)) (node (node (lf 828750302635278484) (lf 1044923633766301710) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4228341807) (lf 7453223277486374420500) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 8781560013969997512772) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 1315079681447624741) (lf 891820489163980868) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486466157489772093634) (lf 8707745990788493377558) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040927463) (lf 3539325))) (node (node (node (lf 13745036271621) (lf 9297933718055750565916) (lf 13745036271621) (lf 13745036271621)) (node (lf 61026049810471) (lf 882798990016725000) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 8781415881189735350308) (lf 131405532684431) (lf 131405532684431)) (lf 139654621610198)) (node (node (lf 15944596496389) (lf 9298059825442386935848) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282290327) (lf 8560036925811680657422) (lf 12282290327) (lf 12282290327)) (node (lf 14967038103) (lf 1044926381203193894) (lf 14967038103) (lf 14967038103)) (lf 3211535)) (node (node (lf 120409073901723) (lf 738678859641421846) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 882786898610257940) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 8560199086184591867974) (lf 6376087583) (lf 6376087583)) (lf 3490121)) (node (node (lf 161631296618535) (lf 1044950573076250706) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147973) (lf 1044917584707518486) (lf 128106595147973) (lf 128106595147973)) (lf 15638241449) (lf 6862891436130552741904))) (node (node (node (lf 11476787339) (lf 9297996768450533867548) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 945864778902454280) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 7748542328248197529636) (lf 14027432137) (lf 14027432137)) (lf 68727731871803)) (node (node (lf 954862087250813060) (lf 8043735281518988918842) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416524441) (lf 8707754993589701623822) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 8707755008982864412714) (lf 16711885001) (lf 16711885001)) (lf 3277083)) (node (node (lf 14832345237) (lf 891801247240732698) (lf 14832345237) (lf 14832345237)) (node (lf 1515681) (lf 1071938083362816020) (lf 1515681) (lf 1515681)) (node (lf 778333) (lf 108859839381574) (lf 778333) (lf 778333)) (lf 3408225)) (node (node (lf 89464347826477860678582280) (lf 882783596853706760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129207314784459) (lf 7305676349792728727578) (lf 129207314784459) (lf 129207314784459)) (lf 1639378441399271468) (lf 8043681215233716191248))) (node (node (node (lf 918828892453683332) (lf 8043555122140730982430) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 11879686289) (lf 1071984262045827080) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 1071946879455838244) (lf 64327135158341) (lf 64327135158341)) (lf 139104060407996)) (node (node (lf 100615985488007) (lf 108862456250376) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1062927585170522126) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 1044928580226449450) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 8191210140627843104918) (lf 90170758955044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 7231871356900223533078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 1062964968565866578) (lf 1777825) (lf 1777825)) (lf 3482023)) (node (node (lf 1342104577880981547) (lf 738672804676943880) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130305886871749) (lf 8781541976481743814682) (lf 130305886871749) (lf 130305886871749)) (lf 17114718383) (lf 7379481339386699038744))))) (node (node (node (node (node (lf 1106053) (lf 7527091320773662916632) (lf 1106053) (lf 1106053)) (node (lf 102815948431499) (lf 738675003700232200) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906513101) (lf 8781596019677272358938) (lf 15906513101) (lf 15906513101)) (lf 140203773255855)) (node (node (lf 43433863553039) (lf 6863008537417445982238) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550856885) (lf 129750560243720) (lf 12550856885) (lf 12550856885)) (node (lf 119311307530389) (lf 8560054953404329705510) (lf 119311307530389) (lf 119311307530389)) (lf 17114718431)) (node (node (lf 963857191877664902) (lf 130852689133576) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107741) (lf 7231799298206673846292) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 93466676592682) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244331)) (node (node (lf 270365) (lf 1044926383820439590) (lf 270365) (lf 270365)) (node (lf 8412670170696942895236) (lf 747680009703178262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 1062977063193772136) (lf 1876163) (lf 1876163)) (lf 3449251))) (node (node (node (lf 1613957) (lf 7600770212876601507868) (lf 1613957) (lf 1613957)) (node (lf 15906218155) (lf 90167738400776) (lf 15906218155) (lf 15906218155)) (node (lf 114912858300559) (lf 7748380198661611896868) (lf 114912858300559) (lf 114912858300559)) (lf 8121131061)) (node (node (lf 1187857) (lf 9150566932148176764958) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8781343811501069385742) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8560199068592405823526) (lf 119311441748167) (lf 119311441748167)) (lf 3326211)) (node (node (lf 1269787) (lf 725164212334313492) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 7231871355800711905300) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 945863682075279428) (lf 14832853197) (lf 14832853197)) (lf 3178821)) (node (node (lf 125905692598437) (lf 909835987185123398) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 7748524306153106620438) (lf 1646665) (lf 1646665)) (lf 16040911047) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 6862999529118679597084) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524510351) (lf 1071950177184858120) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 7748515306650433257508) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2039929)) (node (node (lf 10182836931263069331460) (lf 7379508373079091216430) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825655833) (lf 7748398200965493506062) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 91267653337126) (lf 8120901717) (lf 8120901717)) (lf 3457297)) (node (node (lf 981886983952621706) (lf 891801246972297238) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466993) (lf 909808496777183252) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 8707809067571555745862) (lf 8523603999) (lf 8523603999)) (lf 3293515)) (node (node (lf 819750800968704134) (lf 115456908869665) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 972891882211819716) (lf 82471560314902) (lf 972891882211819716) (lf 972891882211819716)) (lf 15638012073) (lf 7379409277394614468624))) (node (node (node (lf 13758734475) (lf 8043735265026314502172) (lf 13758734475) (lf 13758734475)) (node (lf 8781505959783715651726) (lf 945866977925742600) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712273) (lf 8560235096289913225252) (lf 1712273) (lf 1712273)) (lf 68727732084845)) (node (node (lf 47832447000599) (lf 10805583880) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 909805197839646734) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398212635) (lf 8560199070791429079082) (lf 51133398212635) (lf 51133398212635)) (lf 3490077)) (node (node (lf 52228882915351) (lf 1071945232335880218) (lf 52228882915351) (lf 52228882915351)) (node (lf 1663171) (lf 8781343815899115896854) (lf 1663171) (lf 1663171)) (node (lf 1056857) (lf 1044946172009840714) (lf 1056857) (lf 1056857)) (lf 3539297)) (node (node (lf 128104984289447) (lf 78073110315016) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058123378647646346) (lf 765696607235948570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906480301) (lf 7379400274593406222360)))) (node (node (node (node (lf 1597575) (lf 7822320290746845429784) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 1071941381091704840) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15906611405) (lf 1044919783730774042) (lf 15906611405) (lf 15906611405)) (lf 16040960177)) (node (node (lf 1216014783430656015) (lf 7600896314765679738910) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1523894) (lf 6051198666989325418510) (lf 1523894) (lf 1523894)) (node (lf 119311307415701) (lf 7453367402570055188518) (lf 119311307415701) (lf 119311307415701)) (lf 1056893)) (node (node (lf 1253401) (lf 725164211931660302) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 7305604288900155785236) (lf 16980091067) (lf 16980091067)) (node (lf 999919527894007962) (lf 8707755023276515573828) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391789)) (node (node (lf 1319069) (lf 882798996258062378) (lf 1319069) (lf 1319069)) (node (lf 179225630408775) (lf 8707628897198181531670) (lf 179225630408775) (lf 179225630408775)) (node (lf 15906709733) (lf 129750560309356) (lf 15906709733) (lf 15906709733)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 9371657643955939688476) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 891803990382395400) (lf 15906218149) (lf 15906218149)) (node (lf 131405532717255) (lf 747687706284572708) (lf 131405532717255) (lf 131405532717255)) (lf 66528305913909)) (node (node (lf 82209907429036952849072136) (lf 7379508369780556333096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639127) (lf 7305649321597894688782) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 8560235097389424853030) (lf 119311441649815) (lf 119311441649815)) (lf 3482023)) (node (node (lf 50031738740763) (lf 882794047583322132) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 747678910191550484) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 1044942873877610564) (lf 16980353237) (lf 16980353237)) (lf 3342661)) (node (node (lf 1026919682631073957) (lf 1071965573770756166) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933166964745) (lf 891795197376643094) (lf 48933166964745) (lf 48933166964745)) (lf 15503777959) (lf 5756068777307456864272))) (node (node (node (lf 9740205143287027277828) (lf 7379535384781250838556) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 131403519221903) (lf 909834881834975240) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465169) (lf 882795695105933348) (lf 5436465169) (lf 5436465169)) (lf 16712016089)) (node (node (lf 99516071190661) (lf 8043618184630142189620) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 765690009763528718) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 8560172049193664806954) (lf 14564384981) (lf 14564384981)) (lf 3326229)) (node (node (lf 10478164998020239958042) (lf 1071945232067444758) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564857) (lf 945837293393559572) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 8781695123058330501190) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 1035927981531652230) (lf 129753177555052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874766045380) (lf 7748371185964799000602) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 15906726091) (lf 7379481334988652527632))) (node (node (node (lf 13758734481) (lf 9371927859933582409756) (lf 13758734481) (lf 13758734481)) (node (lf 3288702993) (lf 111058862293000) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 945846089889234980) (lf 6107619411) (lf 6107619411)) (lf 68727329366077)) (node (node (lf 1252047979033067543) (lf 88520618311688) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325099) (lf 8781596013080202592270) (lf 12819325099) (lf 12819325099)) (node (lf 67626072694859) (lf 8560235099588448108586) (lf 67626072694859) (lf 67626072694859)) (lf 3195173)) (node (node (lf 86441664369572614550765582) (lf 765702107411333156) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 42336097181701) (lf 7231862349700968775702) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827033) (lf 1062960570922008650) (lf 1827033) (lf 1827033)) (lf 3342697)) (node (node (lf 1044931881915957412) (lf 882786895388639240) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 51132458688581) (lf 8707745992987516633114) (lf 51132458688581) (lf 51132458688581)) (lf 201218077605934) (lf 6862900447727854010392)))) (node (node (node (node (lf 1409359877) (lf 9372080980121890029592) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 765702099425329160) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 1062934182642941978) (lf 52232104534087) (lf 52232104534087)) (lf 130857723101360)) (node (node (lf 96217938911367) (lf 9150422816960100646942) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622757) (lf 6051207674188580175886) (lf 12416622757) (lf 12416622757)) (node (lf 990910679573217428) (lf 8781532975879558823974) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 891801246435426318) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 6125057704176870785044) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 7748542345840383574084) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 29140078370853) (lf 1044928582843695146) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986823) (lf 7453367393773962166294) (lf 113812943986823) (lf 113812943986823)) (lf 15906676901) (lf 3441021))) (node (node (node (lf 13355901063) (lf 8043537106642709839900) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 1071947978161569800) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 7748398213060121411620) (lf 131405532717199) (lf 131405532717199)) (lf 16711868599)) (node (node (lf 14027202705) (lf 7600959370658021179432) (lf 14027202705) (lf 14027202705)) (node (lf 12819292327) (lf 738668411999256590) (lf 12819292327) (lf 12819292327)) (node (lf 14430134471) (lf 8707908129171172032550) (lf 14430134471) (lf 14430134471)) (lf 3211529)) (node (node (lf 102815008792731) (lf 1044923634168954900) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 765693308701065236) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 1071964471641882692) (lf 6376087639) (lf 6376087639)) (lf 3293511)) (node (node (lf 1368103) (lf 1044946175029739594) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 945838392905187350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1621361843598065704) (lf 8043465042451602014224))) (node (node (node (lf 1400971) (lf 7896044218846057807900) (lf 1400971) (lf 1400971)) (node (lf 105015105904783) (lf 107759924707336) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 8781541981979301953572) (lf 14027448521) (lf 14027448521)) (lf 8523849851)) (node (node (lf 810733705035423876) (lf 8043681238323460374586) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416622761) (lf 882783600478027790) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 7453376411968333201450) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 12684861595) (lf 747686059164614682) (lf 12684861595) (lf 12684861595)) (node (lf 1548465) (lf 1062930883705405460) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 1062958371496099910) (lf 17114587343) (lf 17114587343)) (lf 3539287)) (node (node (lf 57727112241161) (lf 693632409685573640) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459003467) (lf 7305658335394219212826) (lf 181425459003467) (lf 181425459003467)) (lf 15772246187) (lf 7600959357463881646096))) (node (node (node (lf 918820095555354756) (lf 9297915704756752678942) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 11879702673) (lf 115456506216456) (lf 11879702673) (lf 11879702673)) (node (lf 119860996235458) (lf 1062939679798427684) (lf 119860996235458) (lf 119860996235458)) (lf 16980476124)) (node (node (lf 118208171548823) (lf 91270269943816) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 8781695092272004923406) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 8707908131370195288106) (lf 121510733439179) (lf 121510733439179)) (lf 3162407)) (node (node (lf 122606218043535) (lf 945846092506480676) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 8560027923010472411158) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 1044950570056351826) (lf 1810641) (lf 1810641)) (lf 3285391)) (node (node (lf 1400875) (lf 1071938082556772360) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 7748524308352129875994) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791) (lf 6641584554839210524696)))) (node (node (node (node (lf 4630683653) (lf 6641539521041959993372) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 945846087204503560) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197523471) (lf 6272640672762163413028) (lf 61028197523471) (lf 61028197523471)) (lf 958547)) (node (node (lf 7600770206283894702214) (lf 8043681222930297585694) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148056213) (lf 675618017618608142) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 8707755006783841157158) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 972865490711134356) (lf 1062938032275816462) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228341791) (lf 7748371182666264117268) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 909834884653596740) (lf 8389369933) (lf 8389369933)) (lf 3473729)) (node (node (lf 1315075283132653572) (lf 909834887673495620) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7896134315035445444742) (lf 8781532967083465801750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1908967) (lf 3359103))) (node (node (node (lf 40133315338245) (lf 6715398554930970476572) (lf 40133315338245) (lf 40133315338245)) (node (lf 61026049810447) (lf 891806189405683720) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 765702104391434276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139654621610166)) (node (node (lf 29139004497941) (lf 9371846801737359360040) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499303) (lf 747675611254013966) (lf 1499303) (lf 1499303)) (node (lf 14430036119) (lf 1062940779310055462) (lf 14430036119) (lf 14430036119)) (lf 3244303)) (node (node (lf 837756402579759242) (lf 747686058896179222) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516157) (lf 882786899012911124) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 8781560015069509140550) (lf 8523604055) (lf 8523604055)) (lf 3162443)) (node (node (lf 161631833489447) (lf 1071972170840522834) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035271) (lf 8781713111068560949270) (lf 128107132035271) (lf 128107132035271)) (lf 136904835899593) (lf 7379400270195359711248))) (node (node (node (lf 13624270987) (lf 9371783744745506291740) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 1062958370958917640) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712333) (lf 8560199067492894195748) (lf 1712333) (lf 1712333)) (lf 8523833435)) (node (node (lf 954862087519248516) (lf 8043744288718243676218) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622825) (lf 891790799330131982) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 8781541985277836836906) (lf 14564270233) (lf 14564270233)) (lf 3375389)) (node (node (lf 8117414157133615939732) (lf 909815645750247450) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1450145) (lf 81372048687124) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 8781596046065551425610) (lf 778329) (lf 778329)) (lf 3440993)) (node (node (lf 89464347826477860678565896) (lf 891790796242665480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410282221707) (lf 7748398207562563272730) (lf 120410282221707) (lf 120410282221707)) (lf 15906726061) (lf 8043708236831480463376))) (node (node (node (lf 918828892453732484) (lf 6862972508620426952734) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1450157) (lf 127551134302216) (lf 1450157) (lf 1450157)) (node (lf 46734814781461) (lf 90168141709348) (lf 46734814781461) (lf 46734814781461)) (lf 2089087)) (node (node (lf 118208171532423) (lf 111061479538696) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1062927585573175310) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 1062942978333311018) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)) (node (node (lf 8191210140627843104910) (lf 90170759004196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 7305658333195195957270) (lf 117111747289221) (lf 117111747289221)) (node (lf 1712289) (lf 1062964968968519762) (lf 1712289) (lf 1712289)) (lf 3252619)) (node (node (lf 163830319906859) (lf 882787994900283400) (lf 163830319906859) (lf 163830319906859)) (node (lf 13758980293) (lf 891797396399898650) (lf 13758980293) (lf 13758980293)) (lf 16040714415) (lf 7600842268271616311320))))) (node (node (node (node (node (lf 1138821) (lf 7379535382582227583000) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 882790193923571720) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960629957) (lf 945840591928442906) (lf 130306960629957) (lf 130306960629957)) (lf 9372022478413690945710)) (node (node (lf 43433863667727) (lf 8043600158137004769310) (lf 43433863667727) (lf 43433863667727)) (node (lf 12483739828) (lf 130849669234696) (lf 12483739828) (lf 12483739828)) (node (lf 121510330785989) (lf 8707628905994274553894) (lf 121510330785989) (lf 121510330785989)) (lf 17114718399)) (node (node (lf 963870386419859607) (lf 10805477384) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 675621316153491476) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 7453376426261984362564) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260715)) (node (node (lf 270361) (lf 1062940782329954342) (lf 270361) (lf 270361)) (node (lf 8412670172895966150788) (lf 7231889371298733047830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1062977063596425320) (lf 1925351) (lf 1925351)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 8043492070646436053020) (lf 11074183301) (lf 11074183301)) (node (lf 11879686309) (lf 90168141053960) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967751) (lf 8707610890496253411364) (lf 131405666967751) (lf 131405666967751)) (lf 8389566517)) (node (node (lf 44533509398537) (lf 9298140884738121613342) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772698647) (lf 6125057700878335901710) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 8781559997477323096102) (lf 14564384979) (lf 14564384979)) (lf 3350935)) (node (node (lf 32437673631771) (lf 738678859507204116) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 7305658332095684329492) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 8707908145663846449220) (lf 16980353243) (lf 16980353243)) (lf 3195205)) (node (node (lf 99517145063557) (lf 945864784204152902) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 8560181045397803286550) (lf 57729259987013) (lf 57729259987013)) (lf 16040911015) (lf 981891931620196380))) (node (node (node (lf 40134926016521) (lf 9297969746852769595420) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403519221931) (lf 93466273333256) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092016033906830) (lf 8560172045895129923620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872528070710125068344)) (node (node (lf 10182981046451145187332) (lf 8043618181331607306286) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825541145) (lf 8560054940210190172174) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 7305793452179133595690) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 1286173) (lf 909815645481811990) (lf 1286173) (lf 1286173)) (node (lf 1056817) (lf 8560235087493820203028) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 8781596043866528170054) (lf 14967070935) (lf 14967070935)) (lf 3342667)) (node (node (lf 1035927981531660455) (lf 115459526443090) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044949476249747652) (lf 7231862351899992031258) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 136904835670185) (lf 8043492064049366286352))) (node (node (node (lf 10537279621) (lf 8043744272225569259548) (lf 10537279621) (lf 10537279621)) (node (lf 8781505959783715618958) (lf 1044946171204288520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 8707809048879858073636) (lf 1728595) (lf 1728595)) (lf 68727732084829)) (node (node (lf 47832447049751) (lf 88520216551438) (lf 47832447049751) (lf 47832447049751)) (node (lf 67623924883483) (lf 909805198242299918) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978075) (lf 8781559999676346351658) (lf 67626206978075) (lf 67626206978075)) (lf 3359007)) (node (node (lf 52228882915343) (lf 88521021751322) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 693636813771980822) (lf 1728707) (lf 1728707)) (node (lf 1056849) (lf 1044946172412493898) (lf 1056849) (lf 1056849)) (lf 3178857)) (node (node (lf 128105521160359) (lf 78073512968200) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 7305793443383040573466) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104127393965) (lf 8043483061248158040088)))) (node (node (node (node (lf 1597579) (lf 9298059816646293913624) (lf 1597579) (lf 1597579)) (node (lf 1053937981860438154) (lf 84670180179976) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898132676) (lf 1044919784133427226) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040927441)) (node (node (lf 1216014783430770703) (lf 7822257243650597011486) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482805) (lf 7231790287708884205582) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 7748515307749944885286) (lf 121510330671253) (lf 121510330671253)) (lf 1056889)) (node (node (lf 13745439023113) (lf 738678859104550926) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 8781343814799604269076) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 8781541999571487998020) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 1319065) (lf 891806195512819754) (lf 1319065) (lf 1319065)) (node (lf 179226167279687) (lf 8781415873493153955862) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241477) (lf 130850071937134) (lf 15638241477) (lf 15638241477)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 6641584557038233780252) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 909818389160312840) (lf 15906349229) (lf 15906349229)) (node (lf 113813078204559) (lf 7231889378995314442276) (lf 113813078204559) (lf 113813078204559)) (lf 68727329169461)) (node (node (lf 10035389090458612408328) (lf 7822230227550390878248) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1515703) (lf 7453223274187839537166) (lf 1515703) (lf 1515703)) (node (lf 122609976631495) (lf 8707809049979369701414) (lf 122609976631495) (lf 122609976631495)) (lf 3514795)) (node (node (lf 1270046982769180699) (lf 891801246838079508) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325179) (lf 7231889370199221420052) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 1062957271984472132) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 1026915284316102788) (lf 108862456627270) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259986953) (lf 891795197779296278) (lf 57729259986953) (lf 57729259986953)) (lf 1908841) (lf 5829855753602429288464))) (node (node (node (lf 9740205152083657170948) (lf 7527109337371195686940) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015105904807) (lf 945863679390810120) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448785) (lf 7453376408669798318116) (lf 5436448785) (lf 5436448785)) (lf 16712016057)) (node (node (lf 117110136316053) (lf 9150539922645040398388) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 765690010166181902) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 8781532978078582079530) (lf 14564384969) (lf 14564384969)) (lf 3211543)) (node (node (lf 10478164998020239958036) (lf 88520753315862) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564849) (lf 945837293796212756) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 1044943972986585158) (lf 14967038159) (lf 14967038159)) (lf 3424597)) (node (node (lf 1384489) (lf 129753177604204) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8560027925209495666714) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 7600842263873569800208))) (node (node (node (lf 13758734469) (lf 6862945487022662680606) (lf 13758734469) (lf 13758734469)) (node (lf 3288670225) (lf 1044950569250865160) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 8781695104366632828964) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658288700)) (node (node (lf 1252047979033116695) (lf 88520752545800) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325083) (lf 945833994858676238) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 8781596028473365381162) (lf 50033349713947) (lf 50033349713947)) (lf 3227941)) (node (node (lf 87421577519247) (lf 882795697723179044) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459208065542299652) (lf 7305649325995941199894) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827025) (lf 1071967770176766026) (lf 1827025) (lf 1827025)) (lf 3244397)) (node (node (lf 1044936279962468516) (lf 891794094777597960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 882790197145141274) (lf 59928551710789) (lf 59928551710789)) (lf 1648386740299874350) (lf 7379409281792660979736)))) (node (node (node (node (lf 2483101701) (lf 6198817663272125448220) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 882795691481792520) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 1071941381495046170) (lf 61028197556295) (lf 61028197556295)) (lf 130857454665904)) (node (node (lf 113810124955783) (lf 9297996769550045495326) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622741) (lf 6272568603073497448462) (lf 12416622741) (lf 12416622741)) (node (lf 972894631594852500) (lf 882796794214907942) (lf 972894631594852500) (lf 972894631594852500)) (lf 3219847)) (node (node (lf 84628054252200188107194376) (lf 909815644944941070) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 6272631656766815633428) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 8560199085085080240196) (lf 6241869853) (lf 6241869853)) (lf 3375425)) (node (node (lf 24741763391493) (lf 93469293838378) (lf 24741763391493) (lf 24741763391493)) (node (lf 118210990497927) (lf 7748515298953851863062) (lf 118210990497927) (lf 118210990497927)) (lf 15369543845) (lf 3473789))) (node (node (node (lf 13356032135) (lf 6862963500321660567580) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 91267250044936) (lf 61026184060967) (lf 61026184060967)) (node (lf 131406606491847) (lf 8560054952304818077732) (lf 131406606491847) (lf 131406606491847)) (lf 17114521783)) (node (node (lf 936845490254913678) (lf 7822320299542938452008) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819292311) (lf 738668412401909774) (lf 12819292311) (lf 12819292311)) (node (lf 118211661586583) (lf 8781695105466144456742) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 120407194837147) (lf 1071945231933227028) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 7748515297854340235284) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 107760327753796) (lf 6376087631) (lf 6376087631)) (lf 3342663)) (node (node (lf 30239724216359) (lf 111061479882826) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 945838393307840534) (lf 114912455614661) (lf 114912455614661)) (lf 16712016101) (lf 5829873768000938803216))) (node (node (node (lf 1663115) (lf 8043618171436002656284) (lf 1663115) (lf 1663115)) (node (lf 131404458746027) (lf 107760327360520) (lf 131404458746027) (lf 131404458746027)) (node (lf 1712335) (lf 891802893958037540) (lf 1712335) (lf 1712335)) (lf 69827377979483)) (node (node (lf 954848893111279748) (lf 8043699252721969889338) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416622745) (lf 7748524301755060109326) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 7748524317148222898218) (lf 16711885013) (lf 16711885013)) (lf 3522841)) (node (node (lf 14832345243) (lf 765700457674129434) (lf 14832345243) (lf 14832345243)) (node (lf 1548449) (lf 1062930884108058644) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 1062958371898753094) (lf 14966972575) (lf 14966972575)) (lf 3318163)) (node (node (lf 26940786647049) (lf 738668406630367240) (lf 26940786647049) (lf 26940786647049)) (node (lf 181425459019851) (lf 747682208323780634) (lf 181425459019851) (lf 181425459019851)) (lf 1071986469458493610) (lf 7822320286348798918672))) (node (node (node (lf 918828891648376964) (lf 9371702681051725103134) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 1450159) (lf 115456908869640) (lf 1450159) (lf 1450159)) (node (lf 119861130453186) (lf 1062939680201080868) (lf 119861130453186) (lf 119861130453186)) (lf 16980476092)) (node (node (lf 100615582834823) (lf 93469293232136) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124061) (lf 1044913186661007374) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 8781695107665167712298) (lf 121510733439131) (lf 121510733439131)) (lf 3211559)) (node (node (lf 7010483411371519295630) (lf 1044925284308811812) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 112713432342661) (lf 738672810045767702) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 1044950570459005010) (lf 1810593) (lf 1810593)) (lf 3309935)) (node (node (lf 32438747504683) (lf 81371645247496) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 8560181047596826542106) (lf 14027432139) (lf 14027432139)) (lf 16040911023) (lf 8043537104443686584344)))) (node (node (node (node (lf 4630814725) (lf 6862900449926877265948) (lf 4630814725) (lf 4630814725)) (node (lf 11879686315) (lf 1044925280483049480) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929432590) (lf 7231871364596804927524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1007699)) (node (node (lf 7600842263877932630150) (lf 8043699237328807100446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 6051225688587089690638) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8781541983078813581350) (lf 48934106488855) (lf 48934106488855)) (lf 3285391)) (node (node (lf 7969822190145161576596) (lf 88520216444942) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 8781388850795878055956) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 909834885056249924) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 1315079681179164676) (lf 1044942876494856260) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8486430125394151096454) (lf 882787998121885718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257863) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 6862972507520915324956) (lf 40133852209157) (lf 40133852209157)) (node (lf 61027123585063) (lf 909820588183601160) (lf 61027123585063) (lf 61027123585063)) (node (lf 8191291231262545068174) (lf 765702104794087460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139654621479094)) (node (node (lf 46731190542357) (lf 9298086847040151207976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499287) (lf 747675611656667150) (lf 1499287) (lf 1499287)) (node (lf 8191327264458147414166) (lf 1062940779712708646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293455)) (node (node (lf 981871590655615114) (lf 765700457405693974) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516153) (lf 891794097865015316) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 909835984165224518) (lf 6376054815) (lf 6376054815)) (lf 3195211)) (node (node (lf 161631833538599) (lf 115456506216481) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906183) (lf 1062931983217033238) (lf 128107668906183) (lf 128107668906183)) (lf 136904835899561) (lf 8043483056850111528976))) (node (node (node (lf 11476885643) (lf 8043681221830785957916) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1071965570347876360) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 8781559996377811468324) (lf 14027432081) (lf 14027432081)) (lf 8523833403)) (node (node (lf 1237015) (lf 9150566947541339553850) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 891790799732785166) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 891806192492920874) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 1302559) (lf 945844442769276954) (lf 1302559) (lf 1302559)) (node (lf 855787295642878112) (lf 6051225692985136201750) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 778321) (lf 945866980207509578) (lf 778321) (lf 778321)) (lf 3473761)) (node (node (lf 97318121824421) (lf 945833992576417800) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478226456770) (lf 8560054946807259938842) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 15906676909) (lf 5829873772398985314328))) (node (node (node (lf 1171471) (lf 7379481342685233922078) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 127551536955400) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 7231889380094826070054) (lf 64327135043605) (lf 64327135043605)) (lf 14093889002893577404478)) (node (node (lf 118209782210711) (lf 115459526115336) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1071934784425279502) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 1062942978735964202) (lf 122610245001371) (lf 122610245001371)) (lf 3506473)) (node (node (lf 8191210140627843072142) (lf 882796797234806822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 7453232285785140805654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 999920078052524192) (lf 1071972167820623954) (lf 999920078052524192) (lf 999920078052524192)) (lf 3375481)) (node (node (lf 163831125213227) (lf 891795194289242120) (lf 163831125213227) (lf 163831125213227)) (node (lf 14832738507) (lf 891797396802551834) (lf 14832738507) (lf 14832738507)) (lf 140203773485263) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 1597573) (lf 7600896311467144855576) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 891797393312530440) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738501) (lf 945840592331096090) (lf 14832738501) (lf 14832738501)) (lf 16040960233)) (node (node (lf 1215997190170869775) (lf 7379535385880762466334) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1491124) (lf 130850071887880) (lf 1491124) (lf 1491124)) (node (lf 121510330785941) (lf 765703203903062054) (lf 121510330785941) (lf 121510330785941)) (lf 140203706269886)) (node (node (lf 963870386017198214) (lf 10805526536) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107373) (lf 6272586620770541846548) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 7748524331441874059332) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 270353) (lf 91270270582822) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 7305676347593705472022) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1071984262448529512) (lf 1892547) (lf 1892547)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 9150296715071022415900) (lf 13221666949) (lf 13221666949)) (node (lf 15906250925) (lf 765703198936973320) (lf 15906250925) (lf 15906250925)) (node (lf 114912858267791) (lf 8781397866791225835556) (lf 114912858267791) (lf 114912858267791)) (lf 68727597867093)) (node (node (lf 10035244966473436872712) (lf 9371927861033094037534) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1396149973103861782) (lf 6272631653468280750094) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 119311441748119) (lf 909818391979180070) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 50029859676187) (lf 747686058761961492) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 7453232284685629177876) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 8781695121958818873412) (lf 14832853149) (lf 14832853149)) (lf 3227973)) (node (node (lf 125906229502117) (lf 1044943976006484038) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 8707754997987748134934) (lf 40136939708425) (lf 40136939708425)) (lf 1892551) (lf 981891931754414110))) (node (node (node (lf 40134926082057) (lf 6863008536317934354460) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 93466675986440) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465229) (lf 8781532974780047196196) (lf 5436465229) (lf 5436465229)) (lf 13872528070709319761976)) (node (node (lf 10182981059645284720644) (lf 7600959373956556062766) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639529) (lf 8707628892800135020558) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 7453367404769078444074) (lf 5973286937) (lf 5973286937)) (lf 3522833)) (node (node (lf 51129237069845) (lf 945844442500841494) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788214909369626001440) (lf 8707809040083765051412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 945864781184254022) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 1035923583082487942) (lf 115457378959442) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044953874296258756) (lf 7305649328194964455450) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9150634525732254580904) (lf 7379454313390888255504))) (node (node (node (lf 11611021445) (lf 9150566931048665137180) (lf 11611021445) (lf 11611021445)) (node (lf 8781505959233624260750) (lf 1071967769371164680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 8781596025174830497828) (lf 5839167571) (lf 5839167571)) (lf 68727732019293)) (node (node (lf 1252030385236410391) (lf 88520619204628) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107371) (lf 8560235084195285319694) (lf 12685107371) (lf 12685107371)) (node (lf 52232909840411) (lf 909820591002435626) (lf 52232909840411) (lf 52232909840411)) (lf 3490079)) (node (node (lf 34636696838159) (lf 88521021800474) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 693636814174634006) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 8781713139655863271498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211625)) (node (node (lf 128104984289445) (lf 738671705165299720) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 7453367395972985421850) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140) (lf 6198817661073102192664)))) (node (node (node (node (lf 106661890015364) (lf 9298086838244058185752) (lf 106661890015364) (lf 106661890015364)) (node (lf 1053944578930204810) (lf 84670582833160) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1695823) (lf 8781713113267584204826) (lf 1695823) (lf 1695823)) (lf 16040927409)) (node (node (lf 87420906365063) (lf 7896044219945569435678) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 666610817961197582) (lf 64325255864357) (lf 64325255864357)) (node (lf 990910679573217476) (lf 8560172046994641551398) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162371)) (node (node (lf 31337759301641) (lf 747686058359308302) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 693635714260353044) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 891820486144081988) (lf 6241869909) (lf 6241869909)) (lf 3506477)) (node (node (lf 1319057) (lf 909820594022334506) (lf 1319057) (lf 1319057)) (node (lf 179226167328839) (lf 765694408212693014) (lf 179226167328839) (lf 179226167328839)) (lf 15638241445) (lf 3391869))) (node (node (node (lf 13355835527) (lf 6862945485923151052828) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 945847186716147720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491851) (lf 7305676355290286866468) (lf 131406606491851) (lf 131406606491851)) (lf 17114800343)) (node (node (lf 11879456911) (lf 7379535391378320605224) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 7748371179367729233934) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038163) (lf 945847188998209574) (lf 14967038163) (lf 14967038163)) (lf 3547567)) (node (node (lf 1270064574955225115) (lf 909815645347594260) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292335) (lf 7305676346494193844244) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1062957272387125316) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 1026919682362613892) (lf 108862456676422) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259970569) (lf 8560199059796312801302) (lf 57729259970569) (lf 57729259970569)) (lf 66527500509225) (lf 6198790635077291409424))) (node (node (node (lf 1171595) (lf 7600896313666168111132) (lf 1171595) (lf 1171595)) (node (lf 96218744414351) (lf 1044942872669356040) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 7748524313849688014884) (lf 5436416017) (lf 5436416017)) (lf 16711884985)) (node (node (lf 117110136348821) (lf 9298113875234985246772) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 7748515294555805351950) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 882798993238163498) (lf 16711885015) (lf 16711885015)) (lf 3277079)) (node (node (lf 10537361557) (lf 88520753365014) (lf 10537361557) (lf 10537361557)) (node (lf 1564833) (lf 1044916485195890708) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 1044943973389238342) (lf 17114587351) (lf 17114587351)) (lf 3359063)) (node (node (lf 22542605918217) (lf 130852689231982) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 738675009069023258) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16040943819) (lf 8043564121643404345360))) (node (node (node (lf 13758734493) (lf 7379454321087469649950) (lf 13758734493) (lf 13758734493)) (node (lf 11879702701) (lf 1062964968028782600) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739748034) (lf 1044925281288912932) (lf 981902380739748034) (lf 981902380739748034)) (lf 114852675792889672121417788)) (node (node (lf 87421443301511) (lf 88521021014024) (lf 87421443301511) (lf 87421443301511)) (node (lf 12550758555) (lf 945833995261329422) (lf 12550758555) (lf 12550758555)) (node (lf 67626072694811) (lf 945849388021465130) (lf 67626072694811) (lf 67626072694811)) (lf 3309861)) (node (node (lf 122606218076311) (lf 891802896977936420) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459212463588810756) (lf 7453223278585886048278) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1826977) (lf 111058862637130) (lf 1826977) (lf 1826977)) (lf 3211631)) (node (node (lf 1044936280432255142) (lf 909808493555515400) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12249124504285802504266) (lf 882790197547794458) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 17114718443) (lf 7600770210677578252312)))) (node (node (node (node (lf 4630585349) (lf 6346391615862070296604) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865974057410602) (lf 891802890870751240) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 43435743043599) (lf 1071941381897699354) (lf 43435743043599) (lf 43435743043599)) (lf 129757943038128)) (node (node (lf 113811198828687) (lf 9371783745845017919518) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 7231799294908138962958) (lf 12685058213) (lf 12685058213)) (node (lf 990909030104334484) (lf 882796794617561126) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227907)) (node (node (lf 119307280507029) (lf 945844441963970574) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341815) (lf 7231862348601457147924) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 8707773037675025088580) (lf 8389369941) (lf 8389369941)) (lf 3408193)) (node (node (lf 10773132750418941878276) (lf 93469293887530) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 118211393151111) (lf 8560172038198548529174) (lf 118211393151111) (lf 118211393151111)) (lf 1062977070777794724) (lf 3506557))) (node (node (node (lf 891803995751956615) (lf 8043555121041219354652) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 25841409253391) (lf 91267652698120) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439662223) (lf 8707628904894762926116) (lf 122609439662223) (lf 122609439662223)) (lf 15503909047)) (node (node (lf 1220629) (lf 9150485872852442087464) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 7231871352502177021966) (lf 1564855) (lf 1564855)) (node (lf 14430134423) (lf 1044926380800540710) (lf 14430134423) (lf 14430134423)) (lf 3326217)) (node (node (lf 120409073885339) (lf 88520619147284) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 8560172037099036901396) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 7748542346939895201862) (lf 8523604059) (lf 8523604059)) (lf 3424585)) (node (node (lf 1324087980348211239) (lf 111061479931978) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 8781695096670051434518) (lf 119310502125765) (lf 119310502125765)) (lf 15638241481) (lf 6198808649475800924176))) (node (node (node (lf 10403045515) (lf 9150422815860589019164) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 909835981346619400) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448465) (lf 891802894360690724) (lf 14027448465) (lf 14027448465)) (lf 69827377979451)) (node (node (lf 954862087519273109) (lf 8043708259921224646714) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 8560181040999756775438) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 8560181056392919564330) (lf 14564368537) (lf 14564368537)) (lf 3195163)) (node (node (lf 12684861589) (lf 882794047985975322) (lf 12684861589) (lf 12684861589)) (node (lf 1515697) (lf 1071938082960162836) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 1071965571153510470) (lf 17114587295) (lf 17114587295)) (lf 3375457)) (node (node (lf 57727112224777) (lf 765690004797243400) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 747682208726433818) (lf 120410416455883) (lf 120410416455883)) (lf 1941613) (lf 7896107262643771342864))) (node (node (node (lf 918828892453732490) (lf 6862963501421172195358) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 11879686313) (lf 1062977062656868360) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 1071946879053185060) (lf 1744981) (lf 1744981)) (lf 16980345020)) (node (node (lf 118207768879239) (lf 107762944606216) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107771) (lf 1044913187063660558) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1044928579823796266) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 8191075032088930599054) (lf 1071946882073083940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 738672810448420886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 8781713144053909782610) (lf 1777873) (lf 1777873)) (lf 3342703)) (node (node (lf 1342104577880981547) (lf 81372047900680) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793849541) (lf 8707755000186771390490) (lf 121509793849541) (lf 121509793849541)) (lf 17114718415) (lf 9371702677753190219800)))) (node (node (node (node (lf 1220741) (lf 7379409283991684235292) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 1062939679260966920) (lf 11611234469) (lf 11611234469)) (node (lf 114912858300615) (lf 7305658340891777351716) (lf 114912858300615) (lf 114912858300615)) (lf 8389599349)) (node (node (lf 7600842271574581174410) (lf 8043708244528061857822) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915996881045) (lf 7231817309306648477710) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 891803993469665318) (lf 47834326425623) (lf 47834326425623)) (lf 3293443)) (node (node (lf 972878685320454294) (lf 88520216494094) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228309023) (lf 738671710534139924) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 8707809066472044118084) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 1315079681447600132) (lf 107762944999492) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8486466154191170060422) (lf 882787998524538902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638257831) (lf 3441023))) (node (node (node (lf 40134925950981) (lf 7379481341585722294300) (lf 40134925950981) (lf 40134925950981)) (node (lf 61026049777679) (lf 1044928579017981960) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 7305793448880598712356) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136354878636214)) (node (node (lf 46732801155093) (lf 9298113868637915480104) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 7305676343195658960910) (lf 12819292327) (lf 12819292327)) (node (lf 5973401625) (lf 1071947978564812838) (lf 5973401625) (lf 5973401625)) (lf 3375377)) (node (node (lf 981886983952629915) (lf 882794047717539862) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 891794098267668500) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 909835984567877702) (lf 8523604047) (lf 8523604047)) (lf 3244363)) (node (node (lf 100617059377319) (lf 115459526393938) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 1062931983619686422) (lf 128107132035269) (lf 128107132035269)) (lf 16712016073) (lf 6198817656675055681552))) (node (node (node (lf 13624369291) (lf 8043699236229295472668) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 108859436351496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712329) (lf 909817292467552292) (lf 1712329) (lf 1712329)) (lf 69827243499579)) (node (node (lf 30238650343447) (lf 9298140900131284402234) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 7748542316153569624078) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 891806192895574058) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3440925)) (node (node (lf 17044242358287) (lf 1044923634571608090) (lf 17044242358287) (lf 17044242358287)) (node (lf 1614019) (lf 6272586621870053474326) (lf 1614019) (lf 1614019)) (node (lf 761937) (lf 945866980610162762) (lf 761937) (lf 761937)) (lf 3490145)) (node (node (lf 101716168335525) (lf 1044913185854963720) (lf 101716168335525) (lf 101716168335525)) (node (lf 8043708269824413548682) (lf 8781415875692177211418) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980484301) (lf 6198808653873847435288))) (node (node (node (lf 25840603766799) (lf 8043564129339985739806) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450153) (lf 1071986461069115400) (lf 1450153) (lf 1450153)) (node (lf 102762974726248130400632852) (lf 7305676356389798494246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093889002893577273406)) (node (node (lf 118209782145159) (lf 127554154201096) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 1071934784827932686) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 1071950177588068394) (lf 120410684874907) (lf 120410684874907)) (lf 3162411)) (node (node (lf 1318945) (lf 891803996489564198) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 8560036930209727168534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 1071972168223277138) (lf 1892581) (lf 1892581)) (lf 3408249)) (node (node (lf 163831125229611) (lf 909809593067159560) (lf 163831125229611) (lf 163831125229611)) (node (lf 15906480331) (lf 909811794909413402) (lf 15906480331) (lf 15906480331)) (lf 140203773485231) (lf 7822230218754297856024))))))
set_option maxRecDepth 524288 in
private def p28315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a041c54ef9803a0dba42dc36310b53bde151849b1db1386670c81bc8d7b1d5435e4e8b803a3a2a77ac1d303753bce27f83e49de300741b848a983a622a2777c38f1ddb36843804eeb8ee21cc2774c40f1db91dc63bd87709dcf365c3924ee589e20f52771c1bd0d3f000434f86f89dbf00ac76f4ee1893e3b7276fc16d02113b761c7872f80021cbc3c586928edf1e2c3b74edb881e0f5276ccde903793b5e01081ac9dab161c2bf802307013b4e32988de9da30e941b64dc59b8a07f23e7cdcf0f8a02143e74dcf8102020c43f47d390fa1f4a35dc15f011a00046e786ba8eeb060c05e82c50229118e3a18774878f118c14080b4878b0f142bb83c69c9f11447274ecf88b2148c2be40f3831a03cc0be452b8a5619da766c10505aa0482765c3030cdd3b262c883809d8f16441c24ec5899a1534229857c9d2f00ac04c44478302111c04285671d2e05aa761c1870a3a0532760c18305fe053275fc05507bd3af60158e9c8df71bec0dd4ebb849e084275cc2b9050d1e463c8836e9d6f007c74e4eb5803e3ace029800e9d63007c06c4eaf85820422163c2c703b53ab602880550a0d3aae02a800e9d530fec02a80729d4f02f428c86a68d8b1d8436240cb8196003a470c4b502051b8e3b086e290d716741e5485b8ba61622415c8e110d6216c095882a91c33a9c44b812711c136761b08d9c9d4f04a409288a68eff0c0c28f866d0efe1912752c46d09213a8e2c78ea18b36162274fc059001d0e0e2ca83829d33061428f80bb1d311a9e0c286a69d3b014400746d38f061b4a3cec01f001d1c6638c83468e231e743884e9b80b63a2274cc30302993a461af84091d210bf631482fc9d2f1b943ab46c38ace1b4c3c1875a8d571aac36146e58f3a1b9234ac6950e5e0e2a74ac35f1d213a4e030800e9d231644747c02707093a36363836c9d170dc4363ce7703391abe35786c69d1300b40074e8786da1e4673b819a8dbb1b743c886d09d0b0d9c73e4e83871a3a061b78e7f8e461cb273ec0b709310bf617e86709cf70c0c28f86490ce21dfe3bf878f8f221e3a73cc01d06e21cac378819e9baf375c0dd4e778dde1ca63aa87288d4f045436886a70dba053273ac063001d1b5635786d49ce70bbc1454e7180ae050a737c5a30741379e0868001009a1a3c358c7890d611bee37d8de7071939b625a83a09b470a446d148398b821942180c30105ee0bcc41c4301906a0c0442c43a186c20e82731c4591cc53926724814c9cd70b541434e6980a201d23a5c74b0acd399e2b3867f0f361d5a730c18b0a4e3982732c2d5059e0a1a731c373078539862a3857c9cbf134c2494e5d846e06e46cc8df291330d7c22985471cae22642be83d709a60e1272dc45f0c2d39662b7835c9caf148429183849cab24941ae4e4f87ae10f238bc717068d231e197828a9133114c727857c90fb2264041808110f9226644c807f118d394e1af83829c87390c1a34e5186620cac1454e4f876e10f2726c3d700e5392e02880708f031abc3b146a98d521e02724c5670dba1e443ac470b8f221c2a723c2d3059a0a1a3afc5cf0b111d2e3ac87910e951ab6356875f0acd3916278869c9c871c543cdc79d0f351b5e36b86cd8f161b32720cc6b09da318271fc58d070538f612682109c7716ac2c44e398b8a194271bc97b06b938d62c98595081904660c681189c67134c22c8373079538c620b838a9c5f249c1ae4e2d831206343f347058db21dcc3824e2b89ae3892714c29b01a5389e494835c823f063426d811e9c4b063408f417583120cac0ba46b98d721e2c39e4e23811a388670a87309c3f168c2c44e098606382270ec5d11c3716842c44e19811a385e37b8e158ef61aea709c5cf06c616842ca85889c230d8c2e983e49c1f0e2c39786950e7a0f42706c361096611d2705c289050e0adc1784e0386ca380a1ccc361073137ee1518dfa9c131a2c28f8347029a1c5c703c7910db9381611581b09c071224239469d82621b6434e874107a938061af83b9073137fe029821f00e11d3e3ce874e8e931e743a44dc59b8a0f4a6fec2370dea1c040fd4dfb85be0a2a6fcc5a10c7d1b3e3b986ce9bc337841c547338eaa1cca6fbcdd107a937d66f781fe8d2f1a5c0004df3846e07fa6f8c1b9033a375e6ea86f28e13013c6eb46a58d4a1c226f7c7070d43000434fc6a10d3d37b61ea8dc503fd37ae35286fa9bd31bec1c78de78d4a1cd26f2c15f0262023436b8de38f161ae26f0c7330eaa1be239fc77b0e7d1c0e00e819e8d331c0c0cd86990dd91bc635286f08dd30d8c01183fb07091a4634886e9033d377e02a802307f601e26eec19f1bb7375437f4da9800236a40cf40d181a2003a6ecc23f0379375e011800e9bab1e243744dd387a63746000873f1b9f1dec34b4dcd809e02726e5c01d033537260278dc29b8f0fb400e83d31b6b36d41b64dc58e0e1d0e3aa87428deb1a5437a81b89b8700bc0074dc18d2a1bd46d8cdb1051536fe20a8dbd87aa36ee1c78db99b421cf26dbc3d306e236d639d87238f121c8a6d9c01b06e136c615181bc9b5f00ac0074dad833a36ae0008da98dd21e243474da7809e003a6d2c3ed06e1368e00c819e9b431e2c3974d9f8ef61c0a6cec4b508e9366e6c981bd1b331c046cbc78b0de9365620a838e9b2708e40ff4d91847206f26c7c5a90c75) (q (ReplayFast.packedGroup 6 0x37540cd5017803a1b1e363836ea02b10b41f250138a860c9473350118d9e039a43cc543064a1c7a43bc85f113a049446a4817902e21e40948876a01f00a40d6500d85ca07fa805c4f11dfd40267879007802a36aa802c8df024a21a2801c2151e01400627882e51bd93ffe249837e9ffb014c03a4fd180323f427fdc01d06d93fe635487569fef00747fac3a306dd3fce23c836e9fe300d40e44fef80a2053c03c4fed803e053c06d46d782be04c436b80ec9fd701541f14fe9829e12627a6cf4d0119220e447888301c61faa44bc655112d3f9e030820e9fcb008400f82a09fc701841084fe180aa0fec1f04fdf845e01c27eec4171c1d3f6e24d838c9fb300d41cf4ed7843e3b5a7ebc02707013f560e881b89fa70ae40804fc388123f0a7e8c29103393a1e00e8e869f9f103c76c4fcd88820e727e5cdeb0ed53f261518fc7851a0a1a7e2c5c90b113f0e0118ec69f8317342c44fbf82be02327dec23f03713eee2e6822300a6083238ec78f0e39019602b813b00ca02627dcc4771c113ede1eb85009f6b1a7c0dd4fb387163ec635b87349f5f00b43844fad9b3e07fa7d5c5cb00aa0ffc1f04fa99cfe0e2a7d3c2a105113e962e583e09f4714842834fa180b6003a7cfc02907013e7601a81ca9f370cd40bd4f9989a6132c1cc4f97922215f27cac72f0715366e144828705be0a8c6cd4f93882a0f427c8c4d102413e3e3c787169f1b0fb41b88f8b87a611dc27084729f1337bc0fe4f8785360a227c2c49b1f0711dc2384f818b321622796c2131e593dfe207838e9d3b0d9474e4f7d8d361b640974f7b861a09bc1ae4f798b460e727bbcdef03f5396e01485951cb609fc1c0845b0c2d3dd600087231b493dce13d86129ecf084c79681ba953f36847b3838093a72a7c1d389d29ee30eb41c54a09874e2822721ce430c893c7e1098f1e9edf0b4c0f74e5b8052165472d827f04f606b26d9c01b1e6636ca7b6c0211b4d3dae00b8a109d9315fc1ce49e78b3a0ee4764478b8d2e3d5439f878a80f701ec00b8013162d01ee50a801b13cd01de03d800500ed3da611886ba9ecf0e8c1c64783882e1e0a7b2c6ed1b3e07f23c1c78307153d8e095808c9ec316341dc83809ebf11dc7aecf3306e13d6e24384728f170e8c3c54f5989c2126c23a4f57815e01c2157c59f055d3d56799836c855f079415781c89ea7004c34d4f51827a062c0aa857c9e9f367c78f4f4d8d7a1c1a6dacdb507a13d2e164871e9e930ed41ce4f478b3a0ee41ce4f0f839e3c3a7a2c45107013cee2ce8f3a9e8700543504f418dce0d1a79fc4e107a93cf611b81bc9e770ee41cf4f398b1a008c7088381099614a42be4f3786be16342c44f35803a00545144f338e460002798c23703f53cbe1d6838c9e5700a42ca82131e563cb60e681ac9e570f9c1c083a30b613ca61d78a069b77105c6dd83d09e4f043400980eb81d61b3c34d4f2580261a8a791c5950f113c8622e80b49e3f0b7c0fe4f1d880e0e1278dc33102f93c6600986a09e2f0fb400b836c9e2b08547884f1393f2005c5b5478b8f160e726d9c3ed08f636ca788c1d71e1f00540cd4f0d8936103c1d04f018d2e00046cf8dd51de707f40cf8ecb85be1dca764c40f07393a9e00a819e9cf70144011835f001d111e19084469c931ab43d04e098b2a00a41c2478b881e0f423c4c02903611e0e1e8877f87460f9c1c0477b8d2636841c6477980a2053c0a04775851a067a3b9c28d05111db620b838e8307060c72447678d161dfa3b2c68b1cf51d862628ea68eab060c704473980be3bca340c4c50ee919fe3458eca85fb1a3417e46498d1a1922323c68d0c8d052e0c1814a8293060c0a4414d8306053233ec6890cfd19163448680830f1a2433e40a7830e029a0c2c68d0c8902b60c380ac8153061c0544115830a0452088c1850221044e0c281128cdb1a2c33646718d1619c2337c68b0cdd1c4e3b087388dcf1d8437346a38e261a8a365c7130d951ade38986b68d6b1d5435a47478ef21d1a386c7790e191d463c187508e9b1e0c3a647378f061cda36cc7730db11b263b986c88ec71dec3b6475d8f161d9a359c78b0d651d6e3c487648acf1d8c2b347598eba159a3abc75b0acd1c763ac85668e371d5c2b343478e3a0d1a347c71b068d000634780008d471a8c00046938d260002384c35f0e1105a60c081688157061c055416b830205aa079c55101e5393e2a38e4e9d53008c754438380520e0a763c35f1d913afe1b18ebe9d1f0d7c7634e6d86be3a3a731c0331cd9395e1af8e569c7f134c7314dff804237fa708c35f1c7d02d60c780b482b7062c0ad438186be0e021f0c36307c105f60c4817c82f306240bc437f86be0dfa1c2c35f070911c61b2847088df0d94237437d86be0df21cfc361073d0e6e1b0839a873b0d841ce447386ca11ca23ac36508e90f761b183dc87cb0d8c1f24121831a048208dc18d023504760c6811c87bf0d8c1ef43e386c60f8a0bbc18902ed05ee0c4817a8f03014c78043c7831e0f1a390c0611c211c7e1a385670f021c7a38ac715068d11161a387210e3d10fe01783a084cf11142b6843e84c309841a682669e17106c35d4f0982be227a783cda10dd53c16013800e9d77016475d4f0380ba0bbc1084eaf80623aba780c5cd0446083a77fcdb907a91a6e34d80009dfb093c01681ca9df7) (ReplayFast.packedGroup 6 0x1d141ea48af85de3f9a440c4ff08e9090e129824306b921ae0118f1c907f0a24165828a90630fec1ef480d8ad615b41d0886b0735202e20a900b1b292016228902b08ea40cc2394801890238423fec5cf07c90e0e1af83828ff30adc14547ed9f4a151c1f147e38b363cda3ecc18f03160d542bd857506b6103403b822f0faf063c0c5802100e51f5630e89ae8f7715d42bd856f0af23e5c1e588e9075e02fa3d8c61d123d1d3624d81028e3306240c680311fa51bee0c78189005e10b404d46e5922e13fc48546e392ce18644b246dd8cc60a4440046db839e3a1a316c959074e23ba2b0c3a7017d13162598470867706240c688e085f7002c70d41d5936e18644da4169931a0e9c47a4167831e06240c58099013e000c726410f8af215bc2bd85751f2e11ec48b40c186b20d6c0f840bf8af2063c0c58575031a008c00f80bf0f761ec406080bd215d03060c780bf031a1ec40c587bb003e00840118003000a00441ac835506b60d3c47588e71256395406081671d4a043c3ea8519098a07dc0c7818d0f62062c3dd817f02d220c416281d505f60444369871883ef0cec19e86dd0299059e0c781890f86062c3dd813d0fb2049c491410f80060d6400f8355069e0d6c0108e5511d6004400280bf004624ac2b081cf1c5e07340eb89330b3e071c11881d5031e06243e1818d0f62043c06088e703161eec0bf8ea50faa146434b88311b3e0bec0c9814d0dc60d1c0b3831b121207dc82189288183063c0c487c3031a1ec408187d701c2248205fc01f017e23ac060804106aa0d64010835b069e3954011892b002205a22b0c35506b20d6c1a78e5502d3063c0c580011eaa37541f386fb0335030600f80bf004624ac0c6818b0fc606243f680c1024604944028005000605a41aa834f0022063c178820100ee0f9c7aa4169831a06243f6818f01321fe403f890882931e6c33e40c1831a062c3f1801f017e008c00881490a3203020a4d01f1255030600f802106b20d542ba818d01820a8433b87fd0c5a2032060c0bf031a062c3f181490dc21aac36f874d0db61b940608465003e248c0c487ed000a004423f855b0ac2202c0b4833f0151202e0c4818b027a13fc49784e1031a1fb40408df6818302fc00f89310c3a24da05fc0bf0046008400f818d03161f8c2bc8575107e030424c880a907f0d641aa818d05421ff2418c0011baa063c0c58f55033e0f9c37dc21300ed02fe00f80210046000c0c4818d017e23dc0868041127e040c08082a32092126c47b810d127e15e41ac818b0aea0d6c4be81e90df620c44cc80bd096a124445a40bf802200140018021107e063c0c586a300023d543958dd507ce0dbc03b80bf0426067a41fc359031e06240c5835b031a23c4086804112720404440881f106207a40df8099216620fa440c18d031223c40868939020201041ac818f06b602ec45788ab110207a40df8099118642ce03f890c915f06340c4810106b2062c1ad9049050607a409d88af10de04944a850b18e4637541b780bf03391b1e05e80bb0d8d3a962bc85751d4942be24c87d4a15b1acc34950ab875e0e9447c4e0585a60b2c0e440a18042381204fc09f00120282854c287214f0c1414550a58b163e02851c4171db942861668271037e07ba84fc55702f9427684f828b02eb05d4195817b0962427284fc33101fa05ec84ec54b08e93b561fd8ed4a137134c265839e8a57149c2824225844a08a41ae4311862214aa84cc05b085a0f8284bc5a90b1142562e7843307c11b2e365872aa1270f8c848c457211f151c221461188aa1842846c02107fe08ac03a508b8672155c0bd508986661a1a0d2c003034a071a818c20d000a00240e3857f035914be2979030a10f174c19b832d1fc542162e9832f064e3f8a818d0310cf20c2e185820e84eb181413a8616a107174c8388721073a0e8482dc54520b54206118820ca0ff1744106507d875e0db283dc21f00423b5c16981b0a06b00d481a507988be185283bc4bb020d41d60f0859f035a000c0e45073806a0e82838c06107c141be2288440a0db18ec320906b899e1942834c5530d0d419e35b872aa0cb0e9c1b6506380fe01227cec5ab1f394186086804ca0bf151c82ec54d08e9416e2668ecea0b310641ea50558b5600d482a505785a2194282ac1c720a608421dbc3f7076e15f2829c20d064e0b3482750518422413c10640fd866203f42a8817c8d730f5435c808c9fcf174c7f3504f84ee0c1c1ae504d88fa0dba825c02d208541260c4818d1fa5411e0c4818b05de04ea822c18f0312410a714c025031606347145043849e0262820c47b06e140fe1f38072a07b009c06a503b8316063406a503988aa17ec13a8614a06f1ccc3b450358b560e72819c4cb1c7315342be47918656152c09c81788e1700743c843138626056a16dc4b708e1085e16d8e388297147c3c78e070e1619bc0a582e5042d3e961fc8fa4a0630c542f28678a05f074c2d98fcb037522b600f80d28dbb1b74088482d89ba19423f9c7f3115a02f4416502d80a60834194820ea057148c2948472a05301e4039902784f202d2812c57102b2121c811c0db01aa0b5471250218b9e01541fe83e09e1b378c366808d1e1a03b280fcf3306dd407624d8388a0370f9c467c40f07c1211680288a49003233c40080bd108921660938858a033))) (q (q (ReplayFast.packedGroup 6 0x187c3f045c58d5e02b22b1c1870312128429a888b0a6715ec1ad85f70c250a9e29f81890942061c0c586a9054e158c2998537111e18bc415453f831212841aa85750d1614fa153c1890942061c31a80a50af20d6426388870ca206240c787c10b8a0a9c436466b8af60d6c33546a98312063c3e0857b06b6113c443866b8b7e185a2b1c1870312062c250881d0a2a063c3e0863502fe15ec1ad85670d5e185c86585bf10da221c13686468a7f19e444a44a18312062c29f882b0d1212840c78187024e1ee429c8635014a15ec1ad86130c2e17a42d687150c8a1f843cf87a10f46144c4e686a90ac620ec86582a7105d158e0c7818b0f7205fc16484c90c921ab4335844b088a213c13485fb107914fe0c7818b030e049c3dc80a5031215ec1ad86130a7e17dc41e809f00fe247a250c18b030e049c0c48325064220ac29f883c830f06240c58187112212841928321105614fc46244a18316061c42a8189112215ec1ad86130e2a4014181851f0bd2063440484a111ba13241648847031e1f44052817f0ac620ac2a186450f421e8c3568445089609a446b85fb1189158e2bd835b0c26063c3e88189112205fc29f85f7118a235c134854108961c7a250c847030e06344048563058a1282423c187031222440c583550aea1a2c4234563830e0c7c4298563031a20240c787d10af20d640bf83470efa234c2df8650863f0624448818b064a0c7c415863111a1214e0c5818710aa062444883550aea0c0c423c67920091df636286468ac7063c3e8826d0943432c4584187814a063c0c4817f03161fc40c3812505ea1f14250855b0ac612fc26384c91142226c45184e50c5e20ac3a88767088a09b433488708ecf15e40c482c5042e21c23a8c7a30cf913960c4818b062e0c744428631105512860c48187024a063c3e282f50fe202940c584a110e2010413682c509ca1d444154753858a09b402083470d8a02b23a8c18f03121f140bf857b06b6184c2fb853f113e027c43f844b1b9e0c6447290c889cb1fc4162818f031204943e2826d00820bd40bf857b06b61a2418e8445068e1e8c36280ad0aba19142f48612894306240c381250fe2139416484a089cb061c0928189014a062c2728317063a22144158715114a062431888a30c3e1d9a3a7c56f069e1a1a38ac3550aea19e229fc57b06b617e430944e5830e0494272818f03121f14052817f03160d542bd857506b61c54134887f0c2619a42f485fb0bf2226c44f882b089e14fc33c8645219e392238ac187024a06243f8818f0f8a05fc27282f5068e1b14323889b0cd315ec1ad85c30c2d191e021844f015913960c4868d0943432c451418783160d542ba81870cf221a20c3c1890316209418d87f105ee128443382c909921a2c0c5818f0f7a02940c4817f0af613942d686470efa1e1c3cd844504d609a441b88411ee617e42f48187105513962bd835b0c2d12863f8857906b21944052818b031e1ef44838043008221742e28832854f010448340a58312062c1aa8575031a19e476982a70c6218bc08280a50cd21fc42508125200a21942728848894306240c681050aea0d5433c88a5110a228407184a08cd306240c681050aea0d5433c889111be236c46884e581ca12864a48663129902962b7834f0d0e15d41aa8679031205fc0c684e509de13a417086350fc21a2c05281270cce220c44784bf0eae1d4425040a58d1606240c68105031e05fc0c5881d0f72211c42980df05860c7c25f84a112921d4c3a786690daa1c5438d80a502250b860c4818b10b10a9e769857506aa19e40c4818b054e0b8442cc12b0252196441442e18ade0d3c343818f031620ec1708667024e1ee422585f7109d0b861708634907706240c58893024e215a3f0c18903162162388c5f91079199e0c781890f82112c2fb888a8c6b06240c5818d0fc2049c3f542e189d213940bf857b06b63fe42d68616854f15ec1ad86170ade0d3c76986870aea0d5433c8189031616b486682e105c6199c153853d90ce049445142a78fe2063c0bf818b0d1a0b2426486470efa1e1c388844513963fe486881250a8214f40b187bd10c2219415382690c0618d441d50d1831e06243e282690bf221fa4e5c18f0312272c09287c5089617dc44f49cb831e062c3de844b0bee2182333c57506aa19e40c4818b219e21a433286671395433e092851f11491fc60c4818b031a1fc409287e49ff31a3416484c91ff2191a866c18f031205fc0c5818d11221f4446f885510122374345851f0592132432387850bee235c2a0844b0d59432e2bd835b0b82185a769c18903163b4c41550c981561aac3474ed38aea0d5433c90c7218a3b4a7a0c0df05863d040b550c78312062c32f8657108943160c4818b0caa216642c8894a187063c0c5835506b608bc029802300e5430615d828a9fbf0d6c1aa818b031e3f7a85fc52702b50c4e2938312a17b0ba414450bb943642e630d8a22a16f0b9c14450b585aa033426b8120a15f093c0e35071803a0fc2832c5d320e1412616b8650a087135c247503387f20f8a805c5d104ae08427e9ce6f20b63de235cc419047e1ae27cbc39f08a60e827a6cddd03f93c760af80e69d033a041c44f119e9a07fa752c3e308a20f92743c297051139361d781d71e2224ae2d888e78eba1baa470c01720c9230e20c8df6916b) (ReplayFast.packedGroup 6 0x14f416480a883ef19a40c4818b014e20940c787bd10aa15742b7834f05ca195c332814b105621843438081123a265412b809e830f062c05388550cd20bdc34581830312209418d818d0fca063c3de855d02fe061c32b882b0296218404085411e8214cc42486310a79052e0c58669014e052c42a41878316029c42a82f70d160624412831b031a1f942ae80a50bae05fc337878d0f321e6c22282c30592212429e86311056150c33e41838316029c42a8189104a0c6c0c687e5031e1ef42ae80a50bae15e40bf85650abe1134225887710c2178c2ef86690602052c3378799088a0b1416182c91066212429e85c120ad052e2ae856f0312062c1a78657024b20ac088c5f70d0d029e2ae80a50bae063c0c481110fe204943e2818303ee052c19e82e30632139429e84c9030e19a4867867f0f261e543cc86d30d56086408a85c5022602e422586bb014d08662ae8111024a06240c787c50fe2060c0fb814b014a175c1718187219e19a433f87970efa226c18c887f062e221402088710b8642820c3c0a5031e062c0c341f7831e06242ae8111024a02940c5868b114a061e2ef85e100ed060e0c781890aba044409287c5014a062c13588170bba176c134887f0f4e1e0429f8588829706242ae8111024a0bd43f8817f03160d542ba814b0ab612fc26484c7114214f444d862f0ece20ac22287510cee431a0a5c1890aba044409287f1014a175c0c5814b05860b24442853d0c6220ac3548669219e431c33f878d0f3619f429d86331141052e0c781890aba044409287c505ea1fc4052817f03161a3c2228717068e1c343a387991c0e1df40a587530306061c38f90cf0a3a177c43b41878aba0444092818910e2226c0c787c505ea02942eb857b06b615642e1861503ee19a433781870bee17e46e7889e83ef06242ae8111024a0bd43f880a50bae062c2f085df102e227410c8ec107e241c4363418382fe044417a87170296063c0c4855d024a02a43e2414b831e06242ae8111024a1f1417a80a50bae062c22688770bbe178c334814b102d02a634786ab015104460c488910aba15bc0c5834f02220c94190882b118a058e2fc86868223063440481830a7a1324346816302220c0c0c787d1014a175c0bf818b0af60d6c0fb85ad0c2a0c7c22283ef0f3201dc2ef86690a3e19c218fc18d1012060c29e84c90d1a0444181818f0fa20624448855d014a175c0bf818b04d609a446088c50d52178c2fc866911aa20ac28f8671089a150c38e41f78d1a175c3b2864911be1e1c2f0844504d623020c1c111031e1f440c688090af20d6441c88b1008224120b1c18d10120b2429e82c5116215e41ac883882230d542ba81110cee237a0a6c6370b1104460c787d102222304135818d10120624448855d0a3e058c29e84c90592053405b875502c207da0a6c1630a7a189c46c862911960634404814d031e1f4408888c104d60c0c05285d70af20d641aa8575054212640c883730432234c3be870e82c7063c3e88111118209ac3458303031a20242ae857906b205fc328831f107216fc45888d3058a1df41a3414d831e04440c5807682230c0c0c787d1031a20240c488910aba02942bc835906aa1aa4334868b0a3e0fbc1a1826d116220e42f1853d11aa18a4264844d1196068415080b7029a060c36f81630da604421f7c6a90cd2147c0c787d10312224405285d70ade15ec2f188d5089a1b84355874701520fbc03e807f01020f3446288d70bf61102370c18f0fa2029435486690bc62354181818d10120d641aa86e11d863a6405b88cb04560a82354c3550aea19da181c0a505fe0c0c46085e111bd19b60c5818f0f7a029413585e1106d19ae2e48e1a8a7b157429e88dc8cd315740c4818b108914f60c4818b0a7919662cc8f368c8b063c0c4889f0fb601fc46445f58b9242922b1c4330ff915760c4818b027e1b8a131c35b069e09742d282628a7f15ec1ad834f0bea18542cf825e8a6713247a544a18b9601541ff83e287a315ec2ba836306be103219fc9570af215ec31683c3017d0b1e6e883d0814b062c0c4813f014a1b8a153c95b12c2063c0c583e707da01dc6ff90c312ad061e0c386590cae229a0c3c897112106160bf8e66814b061c0c28129025606240c5857b06b6184c05285370a6a20ac2fb8822814b061c0c2812b02520cfc153818903161c5441482f70a261a2c0c787b5031a1f74052817f0d5a159c3cb86fd0daa19b4163881f0086241a163c33f0312062c2bd835b0c2e1c5441485ad031e1ed40c687dd06b20d543358669104e20541648629008209b4163881b022a064405b82a0867f06240c6818b0fba131c264881f0cd6209a153c1850312061c0958129031615ec1ad86130e2a20a417b868b0bd2063c3da818d0fba02940bf855d0896113c411881f0a6617ec335882b1032209c18e82690592390a0c2c187014a063c0c4817f03160d542bd857506b618d4250881d0f8214fc153883b059206142ae844b1116184c29985fb0cf217a4415887b0fc20c8c13483031c8506160c38635054e20ec264853f0312062c250881d0a2a063c3e080a502fe15ec1ad8185105614dc35685670f421abc30985e90c8a0cfc32385c5110e0104334886c830b061c31a82a710761324164853f0312062c250881d0a2a05fc1aa85750ac61ab43c281850cf2)) (q (ReplayFast.packedGroup 6 0x4a40c4818d031604ac3ee82c90992063c3da868d014a175c0bf82f70cde11143cb826b0d5a205c06fc44d0bc62082056c0a70aba00e40208129031206340c5812b0fba0b24264818f0f6a1a3405285d702fe197c29b831d015a20a428982f70cde1e5c3cc86ad088a113413588210bc6205a056c041007215740948189031604ac05280ad0a2202a2056c0a50aba00e40208129025602ac18e85370cbe029c0c4818d03161f74264868d030902ae0c5818f03121ed422680a98bbe2082020c18f031600e42ae80a9024e1ee429c80a70c6a0b24264868d014a175c2b7818902fe0d3c0a48041105e02ac2b387590d5a1abc36a87470f2e038441a826b015a21342ef80df0fc20c0432a871f10560c84388868681c305240c7818b0f7218d416484c90bae0d641aa835b0bc21f8417e884303420a8405b8115008607c42e1884a815b063c0c587b90af215ec13580ad07e2010c1b3884b0b860f2a06fc1490bae062c2f185df060219bc3f040ab80721574054812703160104417818f0f72029c31a82c90d1a02940c4844d0896113c426884f1096178c2e1883501be09ac4158325029a0382020c0a50aba00e40938149031e062c3dc8539014e18d416484c90d1a15bc0c4817f069e02ac226844b109a213c2ef87e1008219540924041824e062c0c787b902fe18d429c81490156113442685df0fc2178c180804104da175c070866f02c21e4c36981128293062c28985110fc2177c42640ab808209b40a485670d5e02aa070c18f03161ee42eb817f0abe113442685e30bbe0c043f084450f3219ba054c0a70aba00e431a82c9099202942bc818f0312062c2ba87c1103a1454054886d008203840b5844d1112178c40b82ff0ec21a9c2048e7d111903860c480a910da029c01c855d014a15bc1a780e10cce1a1a070c6350312063c3e0804104da062c40e851509921a342eb817f06aa15d42e287990ace13a40b240a98312063c3e0855d014a062c2bd835b01c209ac134881710f6178c444844d02d602a42fc861481c300e40c4818b103a14540c787c1014e157431a82c909921a3405285d702fe038441585370296221c2e1814d02d6113422588891116178c2ef9039102e1f8443d82ff0cde0c8c7c7416b8aba00e40c4818b1056053429b881d0a2a029c31a84c90d1a02942eb817f06aa15d4356879702cb19fc33b87e0829b0d542ba86772189052e021844f0b8a159a070c0390312062c40e8515014e157431a84c90d1a02940a580a90312063c3e0857902fe15ec1ad861501be17a433385f911161c6c2b3887b0e921abc041841d0c8e0e1c070414b831200e40528535111602a406f40e18792221a06fc57b06b617dc30a40a98ade0d3c3038686814f00e42ae857906b2062405381270252224c41c80390aba029c0938189025221b42ae8039014e04a40c68189024e1fac0c787c1008209b4449857906b2194405480ad0312063c3e083590af2194405485ad031a1fac02082c50aea1b0436987370d0222342df8887098e0ecc74281148153113c2df8886814f00e42ae80a50af20d640c7818b0152194405380df0c6a1ee40a580e1089e16fc42540e1831e062c3dc882f008209b407080aa8297063c0c587b9105e01040c4881d06b215e4328807d02be01fc040883d109e166c2b7857b06b60d3c2df860704ca110c47684bb1fb103860c7818b0f7220bc02082c50312207429c83590af219442d6817f0aea1b0435786d30e6e16fc42588e3098e0ecc2b3811506ce143c05b849910a1037e1ac8579007219442d6855d014a063c0c4818b06aa063409587b50fba2054162826d008216fc303881f12062414263844f01be1bf40ed81d90322038405586c10da6045405b82910542206a070c1b30312062c1ad834f00fa08fc132881881bf062c0c781890f6a113c0c687dd098e15bc2bd86c50e2602ac1d8807d070e106c2218822815306240c5883b0256209a053c57906b2062c053883910ad029e01c855d0af20d640c4818b025620e441340398af20d640c7818b014e1ef401c826d106602a441c853c8153029405380390316063c3de80a904d620dc2ee85db06860624412818d0fca1e94264814b0226037c0708849029a21920a5c0a7007219b4334818b031e1ef41358837014a178c42f851b089a0d041a28189104a175c0bf86d10da61e3c3ab866f0a82052c430414982be059436181128153062c0c787bd04da20cc1358837031a1f941ac835b008621742e1822b03e100e635481830316029c42a855d0312209418d818f0f7a19a40c385590a36145c43b886303ee02a4415816b007202ac0a486be807306340c587e5031e1ef4021803910ba3d541b989a082d7062c0538189104a063c3de807f108201f42ae80a91056061c0fb855910aa19a417b868b063606343f287a5014a15e41ac817f06b60d3c33e87a3088a0b1416182c91066212429e81bf0ca217d413240a9831606240538825031e1ef4054886102d601fc42086030e9d05ae053818b0152218433481870a2e218c0c4855d0a3621dc2ac885505ee1a2c0c18825063606343f2818f0f7a05fc7a088490c6214f4164868f068e1aac37380ab02d6010c070885d10ca0e4471f40a98316029c33481870312156442a82f70d16060c412831b031a1f940c787bd02fe02047a088490c62) (ReplayFast.packedGroup 6 0x162c57a4815847607fa404c4b3074110de34f8fbc884f10dc213857c900b10646a24801842a08ec7bb47f18db204c22efc3e50bbe0f8a3f6c32f04b91fae1f287e507c10cce31f833320d11f961eb903520b601023f0c3ad021a074c02647dd83a606e236fc6df18b11f6e00d847d1eb91f4620b8df68f83190482b86388f7b0cac0bc47bb9dfe19fa3dcc4171b791c4e389858d0b22360a3dac56b02f90396072808c8f4f105c35d47998f32164c2c58c6e8f4b2f3c2c78c0a8f472ef42c58bb88f4332ec2c58cb68cdf0e94337479f99f6164c61d479b84ae3eea3cccc730b1e360a3cbcb530b162d3a3a5cd630b1635a223fc47f138226f43a5479598e61644624479398d2163c6b9478f9a4216346b9478d9816162c60847879ae6162c6bc4785973a16545ba467b8cf619023bec01916691d9e5e2801916111d96711838a8ec70f9c7af476196720064624475983de06a23abc41b0eab08fc35d4753803a006c58f47518c322d323a7c41b0476057c78846fd874e1bf23a4c0150d551d1e10a8f4c8e730f9c467838a8e6f1a843838f308e3b106c76e471b842a3cc238bc6430b651c5629380788e2734b42c58d288e23066c20e8fd48e1f0a446d4467b8cf617b2386c0a301150b86146819c849f16042bf824f1dfa0b848298eba8dfb3ea447046fb871640dc2d846ed9a9a162c6a946e78c36297a371c013074e4132338c3a708f619c2370c61b179d1b7e30d8c5e8dab0e9c1c546d3875a3ecc34046d189da37da365c61b16e91b1e30d8c3a8d8b127c3bd46c380320a4423e80c70d963bc2360cd490c32351a2adc1d70d02156c7e846bf85ca3e2206fc5eb01be3f5235bc6191a411abe30c8b4a8d5b18646be46ab9b563c52354c2bb1df91a9e23d868f803a075c08683af02c2419c026468d802a00644f5468b857618fa340c019075a075c830467f893e0e3a33ecf3302c119c61b78e7f0cdf127c1c6466d9566186c557466984a2072a333c2910fe5199626584908cbf15a42b884bc8a6301c403a853102b519561ae8e590af212f2205c40b0af919262a38fa28c8f0e8c24d81a08c6b07440e789de8c53053c06a462780aa0c942be841f07c1180e1f6878a8bf71604175828b065e08422f2c2e7061a083a2f0c3e507c2151429185048bbf10a419245d980e23c8403c45c5842a36a22ddc2d509a238922dac3ed1ea9159e1d781d7202d157e0c5818f00e114ce187830d0a66157a2b2c2a90389157e1a9830f061a02d4038455d899612622adc6b50ddd15661f085470a09150e0f281c48a7f0aec0e2453d839a067218cc30d060a3f9a0c0c181063114ee0cf85d90ec61bb229cc01f081605660ac80788a6f0e9c7aa4535826e0c22299c07908ba01c2192c3f50649149619385248a3f15fc28f452586523e72184c30902b5147e251909b08e114761f28ea51c71146e2b4856b0931145e2b98577093105de2a581768a2b0b3c08e450f88e2143c23a4513866a05f2069c18d0316034a288c2730169143e29084988a171494339422d845a089c1ae450988560f947e983e089d316ec31f44e585760a1a264c2391fa9131e1728d92897f422431f44ab80660ef4255839e892f148429483e2892b0e941c6444f8d6e1daa226c05508420fd41f0444b82160132222c2311f751076109908087e320141f243ef8a4215f21dbcf3f08e90ece6f581ba876313b46e943738e8a0f4a1a3c2ef05110d1625d834380660e7a1a0c4970ae2125219ec57f0b6a18ea19dc3a7039e405a192c3fd0af90c8e82d83e4864313441cc431f81a638ac06d431d843a0914106431b8472366a18cc68910f10c5e0c0901280cb000c032430380a23d42180c0230f750bf600e90b085ef0ed41db42f5a0aa3e72179c01f20490456228811485c70fe43f6416780aa059a170c02d215d07b62e5903283d707b41ab81ea85bb0f0440042c9803e3fba162c05510610b0e02a908c855f163c83a426d80b24112135c059209509a61b28738829b174c0a640ab8b2602aa052c32d0149086626a9048842f016480541f780660cea0edc05b0df502862c980a083b30ce484f41a18b563f620c3c05d208d061626c821683070b74416417f8ba63f8a0b5c5951f3d059601882ae82c70f9c1f04161802e0ebc1b7414d80c20f8a0a5c3611c7505261d28ffa8257381414341298516049618282a0822b15cc2bb84531ffd044e20d823f1db10446173824281c3142c2b4850881bf1dc437b40ad857a0a1a055c021045606b2054cad715e6105457040a78b0a15fc1f9838108a60f82052c5490d0d01062d39072807315bc0c4818b069e157401c8041025204ac056882b014e029429a81111045029e1aa85750cee0b82052c18903161574056882b00720104094812b0ade0d3c052831902c62062052c189031615740538039008204a40c6812b0fba132434680a501c2037c40b82f30156144c28880a9105102ae3cc85d7031205fc0c585670cde02ac41440df8316063c0c487b502fe044c06f8566822706240c5811481c3029c2ae8039008204a40c4818d031604ac3ee82c9031e1ed434680a502fe044c40b80e1022b144c28888290bca2082070c55d0316062401c8041025605fc053868d0252063c3da818d0fba0b240898817014a03842f0882882270bcc135844481c3029c2ae80390082)))) (q (q (q (ReplayFast.packedGroup 6 0x123c06a82a1050e02b415d80368bc726a44bf896f135a26bc15d8663050e0a3429d44918e42103c0c7818903b609ac24885990dfa25fa2ccc5990dfa25ba2ccc6db074e26b430c89ae8923241430c890687a3075c0e9896883f715bc2bd859d0b32110a0fcc18f03121f0a0e0c5a70b11068e219825e80c7178c0d1806306ce08ac3ec887d07a201b410983e70af215d40e081f903f612642394263807215e42b7818906aa15ec1a787d283f70d9c11587d90af20d541a784ff05e20a2414581a70b1218dc28741f99c52178a0e0c367038207e474281fb04c6260439b891684c71a8c34b872b1b3e41041ac835506b60d3c4848f311c5d07ee1ac835506b60d3c4c88e2708f63d720e0c3670fb2063c0c481db038210cc04f809b046200ac0fc8e850d421c1c0fd8263132107e62bc818b0aea063424780d483830d9c3ec81db0af2063c0c4857506b60d3c12f8e9702ce00e416f8e291d0a12440e082630f9607e411c897f112a23cc338893a8f9726ac48189350ce2252a131c35906aa0d6c1a7898d11ea24f43388e2683f337bc0fc41c19302264441489ba8347018c1b385e304561f6403688850346178c11583d100da018c1b387d904c6003c0e087cb1d27069c14347cb90fa16220d1c5e300c60d9c11587d910fa1f2c2d58035038e068c0a547cb8bc6018c1b3822b0fb221f403687cb0b1e069c06983e71d26269e85588ff074e269a749cf551d0b005c00d88ea90fb15e42b7818906aa15ec1a783d900721f4e18182f08f97178c11583d1212d1f0e43e87d30f9602143e147d3831e06243e945e386aa0d6c2f1822e9cfb0f4c0fe8e6f89c20b7c01c4e0f874e383a733c099013e00bc21d4e59891612342be4e49806641da721c32d05e13906294849293833e444e04e3f85260a1a71ec52d061138ee1d28e82823b381c08e4e399d9a135c0824e2b8576429c272453f8b5214fa711c4e5043241ac23841c9839209c40e54e0789a2135c2384df99b1e23646f8c4cf209105ee0bc817b1b9f00ac0834bf19bf21a1a430cdcf17e2218469b4dcf9b9e35242788bf29b9f13b42758bfc9b930c3c1444dbd80a6087c1054d9b8a5a124a6aec49b08e104fe141847508e6033c09f814100ae03f2689c0f5001d33be00e8c73874a3e520acc0550abe15f4192815897cf08e40dc4bc98b02014c2f290b697730ab414a828681b311dc06c4bb5858200c40e44b3585be0a22579c61b1add2b862ce858895af3c9c7a982a30d920a1c14688c493d700540e78df084ab09240f181c4848b095412244ef93d62b5c27684ef1a392b5e69184f11a2527ae5f78be909d62f9a4efc9df17a22f2c2758bc893bf390427884ef18b1272e2e9806105d638f24e0c031020126f62ae847292c312bc23a491d8566070a460c4971181239603085d30419238e14982ad050d237e15e864091bb0b6c25b82bd015a42d408248d591aa038246dc2a90062235c14341a58482069246cc2bb0b52190246bc2ab05aa040246ac5050a464192469c13b06620a2a0d2c1dd0349232e296815a834b086c46585850b020692468c0310572070a467c2ef00ba082a465c21b048240c217ec01b0d62073c17e804c919301cc22b8091205123160868013018d0fc62c283f107c52306265851c91630eb47ca48a78a42132c2a2857c86e71a8c1f683729143228472948a5829e01ca451c14f027922861c2905b08e5227e1fd8380913b13bc3f848338c3a2c0220ec1cf1e1e10740dc47e18b1e33da2a0c0511065111e2a084468bbf01442ef468980261f82338c01b0ce10c5e34483169137004c83047618ea61d82180c5ad06011aa62d486a88cd31694334431d80a60c72171c5cb05c512ae2ce84aa889b173c22643458b4e0d1244bc01b0d4122560c6818b01aa249a313c363005e3e822efc62709fa177a26dc06b013d0c8626d8320877b0ef47674893829e04ea046c08d09c20b7c0ae81428c4f177c27b862691230d8c749488f86c23722122c24506b92236773816091170744427426d821611dc1468eb0835710ac73741a5835606940d6424f805a09b412748899b563c3a127c059049d221e00b8a248647016c216802f064522161b18e9a887f10b421f487b986e198c61d48798bd63bac1c54877882a1b42438c28d1b511a4610986908a7b0a3429e486d82be08fc3b24869899618fa309c5c704fe184a433c2a301d91eee27684150f751c4637786f90e2121962cd885a90c737ac388486189de34fa42fc4190da11bd637a869290bb13b41ea485988c20f2a42bc69f1bb121560af8f0c90a7005c350485182be04c2427cdd70335213630d8ce68e230744388484b85ca37ca424c54f0d0d03b60af80ed0d350c8e1ce832307411fc60af87f10d350cce199863881db1b3c07648478a5a40a241dc2390d421be4383883a8647076c21683232131211600d83af03a60584833906090871874420c61b16b520f611c883b83f63cb40dc4839843e06c241bc61d18f120d6172882890670c942be84f707bd14262e785088d5f1abc5a646ad8d5a35fa418ccf10c3233ba417cbb50c322eca416cd5f0c323572415c419103520a66f78d92904f074421b48258afe12ec31f4823847e0232410c017075e3d5240fc3a308ee0dba205c4030815207610a81fa903708ec35d481999f6162c67b481795f2) (ReplayFast.packedGroup 6 0x26c0c3856f031e06240c58575031a065c02280470f561eb409389130f65065e38c809b06b2063c0c5835b032e37fc0f447bf87ce05aa0cbc1970136061c2b7818f0312062c2ba89070f6e1efc09387c91227237428249078fa6026c0c781890316063402187e71bfe25bc37a867d2165065e3e981cf06b61c641ac819103d2026c0c3856f031e06240c58575120e010c3db87bf0d42049c0cb87c8920f026c0c3856f0312062c2ba818d0fbe1f9c35081270fea065e28385d300c2065a33ec189031a19f20cbc09b0dde1be40dd81b9054608c410682131f8e065a080c91102011f4e3e98491120d24461518fb4920f062446e87d58faa2692248c033092123360c7818b1bfe24923a6c5d10cb119f6015874d013606240c6802b00b219f415181008fa706240c682bd020a23343e989038c3a241a466c18911ba026c4668735031e062c48186a3002a37fc4b949038136233439a818f0316187435180151bfe25ea466c189057a06347ed81048e1f000c7294599881e40721e8c1cf1f6907e6009883a8137026c01c818903160d541a78491001204f417841a383460f444c141a3839e074c4ba409b831e06241ad834f0e3223340fc802b00b63a5c0d1809a878737bc80641f983f2000c24841f986b60d3c38c825d119a063415e80ad0922392400483630af2063c0c5857b1d5240a42af8063078616641eb83d9034e24440fc85890b361c3a466c56f0aea2334280467d8056063c0c48e970cfa026a47bc73d0e8a365c47ac6a511e73cf46fd8df291db006c35148cd83122372315c62b1be522de00e819c915716442f345618af215ec1c3856080c7063c0c5855f00c601ca2b0c3c30ac122560ea80769113062c0c6848920790f3e20b876d1b720f3a43ec3f91d8d1ffe2cf8f368fe700540e78dac8fb30ee470847d780be04ea3e9c4b711f91f3e2d085ef0c7512460c4818d09211f2e47d810d125d1c3e38789a7133116e60f0859f038907560ea85b88f870f9c6e2470f934e26741d688f68d2b3cc4315cd991e79176e2b785751d5a098a0eac1d50012001474e867089230af408041d583aa124431584e10ce21a5447a8e2912523c943a285db07a51a560c4818b02760b7c27084910426176c6e2467d84623f3a322c189031604ea315c189031604f433845db87ce1f5a2dcc56f0aea140413145af8ade15d42804491831e062c24880bf004616ba05fc491031e062c05f85af80e60144338419f831e06243e78644817f067c003835b06aa02fc117859b0bb6162205fc01f0b72084c2bc857b079602fc2d783af11e223ac3158291120918ae0088da88b5f0d641ad81f111fe24cc4ba857906b2062c1aa8575031a1264150862b1391067e2dc849106b60d54117857906b2063c0c5857b0aea06342c58651033e01cc00f81f10796126415080bf0b5e25d44e488ff126618ae148847d0ffe011c3f945af86b20d54150818b031a0ebc478890511d618ac14888cd0b5e1fca0cfc35b06aa08bc2c585b904260d640c5834f031a001434a867d0f8626540cf80d50e1e389a0cfc58b132611dc0cf86ef0e52058447a47c384260d6c1aa85b9045e162c00286951e0219f23d8cd9f166a07f2315c47d11d6075c1d788ab0c5622da3aac9810c36261a33ec97512f2062c0c6875501aa249423e867c8eab11dc33ec67d11e11a562dc8017003a23c22dcc2130d2a262a0cfc5790aea067c2dc84988d2b25b4780896d002a23da338c56f0aea141c1314491810e0d6c1aa822f081225b447b80150921185e2b78189031615d42f1c501027916661aa835b07fe08ba248c08704260f9c1aa835b045e10244cd898b0d461a843a287071cf901b60368e748407106c1c740878922080c1eb80630ba601841b1821f04260f9c036800f0b3200d40178033010e1d540308363001e00d400b85e31b563c3c0c389528bc7061c4a8408786b60d640f484e10bc6005c30b890d12721fc40af82df1eaa1a5c1088e150462021c02180451c59185e00b818f031206347aa80011baa3c3c6e5890f12760114023815f0f59178e27088f111d223b400e87f105be19c22ccc2230426063c0c4859904d6059c10085e311e2007433845e3802e1a542f145998c2e16623aac18711dd185e0308363001e06cc01b82130c2e005c34ac695002e222234ac53712dd185e10988f1003a21c4056459980c20d8c00784e10ba6185c47888e911f223cc00e803111da061c47785990fe2240c16f841b1ed2084230bc18700c20d8c007861712a62564485862d0b3223844b1872508361a5230bc01700c20d8c00784e10bc600c42cc861702fe0b7c29b89130fe2250a30bc031002e084c11882010c2e19c63b98da88c2f25bc48689771e1624e22ccc2510b31178e00b853712fd16e614680d28b330d8c2b781890af60d6c46a8e1d11ba00dc30b85b90a7d124603183670af615d4111840c8407018c01c8203043e084c0368223092223c400e89051b520a3414880d311d512461f38189031604f41b1800f09221c84207803905be005c2cc8035006610ac1cb84750bc61b6c33889470c3a253a36dc9670c3a2572338c0170ce2245c3aa89ba8ce3005c3d88755113a273a2f1c90f1276254c4c0889d131116662078599002e103c1b3857906b2062c1aa8575031a178c1d3836d0e4a36841c4849b08ea)) (q (ReplayFast.packedGroup 6 0x2f4410810f126624242ce815f073a011420780430111043e1d18063021a01140af810e808b0e8c031818f0312063407487ad093601141cf81a11c5a16740f4410f88ee001c0ed8167021e2464239859d07ae0e7205ec16707ce001c2bc8903010e15bc2bd81591d0a0dcc0ed8f5d08ee1a4c366806311d623a423d815f025a23f405e8d5d01d10dce00381671206021c1f385790ade15ec02a81590abe171474283010ac23d74475847d12090c0649688f9060225ba061c10d1ea61b24061433f8b16172c1b18ea08603240c0b383e700c604342b086c31359056600f8158800f124418085790aea001c24c89031d0a059c1f3856f0fb63d7423c89310a0e11ca180c18b0aea059c180818f1206021c725862d09c212442bc84991d0a0f9c03185af08e20a1c24d82a3067e3c9c6e988fa867f12440038619126d001e19f85750af6059c028840d06e606240c5813b05be063c48180871c96000c2488e85000e0f9c2b7867d11f6263c2b088211eaa37d44d189b3074608c42ed467d867e0c04270816707ce0f4c48184911d0a37422edc0990fa50dce0c3833f82ce12444818e8507ce1a5c39f837308ee26d44b2833f0762138423989be86e712444818e8506e6059a248c9030922007400b8e2911e112460b38903003e06340c5876301a90dce1f38f5c867f0f4c4da43018af215bc0c4857b060504b6031869b0db204b2170c18f031601dc039805303a9098e41482390d260b7c6e041fb85be37d2096c15f025a39bc3db41f785be43020cdc6f105c1059e2b7818f0312062c2ba87b3120607dc09181670fae141c01c807700a6088c2ed82010022000c00f80990ade15d4091850700c6066c0fd815f12521a4c23a84730d9a126c23b80e91eba1f2c1f684f1139907ee48a84f1123d066e03187f1122a0dcc48d41678ff6240c0fb812300c6098c0a684e120ca01843d9818f031601dc6ff85db00221fc444b80030022084c6d48001051a3754144819b040207340b388e906023c3c48c890f03f6071a131c56f031e062c1aa8575069e0bc444a807704c63ab42e28289042621c44b541f78ff624d4490893512061fec3d980630ade063c0c5834f0cfa2554232807700a637fc2ed814d20ca084c008833f09c2076c21586e50d0e12440fb49359206063c0c587d7030e256c03b80530446176c1538011000623bc19f88210f1616744af4917922e24a60318929136224944e2492980c61fc444e84ed136d245e48f861d122d249e2788dd2924b13c43f84921830e035c4cb861d132119f62b783550aea0d3c3d785050cf9244e02d9094920f07c429f4903934218644cf48cd8936236245ac3a71f291fee3d981f3112a1fea44bc90d11e2076c2b0896e912b15bc0c7818b0aea00441318ead00e51fee0c7818b00ee1f9e1098f888fbf08ec6fa47d7831e062c44a47d38b3a17d47e647b38ade15d416f80391d5a1eca3e6c5c91c3d1f266ee8f308f6f057c7be47b385be0a240c7818b0c5a01ca3d7c0390ade06240c585750a0a1f5c28047ab8ade15d423284eb0a02067a38cc4771b6d19f60a682f08bb7063c0c5871880c700f4031894c800f0034003855e817f0d842e88e1e80c700f41ac818f03160d5405f862d00c6014c6ff80730abe0a84043867d127d018e05f862d0bb6018a316c35906aa3f92031c03d031e062c031855f0c5a24fa3aac2df1e9919f64448754892312cc46c43cf8b163f0206bc189031619f205fc49101ae02fc1f3803d127e063c0c583cf00aa01dc49085c5042624e46d188970ddd02fe1f3803d127e063c0c5894507da252403b80a1044602fa06bc3cf01ae00f4248893f1242006c1b8872b007a248424888ed127d1d5630d894681af00f4248893f0316063423b847d01ae248238cc073010e157a2e2c18f031600846ff80628a77198c29d4491807a124449085c505221c6449c45c5807a124449087191272006401e818b031e008c6d482130abe01dc0298409127a17144a447198046062c0c78ea90b2a06c46ff81d48cfb13fc02f813c87070e8c1c1462d9d520752248c02701a50f3e00f80d283ef1fc4350895311de25443778f0e83d30d641ad81ee824f1a8c27088b482031a8438840bb891211c201ec03d0312237448188fc81370a0c069403d807a1f4c38c809b030e15bc0c78189031615d40c6810112a602ec02280470f921eac3d681f7024e25fc3d983a712fa065e754850681771c6401e810101761d543e9871903ee222424840bb8fa60d6c38c8359079e07a40cb803d020225a4493862d017636b2316c7d3032e1c6404d818712a615bc0c78189031615d40c687e7024e1fd4282850703ee3aa4248c97f074e25f21e7c09b031e062c6ff403d8fa61c6404d8359031e0d6c0c68015007a004c01d803f0f5e233471481e8820304041e787d30e32026c0c3856f031e15ec1ad834f031a07dc4ac862d075a19f44ab895f12161d344b1844304ca106c11f87fb00861f321e7c1010fa6026c0c38189031a12444ac862d075a19f44ab895f12160d7c2c687b7057a041424d88650b363f044ad82a7079d1ede04d818712ba063c0c5896709d63aa44ad4197831e062c0c687b700861f7a080c19703ee1f240c4818d006604023e4c7d30136061c2b7818f0312062c2ba818d008a011c3d587ad024e14143d941978fa6) (ReplayFast.packedGroup 6 0x3521dec58109fe017c1de46db89a20352361c14f11911a7623a803302cd10f62a380031c9e0dfc229843d0d3311c427981968cfb11d41dec3bd08e519e609c909d11b919d6144883f038115ee23080b481f303e478d4391899a0e442bd4503866e17fc281825e8ce300240018078862b151c220430b8cea0c541854667890a11ca32ac3dd07be160400283848c9309fc2e190788c8b0f047084637805618b600f8da686570cac0be46178a5211640c545df847e08e456645db83960724702828b060b0c14194818881b3000c0ce836f051a03622e2cfa50b2207b40c6887c8b5f12040c5457d83ae24ac78a4393872615ee22983c88af3105411c8dec8aeb0d4c1a4820f04161744132456f996a075c61345638776062a212c425031515860e780150de9157e30d8c328a8317dc8344525982208545f0411985aa046228ec0270912001a17ac547101901062d580411f2e151c0c541038a8e148424082f5031606347a240398206042426b80388273237425b810f027211d2255c59d0066398c6ce84b50956151c1f88f9709ea062a284c54b0aa211d2281c557067212462e88686884f013c02989d688170efc1c043f188e2192423a43ef8d3207f20d1c58d070210040d14007800e11c20dccde903710f9614582870a4a0c140c44007800e2282122c00704890f5e0038e58877b001c460437b800e14721b9c00707e10d7600388a686b7001c71c4359800e0ef21aac0070bbd0d3e003840a864b001c2a04301800e1f9217bc0070fd50bd6003842685c3001c19242a7800e1422116c007045904460038110844b001c1124243800e090a135c00720b5081e00390508403001c82741e9800e0bda0edc0072105075600382f48383001c7bd41a3800e3ce20cfc0071d9d065e0038ec4831f001c766418d800e22620c5c0070af90626003835c830f30ec30c8c3c82d3058400b8f3282cf001c2bf83a10a8e3e5c238851f07dd05661f98167000a0f82096c007025a059c7a380bd001205620b3c3b507e60f841c080091d91056645383e4825b00141bd83e0821f0af414540e780b6158a01cc2cf0241001e003818b031e3aa401c8051004601c40c381d481af1a8c39a838881a7418c07340c19cbe0e1205ec59d1c0102262d38638810f165480740638b223f12021c6970e7e3b6a01ec59107f23e9400283808073010c003835f0ade0d542bd834f010e00e43d782df05e2387401e858910b6081c10480bd0882245c4b3895d12b61eac485403d800e0d7c043834f06aa00e43d782f11c3a169c2cd86db069e0d54178856f0aea141402187d50d261a8c6d08745007a26e44dd89c5008a26c4390840f116223f2022c4151dc900f6031867f093e103c30e8721139e36544db4039810e001c1af856f06b2063c0c58355069e2224022803908ea0bc470e8687007a18dc1438dff054100f601c800701820d7c70e8475096600f42c4885b040e082405e803701110306003888906be0d641aa85a9057613942c482a11bf2081c2dc409b8b421d7a043c007031e062c754856f0aea141c043800701ae000c004818f031611cc1bc8072810f15bc2ba8507007219c400385950b1a035c0608003001215e41ac86510b2215fc01e818f03120d541ad834f01a609ac01786550c7218fc34382a301360a0c12b849320fe084c04383550aea19e4021835903160d6c1a7818d021e222c4c2898713121b74717410f831606344e488ff1266068c33340d38ade15d4283803905be19c4003859100861a8c3a280d312b6259c4ae82a709d60f4a06bc34f06aa011401c808905e1034e02189168113001c1af818f03163aa401180530abe01b417040879c6e18644bc408384623b8a022c0070ade063c0c58575032d010e0438045000e062c0c78ea9002215bc0c4857b02b204b401c804300a609ac2af80890402034c7ce843d033e035c44489df002a020a069c159025a00e4008828301a6043a0acc045000e00440c5818f1d520b842048051030e3f7a096c0070316063c754856f0aea140c444810e810f021c08740d7808a001c0c5818f1d520d641aa835b069e035c00c897112a213c471b40d7925e248c2788936810715bc2ba80070316063c754850300720b7c031818911f623f4477815f09da21fc3e280830d39021e021801100a6157c2b78575000e062c0c78ea902b222242818039040a021c03e82e106be00f481d806d06f2070401b404380220114003818b031e3aa4170840906b60d541178042810f011406b812d010d056600388890c2d04b600880070316063c75482e1031a0114204804f1fbe043c06a837906be3872087c045021e23c400c88ea821f01141ac835506b60d3c00a80131ca9035e02280070022062c0c78ea905c210242b785750112013c2af8fdf017a080401c86450a0d02f62b7818f031215ec7334089808a021e486801511d10116003818b031e3aa46ff801103aa010e7258670800f001c2d38372800f001c021805f01ae059c481808707ce15e42b78189031615ec0c387af027a0b7c1eb83ff02b2157c2e28e8500063d541d1839d060205a41d38f89120208544784043800e059c481808707ce15e42b7857b02b2010c49187db12c9010e48180070af6059c02a8579010e15bc0ac8e8506e6076c1f38f5507461a4c36686971c2a3d742af800300c6))) (q (q (ReplayFast.packedGroup 6 0x35e430c8d7a880f2bb430c8aee825f101c1bf40b9817204ba4ddc01513f526e680389a890c71bc443148c59b563f4233dcdd9047e0a8c33d48559ea61b24462480d82aa103236ec8550d250a768438686823f00a42ca90b502320a7408f8e5281b71b7406d41db82ce12b42bf806103b6203420f89b789e6062a4dac4a9073126ce2d389b1806a26be27289ad8576176a4d5c015039e20a2139c26f04e614c2020c52121360102100c201051126a60eb80150339260e2e889828adf06442b74537802e14da361c0510d85260615d8df892eb00bc74f48c980122322020c0350081234e17688d2913f23f471147e18fc230ea1cfc975073d1bde00f86f681370d8c04d46498046227a12ac59f04a9185e1738e868bcf10e44c0439f8a460e7a2a7c4d30c2d0c762e8831c862318fc2a7863a82d7102411580a1010e00a42ca8e8f02d60c442f385c90c91079e0c4822503ce021a43fc3ad03a621fc797404b8036043402549a786be3c124b4c3631d550d764b4835c8aa3190431d865f12d21544267818a934b174c7f049a397de18645f6426184c209cc4d0d02d04c90d0e2d183428db7085453b463186a6056a26ec4cb0db50ce6201807482f70ce426e863102f5097e1a9825e8f9700743e54813846e15820e0c32903810c5e18b88128c2b09ec30a499f8a4615140c5499d92e2293c0e88a289337169c259839893331d14352873b1baa08547794997857a043c25b80a50bc919d627282bb0b52176a2f2c28708ea11c44af86410b360862108c5d105960a0c2f282450421083e02e82ef1e0619d410748c180660d8415e810f0b4e23042c441c3874e0e3204cc2b90062015c0b688db02a20a2c17681890386091c13e809882a30544174813a857f0afc4cac2b103111b7636e84709327005c4c8c3a70faf1a8c3bd872b0fad202601785a71011263e1fc859110fa134c1c2498d88323d8c82c498b8b220fe47d282e307ad10a6214841f03161354450498980b600bc15343d79cda3f5c22983d6930f0e9c20a8f94930b0bbc3c4464589aa19124c1c25700b20834035809c930300bc7bc42758ada173c13a497f8e561bc43928d9712fb06ec7e488b692f71b8c73b8fd0837f09c419781bf04bd030e00980c28ee300d42d581c68e4713f416246f7829e392a085c41b1f7a08fc37b87710bd5036600b86b11baa1c8c026810b01b122c600988b08f7f0e8c3df49798e021dbc32dc65b0bd925de1b2866a92eb15ac2b88fb692e7310c217c61d189509d6217827492e3285462281d318390cc6198818892df073c0e88a3e92db30a451a81d7196d15be4b6856f146525b60e781d114f125ae01882b912b925a62b685770979259e393873f1f2525960cb83808347008c0d1496387e6062a44bc3a5112d0c4e1898f8692bf0a2c31f863d0b42029249ac033126925762ed828692b70ef428e4159883e05624acc63f0c760cb442441cb8392072c702830492af163428e424984920c12456c14f115925364a68a4692ab12b44a9c48503152546013859506270a6c100c201050d050e039831300e903f607e81428fb300a43ec494f89da1f424a6c6191489252e00c89e892930e943eb8494928f108c1f045558aaa025c2894389874e005c1c483d5093613841b7847708dd251636780e892871334238493f8dd20fec02a893d8b020f8249dc4fb12c1012e856804a92731b0c1f0471780561c2221ac7170c7d109621a8424926f0a2414382df054618aa49ac4bb035524ce0af8e449263005c4974923802e0074491892f944a24b630c8a2292570c9c198813a9253298430c8a5e9247245414d84e492430624059807090f3106c43c49158036005c48a491f82be1ae248dc04f1ead24664718224922b27dc00d80171229245e4fb89158c3227d2487c61913ed24367d582c308660f1a485c189044a079c0d64909856e062219bc2bb066d24164828d350c3a3482482c6190c36348a47fcd110d171864687433791fa430419b8249060a0a1a19bc5a911fe0cdc47e8687109215ac15d868b055e1942481c41b1035240630d8cdc91ff0cdc11288fd855238fa47dc293038123e62a588f90a0a038402d80970a460f8247cc54b1f3523c61558295050923be02d901491d7000c474c5a70966239e23a83a188e20e847cb85470a42426c0c548c18b4e0e843208553065a17f434348698966143a1cfc54708a2062a081c3b90b3a1634259839f0732000c3ec810308e90b361b08ae084030c9c0d881af059a080228ac4d510d1070e12381c2823b047426b85151cd5229e1d28e30912f006c82647898512225c1454383805216543c481ad051a0734462889b08ee0e0a450c47308e213cc252818a913312847d5854707fe008c43e8591022a3a3c2698e570315225e165817f1fce42140e048958b563fc2444c3a3009921fe7d8804c90e321c41d28a0890e33ca45fa48299bae0672406c5811eb60dea195c13d065605023fdc01f029e1b747f647eb875e075c45b87e591ce16ca3ebc49b1f060dba38cc47109c21c623eac0fb02851f4e6c5859318f51f2e1d381cf1d191f161f68fdc82bb057409e47b383a222da3d7c7330e521eb61c5901b06d91b0e00186c2877b13fc1de84748f5702c4039469d896a1a723b1c4f51eb5131624484c482cf059c23a46e5896612dc5d046dd8b76) (ReplayFast.packedGroup 6 0x15141cc85b7013504b61ed842b0b9e0f8429183e705ee04b40d585a313120d8c2978cab15ce35c42e187070d6e33ac13a89850a0909d62a482748d6f08dc40e8df318c60b7c2c48f870f261f6c5a245c3825a06ac4298a6c8a5f06ac297854f94ea1864539452f825a173c21583e107ce20821edc42b1f550c0600b8ee720f904b60d5812c84bb13e44db412d825a10ac2e789351fc22e52096c42b1f5604b40d5c42b0b9e09741f08009096606aa12ec42b0b4612cc0d58399001211643fe84f90a9e2282096c42b025a07a602a87fc825b209421585a30b9e148c09684fd04ba05640f4425d8d6e348a0bbc4fd0a460d8c3c58e1c825b10ac412852306020f6c27080dd0b46173c4c485e102ee14141cc856b0a92181413a860f025a16dc2e18be9159e348c6468a4d02be09742978ed7188600540e7887310ea195c3f8425d959e057c06e825d0fda33241a5832905ca389444148258856173c02a83e083d307a44da818a9033007400b8a1a902f073c4b847b183a616c2387c1cf116d0a9e0028003054d04b621583b90b1a04b43878f46825b173c215812c83bf08dc3ee41dd83ba077c0c447ad8772179a3d1c3711cf21c9c14687b08f4300244d647998802008c73447979ca639041c0478d85d606223c5c99f0a091a662c0905f08761e2c34c84728f17125c269818a833308540cc424184820b9c0c44041806a01023c3c28d1b59066e00a902f0b660a8c3b5819b050d1dd627c84f30b5e11c2334c2bd0cd11dce4d48f071e5d1b7639987290dba0e323b8c6230b651d2e715846d11b2390c16980a48e27018433e46ed92fa1cd221ac49b08691b7624d8f831df11a7e0e68dac8d3b0a8c42746699c92060c41245dd83a200741b4c97d12fe0c8e39a894885a70aec1698e1d001619a2169c2510b020aec29f8669050e0a2c169800905d6081a0fac299217907561de809a836f106c77788148343126c27087b88327385c7df41678c36012a098c58100b2095c2ee820c8257186402540d38d461d141ea8f591db9012e0d0874b0326205c02586ed082e1e64389801d1bee13840c9881700961bb40d0874b082e1e64389801d1dba126c23584750f0d012e0c988170f321c4c00e804b006a309c3d081cf0d3a06dc025c5810afe1a7c3d0804b1032014c0ea824d04822f244ca812a8097034c613869f0f42064c40b87990e2600742c1857f02562b8415187a300961e5c75b86dd0f19012e1b487990e2600740258ecb1be9034e613869f0f42064c40b87990e2600742c182311f3a1dc415181cd15c21e8c098878d1d6e1e5c0868f5300021b3c35880d282631a7c3d08ae10f4608c47ce82a303421d2c0c988170f321c4c00e80ed02be1a6c780849b0db207d40b3832302611a7640c82370c8f1a846fa86ef05be1dcc0ce43698f321604323881900a6309c7a186ef0df20da453b46478326205c3cc8713003a0da43d0869d184d0da60d0874b0f321c4c00e857f006a1e2a191c4ed0f0d093e6ea8774836f00243cc8713003a00d461387a10d421bbc0db419383261a7c3d0802d184e06843a587990e2600742bf85370f161bb20c9cc2706461bb438983a70d3e1e840168583009e003c00f8797049e20643cc801d15c21e8c02580011e021ac40c9889a86471a7c3d0802d0b06013c007801f0f2e309c12788190f321c4c00e857f06461e8c00086b1009604ac78082a303263c9c323889a80970f9c00e8da910aa030c1098369028a012c051807686470c8c34fc7ad184d06de3cc81cf0e2600742c08f0f033a084c146820d04620a1c151869f036d251600e86a08f5b1e643898739839e00742ccc0010d2637546cb851f9a1e0672191cae10f41076e16f878883430c8c40c8b350e561e64389801d0b06309c39c87a103b61e1c0d086ed074e14dc1b783e708f641943cb840f1dc21e8c0188eb483430c8c40c824f102e160c01a81a11d6a1e5a0edc3231032093c40b8b350e561cd43cc8713003a166437680350342147c0ed87968b330e9c29b836f07ce11dc832859908e11ce66138799064620640308713003a160420ec0010d2637546cb841c897b1bbc37c841c83f708dc35086f9037a0a8c0fd828a8647309c02a8323102e1e64389801d097a1e8434ec1cf0de912f619188170b061ce43768035001e068400f8796834300d459a872b0f321c4c00e869d0f0e11ec1b783a3097a29e40d082a30f46126c793469d877a1a740b3878d0f46126c4a24739966a1cac39a87990e2600742c083a70f590c8e59a872b0e6a1e6438985810afe0c8c02d86ed074e1ce47fd497d9bd61bc44be4d0f9f9206ea613ca7b0b162a0259ac7990e2600743514ae1806229e615c84bc94ef10743d04a098c3a362a4cfc58100ba17ec10741cb805a072a2e3c01d09a31a5c351873f099f1cac7c644cd804610041bf44bd8afe25720f2c4d1133d0486267845d133d032e16a80cb024105962c0858502ca0794326863f0622171c26684bc93bf0ffc489479180c2039c4898433042e095c3c884db20fd224e3618eb68f87014444946f5846e1bd2038c07100e6084c3e147bd883208ec6f643e585d62ee40c441339b9a027c01580030f7a04cc03941c98afe26c2095c035039204ac1f249cf892e134c4e6c431031527260098a10928b057c08689451ea527161fd8912937f)) (q (ReplayFast.packedGroup 6 0x1d2453b4a95981a186460541b98bd22a544e681b914f123de20b88c191ee0f5237dc4150df51ad60958049149a14962598e0d08e2120446e87c084133d643b6404983560122051c0591b5d01260958949154629344b1835f0b1a162428e8673135a0a8c460852514162b8453b8019039e04344d581bb109e0a3437c821305121ad417382090092028c01185308a4b273450580191e020854292861918252b865b3861916c9282e5888619161d2306031869d118200644e686a10df206f40dd8239039e282a567c95905152a8e0818a4c935b163428e8287051642a44d648c196162c341db8b06825704ac0d5c61d035513a616f8db08257268c0958a4c8977014c18e8bc90bf606221a2c2bd09760d1427488c0825704ac4a4801d12c613444044a77941e26d630c8a0c9013304c30c8c1085fb0e9c17e436997ee1e8c5ec412b86d2202452683651f8226dc4a4801d0bae04aa404c5ed14991bb608782bd12b10da64a4880914ee293400e85d70dda25dc095ca79025607441b4412b82563032376c963152a1bb44da8a8c952b30345ee8c0908c62fd253bca4d136f12cc4db4809929220242c58a7712ee293253bc96314ee258c4e68a79076e2a3660b861918290ede11c83b7082a1c0439e83d503fe138416f84751dee0a2a53ccbfd0c322fea53bcc0717b6300c2318bf290130d842c5866b139a2024526cc070c323012404c4b3131211c41f882a308ee20244cd83a31df21c943938d971b3e06f44798239154527365f1861917c126de23a847107e23e8c4cd8f990ada0f2a264c01f111d0ede11c84150ea906e60e88239082a13240dc86f909361d0c1db4673896e19ca4dac23903a2007432346ed83a22f645ef83a5082a1bb41c54999882a33ba4bcc3a7136a1c3a40ec215046e20746ed8f0e8edf085480447558ede17aa34ec35f0b223f02031c35f00c5198644582a30ea9197634e87548bdb0d941e74463847210544bc865d0cc217b423183d492f3105411c857912f207fa3d1c21507da00744cc8f8b0f4526d636e86ee8eab0a1c145828d0ea9112e08381cd089525464a88f86935b1f8c2cd89ad111b0c444464669897619a446049ad8c9a0a824cec5a905b60b0423a88dd0c812656146885486270094189498988ea11c42f288dd8a923e8a339c47508e219cc46e474b85761d2c14545b9874e3be2157c5b903820aba4bfc47301b625f6293850690ff004c086887e834712bc1ee83bf034525c6854828b111b18ec19684911c851f764468ef482c3058477387dc874312d401983a11b392596238851b1f45258e5ff86191801255611f887892a70fb42154949979e18645e8466588da1992054c0a91292358420b8d4a9293106c20c8d38928f1524320455f8abe30ea4a1cde9037524f654a8b87082e2e2249ac4151bed23ee1d68de10fb916f62de8df08bb70aec2d480310bb63ae2455ce07023519ce2848fa28a1719cc28586669137231c47d441f903a376c78a41738b9622aa0acc3b5083e05640b9889a9143228427c847291eb008c0a1425f8652097c178445f80aa050a22ac32d0d0d00f622a845f0079065e01381968d33008c03c4197817612240cb837e86f70154242869909120dec256814308c2115c49e838086f71204242847506f60b140cb889b8b020e0234cc4ff077a11d44b282c4889f0dfc1c284530d31108e21189cc873b16c4227889a82e7000c00283e10b0a0e7201cc4b1005605cc01c488389a6250a2e2c02300aa171243ac4f30ccd21ce832818d02991416242825d0316141423a486b8b9e0f841f1842104b91fb62ca8ed686870d0c18a8d9c8cab00ac01c46458a4614a423745af88ea11c427d85ae82f3027404f802b1ca205e2288c02f0735117622e8510895b120412e44298b4e10a419944a39e76170c001864487bb132c4a94397894612b41fb8655072e16041ee46558946107c4aa825d08e50f7625684a307ee0e5c2c283dd076a1fb47a443dd895a128c1fb895504ba19521cbc15904ba0f721cac0550046003c1cb83951fc2160432448258cbe0fec0118fe11fd6065c1ae837e9043065c3244817804625a23fec02112d1125e0c5849711411fb600183808fb7062c38c812f0b1a0f22097c023090a04ba38cc48510d5124e2b9857709251c1610a8dfc8d6f1f74302cfcb0f61124e24983b51ca60df400184511e91170e2ce83b90b1a184a1fbc3f712c516fe16f88148a5f0b94806870510a114162a2854d07b913f602d89468173057c05c8f1c88d31d1439583d308d23692267cf931b723652254c745099d10ae25987191c1907660ec8550808316ac238804108e90f6e2d48e0d0966010423843599bd623d2153c05f09fe0dca13ac61b0c3a340a0f4c359133904b6096842b0b9e3f8413a82a703d10d664b8881703ae323a1aaca8d00262762153c2a70b4610ac2e783551f320c84314805507c20f9c21585a309520e641d189151ea909d621585cf00aa1ff48108fab025a11942d185e10a0a0e6413a85b705990bde30e8bee83d3119448241ab8c3630620bbc61b160104b621581e900aa04b40bb842b0b9e0f840d583590856173c1f0852305ee168c4c485e10a0a0e642a486050c1e16fc3f6863c86b310ac2d185cf09fa0d541ac89b482ef0f6c21585cf07c2148c0d581770a090f6e096842b0b46) (ReplayFast.packedGroup 6 0xfb43c08cb28423040c10842cd89e2230a108c0bd07b616741e68365079e17d410884ab059a12cc23a83f1073213841d185b71b8e387464244ab86ca17d42688c24859b12ac2e8899f059912ae1b285f509a23212108c3cf017a0f6c1e684ab18fa2de464b8ab70ba20b344cf8a0d124a0b7c144828b00a608421e7c0bd07b616741b28b7f183630741e7895318492dfe1ed83cd0b3a12cc18a847508e2138423b8cab07e232345bf839899570f341b2856309f641bc4494c9385de0d1c73980cf1e3604ea646cc9311862ada4bac2a31ce521665c683cf177502f61ed80bd1972186465b412780a2220c42c88a50a1d02f61ed83cd095602f45528c2b16d210e40938a0c817b0f34255859d07b6049c50684b308e20fc423b80bd073225d45bfc3a31e663be24bacb79192e10e455b412792ea103c259812708e925d625985638b3a11c423a839909a613ec27a856288df2dfc55c89251971119e0c584f508de14b4195443985ca249212bc56902aa13d4195409d8d461cac233836e80cf0d844ba843900b2095c017809d00ce08322d8cbe71f9616c2586c409161930ee475888e984f084c7804c198ed21ec23e6c3610f99305e5c286691989305600c801513dd304e3e1808f0ded0fbe16f83ee9823234c606c22d1817246c0c44c0986c2370a5cccb9106c22e62603cae114792fbe399872917de070a387c1cf0e1d3016238849b038529be5708a6e9807016420e465d842a1972600c02f1e752ffe00a86e697f72b845254bf99f8610241df902882bb13840ae43458b3a0d120c9c419047e064c7de485d882a21725fac3a7002a1a8c3bd872b17df126c7c185b88c23105430849d1803227425f4c01906352f8e2db899a97c3164428e4bdf884a266a18ac4b31c1a21a42388577062a3e6254bca9717092f760e78fd097332e6c2fa8b988343122470181a108e12f6e20b80d297b33efc710867e97a7005400e8a4a979f08740c4437d8b220df23aac41b047e1d525cac5f51a112d9e2c683c10c912d1625b847493073fec77883a308ee137a3c8c01d1689044e0898dfb036d10ce3c8802b0866260c4894b65874e1eba537d00314dd2d1645a840f07c20f9c29b4b3580d609824f8c019002a27c2588c23709d2106c35e8fbe91eb01541fd8fe11fd61c2404888f4961f00645964631a05218c405a468d803a1a32586c22d00e92a5e5cc871b152d13a638386f9047213a46c9470f8dde1be4687870e9617073c53d4b07851a27aa570c0151547073c550c6a10df206ec1518287051a1fca54ac1c31cfe16e2479c7070df223ca130c26104192a3630d89e29417007c4b4431b83a216620c6c31b0fe5029e053818c939f074437a418d8afe3b5401183fb1fc206347f540a780aa15fc76a86e91fc2029c4e7431b851a0c6a4dac015086f073c21b499980b2095c83f49638356188452646d3882a11ae76e846b1bed188602485a90c42252433980490b42169c506857f12c6074453c89990a3a2a34570841514161b4c4da8019118a30624ccc9a3141a252402485a112c62a544cc8a8c952b169c53c4a0d91ee2a524e6c5a90b4e2f4a4d7cf430ee126b627082df0f7923de2cd80488dc30d6447b87351399078e23886e108e506e61d38610809301240f182d3009206e40f189ad141a136615d89af050e0a2c567800900060b5c10c82eb048214fc10385811ca60e1422c84d9079126b602489d303c51e0e39987430f05078e0d581b90092078c5264871839a14fa3f2c48908e2380c370c49b09c236fa2a4c4e11c050bde00a8f0083c70aec4d6890683930a4442a41b983720bdc0e441b9839201242a483870dc22a8415d82d3050e0a2c8548acf051a0bac32182d70482062429f81cd03c622dc43887e503712a86370801d14ee012254ec4eb1bed29de15d8287051642a414682f106521a7e34f853e88d30fb423446e18dc207224d8c9af0016425a2a4c049039226c42a44a0f87ce3a2a506c9b100910da627588c283930da4526414b8392052a483c2bb1c560a2c48382f086d30da44d1496792ce05221b4c36900920aec2728e2b13120a2c48382f105a6281e6f88ace920f0d2c1a68329120d0da61b4804913a70aec71582d305162b3c175864d12ff062412088bd83c614fa1b4c04907b622f44bf8368939b3d646ca499d882a034a4bfc9630576139433a8e2b13120a2c146802d09360bc4194853f039a22dc3758da10eda274c1c648bd917a2f1a1b4c96317b200741b282bb0cea0da4145802d0bea0b7c55087df17f122f602488bd12c60aec27286751c5626241458003005a126c25782f11406248c54e834b074e105c1508e8108ee25fa4becf591bed22fe7ac83d4917b12dc4ce480989363cba3b8c1d70dde1da43b889a88e23075c6d646b580321a82024c0490c432f5c30c8bd48c3f0e94308c38b1df61cc423b873f1e7e11ca024c1ab0091152630e8bfc83731874606419b804e122470182db08e2036c257897c8177126c05d404992921ad40248a4c825715243e0404992c604ac02481eb152a06e434e850b0c222a3453b835f1c3a074453c83ad03361c4430f862111720ddc45f4711802a174402984bb0e222ee478c8b0e8c2320240e885e9139a283c5038a0d082a198c30888bc939b074453c86fb875a1bea0dcca950372273454680631012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25944ca84e10976103c46084668083168c03d8011006a01044ae88fd1d3a126c15182b3034a27ec23387c109e20b9436b44598086055c03d83cd024d0f6e0af84f10d71055e1ed85a307420bcc0218011079a0d8425988e9151611c40048483084a266c29288e70bea0eec22c9029019e055c70543db879a049c1ed8043079a274425a88e90066383454584e10c422adc00e80151376247c5284ab79e26247c514496592ca11d2527c2e5167528165278a049453311c00b8a20940b2c3c61649bb93763c4a4fdc915140a004c58447c1922a29540098b3a8d0f24544fd80131605119e48a8a3900262cb21dac9151452004c59141038b4e040c29285a70966040c1d088e91c1a11c400484f509f6120423387c1076a266c212868706660d2c328407b8d1a01ea54bcc4b002a2952545c8e9001212cc23884831c1a169c1d0804300220f341b0814f09f6119c545889300e611844cd4a8b896611c424185a7069e1162527c01d00362c52506ca39002a30b225acf35096927464e889d5003a27624e8c015002e2aa24c3c98713a227524c3c01500262a2a25acf6b18390fc6278852e8737165428e40bd8df21c1c41e4043817a0f340218127930e049a1a1c4b5006611c4287851709a60d0c1cd4043817a0f342d183a1096623ac4718e0d09c20fc42f785251362010c4ca49b185363e1c425c137063d0fc608183f0888317bc29285ef11d612cc23883610b120c4c1008517132a08642208088904718645ce47378e6e3cb437a442b846e05821bbc419104502f61e6884b024e0f342d3884b0a4a02f425989b108560ddc554442b909610aa4d8c84b079a02f44d883f10731212e05e884b0f6d26de30c8ab2909702f408189b107332b4c30c8ad0817b0f341cc80bd024f12cc70685a70a4a13ec25f8471062a265424083330f8219441a59068817b0e641e680bd07e210ac26240bd873212cc23883cd0b4e149470684fb092219e405e838707e2049c2158c17139e2e5a215c3cd07e2169c2928e0d096611c429088e9001223ac21583e7141a2adc24c4127879a0e641f880bd1362049a1f8c5a70a4a12cc1bbc3770a3a26da093c4b308e20f342d385251c1a13ec24884770af6273c5278d29024e072459b4127896611c4706852111d6120c212899b1c66049a1ccc39902060fc4262cc490c32312a1f8c4b3079a169c70684e110960fc4351872b0989212e02185628733040c33c85a7017a0f341cc8315152e212c42ccb9d0c322e7a425c3610b4e12cc47483cd08560f9c1f68ab911ee26241f882a3098a1c943938d971b3e376442c884b17812ae63618562952f12cc08183cd0732383427089b1152e37dc20784190ac63334699843911ed2a5e259847102060f342d383151c1a23a40048679017a146c4c482a310ae293669886191a65146e27d8c928733040c33c80bd079a0d841c385e90bea0e64473851b170a2a5c4fd8b990dfe073c10a90188a370f3447383610bea19e42d384b30206116470684710a4223a400488eb017a10ac1f68bbf171608dc55c851b0932145c5268506957311c455c84830e4e10946cf8563201a23da473c4b306c2387440f83f117c50e662d384b302063834238852109c20e6458684988f6f2acc30c8ab48cb70fc4262457b999e1864668439986c217d42ce83cd08ea11c4473845909c214842418009000610942b1839911ee0eec3db81452051089e113857a8c8b0fb46da437789663834238852509ea12041bb8bde88b31914206845908a20e6213bc4190e8a1ddc32d9058838f09dc0e341a5834a185c0c440bd87b602f2586c0431f312ae62d18471098a120c21244bf88e22ee42418651097e1f0255bc517149b145481482ad026e054c7d34a0d91d612cc1b08893024e266a4dbc5a308ea11c44ca8521090210924cac47508e20e6429084fb1f3226540c5481f8ba2083a262c471103e0e6205ec679017a0f3426285a70a4b14944db44c58b4e131425988e91c1a11c400484e109f637dc207899b1f32119c4cac3b50a1d17f630c8c888aa711dc4ca4491841e0d1c7398219056e124404444c58aa6131464b86191929154e2598e0d08e2138423b8df70d46103c3958ff5133511062a985fd0881274e0108e9c936312cc706847109c211dc6fb86a3081e1cac7fb899a817b02f41e68987820617ba461c4e1118517be1b08ea30966163c2ce831310d20c5432585ef0111219e01a804112ba126c43340bd8b5a02f2282c4810a090d0e25a8342885304b42144133809e04ca439c023161920962cf89d28c5f21cc1c0437b80460dea251c39510490f962bb84a285630b9c1f24165856205920bdc62f02f509ce1a98272835706ac526489b8b5226c21aac89b0511093648a835484830934120495f92be11d217ac54505e9232600188c8814f008c05345ed8b3617b2332c5210cc919ce09c867282e70fe40b9439586c20e523d0c5a90f41254e1b2800e8e27174c38945b7802e41f21aec46d06b905661f981588a6b149c29a45578b522ed20bdc55702f515d600b898680cf1744033446f89e237da1e7cacb0423186456640bd817a0f3410883db19062ae465c8575141a13c41e78c8f118632d42d18524879f0f3c16f867908dd15d6177805d068e267c41f83cf191e1474255c2a1061a15d2107ce73041e0cbc78143cf8856) (ReplayFast.packedGroup 6 0x39e18e82b080ff039c2d881eb00fe310c40c8a1b075a173c0ef80550f5d077e1d68c1880ff01fc2e781df00b624bc1d683cb010a312a1e5c619075a173c0428c4883bf2aa44e88562810b005c040c7af183101fe1e2807d213a077c2208061125e0eb40e9886f010223ec459823100fe108483f90270f8d02060e983ad00fa103c042808120ca0f2c22e87c683bf252449781d303be39746cb82e50d26005c6254441985a284c1d285ee81cf16c425984410b9e061c0738a250bd6271455a45eb846e23ec2078fe081cf061c30c8a2303a625241728e5d1566039c48983f3095a2282220c43300c21e2416f844118d62f4455a871309c219e42f58b7688831e2416f843300c20d9c22086190e2613844a48ab30cf2026c3c285eb806e1fc400889528b63173c18a84b28a4b106c7ca417982f2121630d861d18f50f2e1d688a882f305e41da43018c0a3bd20bcc179068616c427f84730e2611dc1808c5118a630bc11c8485079630fc0b08a16890b13fc3898c2f0472017c4b0813908e611d42658aab04ae0d640c5877707ea17ac2078ebe860313fc23a849b0e260c04242852518da2ac40898c348a4b1edc3438c471872149424a468782262a9c61683a512a9121602f844e860313fc23a849b08e611dc1e58301188a28741d380171d050c061e584ff08ea126c23984770602311c5148e3a86030f2c27f8475093611cc23b8713090a08e41808161125d0c0650a83ad060112166168a13002e38ea1e5c4ff08e611d4265805f090a0fec1e545b1989e31646338c63143616c44c28c328b63074c1d685b082f305e41da45ef802e1f5a0bcc1790a5d113e1fd802306f6113c49f452f98ae186462a417982f212ce63584418c3231a2214c5d3014e216a0bcc34302f2205c0bc8441085212cc636442988522f34558852f0cf22dca297c23f083617ba292c73311e510a64a486790a4a01542144525952614944fc442986c6003c008875708522752220c4bf06c605e402d800f002210a449741798a5e11040f585ab097e05e44974653800600247d2898f072621f20bcc003075a10a4009817903a60eb443e85b103a60eb428588b90ca630f459083fb134a04bc0cb465390f6074c1d687890e26029432988ba8cb718645ba41798012220c1c983c90ada11840bc82310d6d17be2b38b11186916ae63c861918ed168e20d886c8acf1e2438982df09c237922b1c3a50fad14be33c80368a4b106c11f88fa8883110425fcc710c3231ba259ca21188e28a41d687d68883110449744918222062410e88e4888310a400b8a97085718646244429875a1a8c3b587b0884b187461143cb88460f7a1d0c3ad0ef50e5e25b899708e90d0e61583218c3230a2046d059083208ec0468814860307a46228c470b6230b2020cc3b008109362c2820e833f0c0477a4127804220e2081c2130705022623e81c8808301040cf812d0b4e12cc1268e0d08e213cc27c8429097e3e6443440418082110408180890bde049a08dc3210235049e0208387024e1b941a185a71c1a149423884fb09210d0e1c38041024e1b941cb85a707422e4c5d78b89046e11c423b816113fd049e09385a30686207c2924343824e168c06e83970112010425988eb11c638342928471136211dc434851505460d0c1dd891503f50eee68e86191a35049e0938088872f01044d98c8b194612cc238847702d228b2044c0890206067e0ac83970eea11d20a1c2e51029022604483bb011204b42d384b311d623a4706824d08e2002427984f9085212fc4cd8f99079611840cf8142849b16742598e0d08e213cc214899b1f3209321ddc4ff1c190c5627f805f0cf9022602083150b460e841dd8aad16de31844d98c21084a383447384e1186208dc29780890c4110964d98c211882168c62d84b30a4a11c440f8477143210ac61843bb8082110402083151366159c2d583bb0113168c2598e0d08e2158c27a84250a2a135415b85410111191e3438ce88777168c1dd45ab86c217d46458d1711ce331c40e8a4a8acf168c1d085ab003a196c40f868f0ace08dc4e78a65039e191a2b3cce3096611c423b8a3d06863f242b3468f96fa328c25988eb1c1a11c423b8a2d0ace1a3c1468b2705122ee4425465b8b4614922d5c5a319163454292881f17a616aa18ac679062916ae4e78cc6862b010418a83b598c2186462f4315808211041da85a7096623a47068471001216ac28d83148b5701042d58a67136632944098ce48b5726cc1da80410b562df411f89ff13d6204c1468347171116ae1da89b30cb601042d585a7096623a47068471001213ec18a8c930d0e204c35cc61914d11a1e30c8ce68b5701041da89b30b56169c25988e91c1a13ec51686870ac60c5483786c28d0f11c423b84bf19461a3c593465b808232a42d388eb1c1a08fc53589eb051a0a1c1448315055a212a2d5cc8b047e292c40989eb198e11661468346876b010431083b518ba2ab45b78c4108b2308425989890546286400b885688b331042d5892310cd0ed602089b3076a1106572861915c50ed61da85a707770074351872b0966196a1dacd19191626d45254343998e28f43ee8ce2849b0eec12e404180820f340814157960a00645bb4043850e42a4150834b05e1010602183cd02ae01ec12683430d0e11642d18041076a12cc4718e0d0882)) (q (ReplayFast.packedGroup 6 0x288a1f8c387144a30ac1718c7107bf074c37d426984d22674192426984d20e1c03f83b50b1a219401842698d5200c20aec0591d11053600885d300c222140ae82690299027611f85a3013a3efa1dbc4f10fa10e261fa84fc86d72724589430986121a620a6c06100220fec4d2814d08be115c279863082530d94094435d92ae2c62171c023000e12040d1847509f61f6c160c40108150a7627d843a807710541e6897d007509a60308489134e380c21e89a48413008c759415d89fe09a4752905d0885042646a8720820f1d5434940fd9f4a0b8c01e8442811b0a7431e403b8e3a3b7420a8aac806300c4046803b1452311c3eb83a71441032e1ac88c10e6a082205dc7350e8a1cac1c4403b8076061a04ecde306d6027201dc10901fa032c0468031020e02ec01d86e10641041e08382c10476078c23b8415079a2dac62583f10c4219d427282bb142a0024146828b10aa0b7c58b87bd1e22033c0ae41079552248c08389d4817730ac05d8f590dad0b06491899c8213032c046803106ca0edc4ce84b5005a00446d34107874e184207ec0cb079a0422065c107019603f400b8a1881fb03f4556835d143103f6131808b1841032e083893101960f7c083808d01fa0b04217844b0836206c45a8a02889726444ea442f93f22d74549841b02863bb436a42c197a22ad44818b7681fb017c27f847308ea11dc24d82c1036e0b7c07e828a85830b044ea43df811a041c045826313222842160c3a71d0505ee7bf83de8253016c6d741098ce6023207dc4ff00aa0d9475b814f027a03ec440410780621312065c397011902ee35b8c2a813b1cf47c94099874e02743bd408d811a00c46238a21074e28a463386a30e563fcc63b408d8abe00c404c808d017610546218b6b093e3b8433f8dbf099e01ec39884e109da0f9c6cf8bc505923c7c3bc408d811a026405dc5752175023604c8415079a00c46218a15011a258c42e86d10e7a36846cb838b007e2f9c227408d8062285404c80bb1552176c60e85ef01762aa435086a30d26014438387451bc6023205dc0bb183a310c0878c4b05be13ac2bc40bb82da015c20a80bb1b7e3b7427088a300f502ee24d8eae813300c404c80bb12e6032c50d881917960e9c2928aaf0116308c41a8c6a8197041c06580171e2627443028a028197032c21786c50c0a0e9c4ea40cb8196280a083c08b2172005c1d386c50d85032e1d386c516b902ee04c80310176310450c8017074e14943bd8693155a126c359802b0582098c61040bb81760d8c02d802b001e00440658a030bb6284435082390e0e403451240cb82520d8c02d802b001e00441c383a70bb601fc3bd849b015a0af42cd86410212041c31f817b01950b06160844b0aad04a61b1805b0056003c0088bc50d421c1c094844f8bb63072094c4c71895026636f8031013204a2217cf1313f22a4c1aec3a70a4904a6259842f21721b2c00b83a70d8902660188099017702ec09490bb002e22d2094c41b0cd902ee50a8aa90bb630742f7826281330d8c1c3809900fe18dc092408b805a19d2018c5ab025200c461884151426022c61987e5162a004c069408b80621b1a01dcaa508c62ad2018c325025202ec1ae83b7006228443f284bf162500c63f28621082a078c018844f093611d427083d50e7a1d146d08de307161a8c7d789870476022c7df803b13f1113e6ca87311c2a1cfc3978faf130e08ec4c681b680633ae401882b9216a0a2c854810705be0a8424d8e471b2a234439882311f590d7650c835d0c4219cc5b7867505760a2c01682df0e9e2ab21aec3870bd502ee19281290176113c3f286730dca138423a805106b91b9620a83d50e8a1b5c5088f2516251b5e20a83d50e7a365c2bc8dfb1b210d760f1838709360d7436b82df051220fc0a0815305411b5e0f184771b2a1cc46cf81ff047228445b48ad71625113e19280bb0fca113a05dc32502520e1c50c80bb0bd7308403f89570bd62c6205dc325025219d42728e2b0b520aec0168acf05162ab416b82df054202ec0db468780260e4204cc0990d0d1b0e1318b688d6f044c55a468f80a20232343c2b902da3b7c46d89c08c0b106c11d8bd88bdf106c11c835911e61cd435e838b0076022a2f5c01304c512fe009899c87230b1c3bf8f9486fb004c59041ed87f23e940f6803d04ba12b41be83c1072211c2212c055131622621ebc43107ad0efe2448e94825304a40138425097e221415d8907051642a44ab82df1c86236424d8187077e06dc3db44bf82520e1c1e6807f12ae0c92212c12912b60c9624284b282530c942f5835f070e12fc2c682bb09ca425c0b28128864b17ac1e6838700fe163419281250abe19241d183bf084a2c846358b77144a127c009877a884b17bc11c84248bdf187458d8bcb1436004c1e14325870e0f3403f85eb024a0c921dfc83718cd0c962c683fb16ce205c32486e9006e0efc2f783251b3623222f7c4310e4504962cd86ed015a043c32681248bd70e1c21045b18b52136225fc44f120e009c442845d80be009c1b183fb029e224c75490291fc211842c08fd6889f16a415d84e5159e42a4220c2d70541108602a844e8087010c14541799c0e120c14a8eb080ff01fc29740d186c619e416d80ad00b600ac068407f82f20ed424284bf00fe0d0a1e5c44d0cfa09740efc4831141) (ReplayFast.packedGroup 6 0x17447814491a1461c7468c424784aa06220a5c14b1209081e15d85a900c2272c2e98acf050e0a2c16b81658482081c29f414b8296059400a854e82cb00540aec61d048d052e248814b02ba0b4c1a2838702ca20c426c854f0d560eb44d78d7889b30aec6b884e5030b0a2c14682df0e8d0576248814b030a13640ae85910b7e2bac56f84150cea000c1c845bf90621ab415d830585160b7c3ef415d8baa0c144ee8ac315d205743ff8ae689b31244203835f09b216442e5909689b312440c2830585761394145828d05be0c1467687471aed0c163ef883082cb0aec3f1816504aa0a1c14590a9060a062429f832d0b82363a248c185057609d4235c28705160a3420fc2df078106160a58387057606143f18165051642a4175897e83b339cc4b1414b829626cc00a8bff14b106162d482d309b1052e0a589b315aa187456e414b829607641698185198a00046ea84e50cea400c1468a490016342c4d48b94830b0aec0c287e304aa0594143828b051a0c1434f418585a60aec143828b051a0b7c0c283c19bea36b41188870830b335c3888a3a8297076401a814b05763e7444a85ff0c02363c0c28f7883b7186c68141d99366107c0ed81d908d635246838d451a6e33541af858d092208ec8008963212e0f042ea446b936607640ed860483b326cc0ed8267083e167c2358d370922176c15d8ba303b239cc47b80e110c23c22235c1db083e26cc15d8e7311ee18746ab885f1a7d076e20f89b3067e076c2df8d4508d633522dfc9b3083e17ac0edc5db0ba626143ff8be51a22341c5c881db1139107e4d985a90576107c2f784d90c0a35246a28d3719aa08ec13b86a50b7e0a2a302c5db0c3a337c6ab8d3f175a1a8c349882b0d421d146f18bfd0e0e1a3a20fc9b30c0a17ac6838d451a82335411d867514b2194c20f8d428bd7187466f8d111aae20042f546058b5213642f7cd110c3a341a2f5c5c51aa916de120828a88d720046a14173807a05ca163c41708d502ee04e86a3058e02ec1f68a1d0c0e287a191c72b06450afe15f8543031116c61de855e81b30e9c06c45ab95ee17d457d45a38ee62b12171c58d05c515f620b8a9c8af334cc69786071a55159e20b83a70c890efe1fc83be8abf0d8c2d2875e8743127c1d040a78b0a029a2abc5810a3914f653983a71a4114ae1b28eb48a3729ac1d38d1c8a2329f41d38d2a89fb105c77244eb86be0822267c0551271131e27f83bd1102199c41082c4897f23242a3852a8783008c0288fc308122fe41e08e8f029e366a255c01d002a2922008c011163912464028ad4885f217c5d4442d80322672205cd95071a290c1d38ccc87ef004462943f180820b743ed43df815e14c21edcf43075a1dc21bec41507210dde671877314790dd675c853d11a1066610a8f65033105ce30a817286d7004463343458b4a018a190c01118f10aa630d8d58808b298c0228a70848f186c54441c7947616dc66b405780ae00b475b801f029e161c469895d03ea0aa40c48247038e246a17ac1710a01078e08690111ea505e600e877c82eb35fc6918a75082a1b520aec3ad0af9055e2bb864b0782184a0a6c3a5074e299209fc8cb08e5004619280410bd20044297411d80f6098a075c3450cd1038e02c802f0ba610b447790990bc2235428882f506ea189a05cc3651d6a0bbc7398347027e1f0c27d80f8813b00442d5403b821a03ac7c28854802302e400883cd02ba00ec192803101c6102c08e8621013a0114405873d0936365c4c482a3064237644db409d882a2ad46158c4b013a2dda08ec0e303c601747398347098e041a071c1e3079a038c1be811d0c42202c24d874b08e9047602e82ef00f6146c3bc40e3879a0ae41be828b1ce605d425f8620817300ec19280110fca0e1c0ae83cd04ce078c018840b023a10bc083909d0c42038c02284f110161cf43a0849b0d9a365c36c89890546053405c83db136d02e655280b9162505365498dd916d1038e20a8ab502ae30ac0af823f06ee1fbc70c8e1501c61cc46ca401180760e1c008814d00fe102c1da85ad02ba0c9401885d30e261e2410784e105be05e443284ab064226dc20d823f0ace196a1aec6190ea505e655a8b7718562f4420d823f1bc9053649184c48023057401d8011064a00c41c3814d00fe0b742c683b50e2613e41fb862e829b0c9401d8031070e05341da415d807600441928365006205740bc83cd082a0d74310836b096a0f7c1bec88718950dae1e6835d0c4210541b2801102ba1f941b5837d07bf0114405873d093636846cb898907160a8c0dd803f12590df61be8a2486bb004402c895306ca05741778e73107e0d7403d81f518260874484435d933e0f7c1f8417980620c941b2801102ba0e1c03f835d0ba61c4c3c482eb05ce108403d838904ba05e4248435d9432005c009835d1881131e28d813e897f3abc24d880a88573744022406580b20d946d782ef068e05b441f813b061e090c032403b807610ac192444f89aa18e2215c44f085618644c88a22895718643d2444f98961f5c1d38a2488970aec739443d8e261e2405285a9104a0aec2728a0711b109a63f88b76820f01741778347107e12aa01dc269020e00ec1924107870e10bc03f858d04d200c44328c21020e2ab2217c031070e20942d8440b872e0c921efc38705c618646378c2907be))) (q (q (ReplayFast.packedGroup 6 0x36b43f88329039a138448e81c500120dca06bc0dd006a002c2728e2b0cea16a415d87a100060a2c0fb823b0b76035c1b380fd0c4207b4567813708da0b5c124c0d5054103f600e823b09360aec14582df09ca0a343f886a31b5a1c74270872b039a11cc29f8477046216e43d38a6681af002c11d849b03ee037407e80d684770aec1458475014a236207ec00b09ca16a415d8acf05ae39cc1468e2b006a08ec1248ccd14861dcc07e82a0849313942d482bb159e0b5c3d08e2b1b7e13840f68e03054108ee1468cc706ee255c15040d7801601040fb826709ca0a3415d80dd006a42744b1898902be126c2dd823b049233945218417002a1fbc06b80471b59092638e8019002a283451e87e513d108ee25782bb051613944128455130107de00582bb051613941468e2b01ba00d410381f71c860bc40ec88d90652126c29f81cd116e1bac3778da104063d0c52141f789ca1e8402084ff084207b20ecc4e50b520aec56782d7040e0a2c7158e4305e22364194853f0b7a226c15085570af503f64ab8cf4807b093434e40058082172c07e83f9000a3a3c01e850482970aec1458e2b09ca16c42af82f11c86096446c8d8f0b7a14fa01ac035001601040a5818503b20054255834514b5076600580350bde052a0c2c2bb05160b7c272828d0b4a01040b28199003200540e689ed038a2ee4124414b80820614169814a830b0b4c66f4165830a0a1a090c0510a6642f2022ce470ac900d600580410242107c00581d902420c14163804506ce00d41e68419047640043108679085d04860ec804506ce00d41e6800b008203740b2862103ee336c27286750b520aec56787a30f42000c14582d71aa207b4176822d014a04dc7258671024223620fbc0dd003a0d9c27287a1118607b20ecc045006a002c02081d9089607dc20c841e83ef002c16383cd008242743108ee50e7637540fb84e5104a0a344fe89a9174907de00e82b911b616dc1ba41d9808a007401a83cd00160104225862103b2355c0fb892483b3106402086a3059a1aec25482311f763552022c035079a002c020804503b20a9c18283b7083f19e45d443b789ca38ac2d482bb159e0a2c16b82df054215243de42c7808219e45d642a788960a9a0ecc041058d0116005804103b2011468641d9806a0f3400583b702ca188406e81d9083e10be27282bb0f420a2c4d681ec883f01140054165808205946ab8cdb0872005452e4165808210640b2841910360b3466f43b788960f34153c4e50b520aec56788251be226220b2c01502ca07dc49941658082298201ac00b008200d40b2861506ce0edc15384ff00be25ac0f643b7887a0c1400e80410cf213942d482bb159e2eb45b0828d13fa190c17287eb0e8e2e9419f8ba6860b010433c8b8682cb002c02081651a7e1864309416581ba00d400e83670016059427f805f03db11d423984cb04ae25847f4832a82cb29dc0d987130f12018427084ff05be1fc44e684e50576059456740358016010401a861503da0b1e33c8b9083db002c0a1c041084100d60058041006a3414022c4e51c5616a415d8acf05ae0a8424489571be211c201ac0dd0016010402281d9058e050c01a81ec858f0a9c27f805f08e6139471582bb159e258416b832b019e0a820f6c04117ca139415d828d0f420a2c0f682df0e8e2fda0ecc04102cf337c0a5c61919b9011602087130f12138416f80450fe2050e21084aa808b1e2438980a509fe174c0208be50ffe26042724035a006010401a84211a1900d635087071036050c2078fab1aa9002e01a8045029600740ec82bb02ce2bac1698ac309ca19d4145828d0016277416f83a70e8e2ba42fa8aed135e2b9a0b3c045006a052c0b38adf03b215d44ee41d9808a00d44d98ad482eb00741db4045806a052c00e804505761394145828d05be0f04302404582ce00d40a58367003a0764022817512c60aec14582df09ca0a3473983c1106105d620b86a31bee1cd42788174808b357c6ad82bb08360c146708e7312c61a8c7ca8745074e01120ecc03502ce052c00e89b305760764169846b19a9076669b8d49057635141668bf309ca39cc145828d083e335201ac1d9006a18742f54035858e00d40ec814b003a186c35186d30e6a11a4337861d15f6012c57f85c911350b1e0ec81670c3a2b9201ac60103b2052c0b3801d0c4e16a415d8675050e0a2c8548035051a276c55f82d31ce60bac567896305ae1b441208189137222f405441d9829600740ec82c7029617fc0a5801d02ce07641b384d90c3a10ba26cc61d1ada146c29241d98c02076416984d90ce9189e0b3861b0c2726cc69e442f85a633a20ecc167029600740ec89b319a6336c1b48cde83b3059c0a5801d0c2626cc30a85db057610bc0ec46158bb62e82309c14b02ce00744d9861305760a2c73982df11ee21843f8461393661b9c30e82bb050e353c14689b882cf059c300c5ff0295059e0b386010c0b0b4c418460182ce052c00e85ef040e20c20b2c2d702c917ae2ed8a9a82cf18042f5814b0c0a186c0b3861d0bb62f0a0b3c1670abd18462ed8b5e8c0b186c2f5861d05a6340a300c14b0bfe17ac09682d31201059e00e86a320061cd433781668bd7052c2f585ff803a17be15d846a8bd7081c13a45bf8246390c466871c89b300d448041659396174c0b2425184a2) (ReplayFast.packedGroup 6 0x161444641c58082124a0dbc0410fb506660cc8286834b23f40d2418587f60dea068c0d10ce505d600f86288117308c045800882bf0c444b8414b80a6098209bc61b1b1103f6476872a817702ec3db40cb8b22032a076cfc30812053c0288073044e0b2206ac0d51c39032e202848d1cd902ee19280bb0195039e1b285cf0b42162407388a10aee0fcc43540e789020de443540bb813a03b42e783cd0176010400480e681db002405d80ed00820d9433c8037041103b607683b50016061a076c0090685039e32c807e81bb258419540bb8176032e020852e8177131404e80cb0b9e0f34020800900fe16b405d80610cfa13841b285a10b9e16241de86790f120b7c06e801b01ce035459040e781ce0d7206ec0dd0c3209a45e840dd96ea1fc43d240bb81960f34004804100fe16b41b2809d0b42173c2c480bb187a18643f040cb819602ec0c383b5013a0d9470e881f0c42037424d8989055a12ea06ecdbb0f720fb42788c7481ab2ee425d40cb86ca027433585d70196312c30c8794819700241b2809d0bea010406583cd00fd032e05d809d06ca19ac00485f50196010433c899f00fe188420b80d518e22ddc1d2815f088a1d9206ac4fd0c321cf46378da1114d032e2eb8c3d0c321e7a05dc009068623cc05d8c4b10a6289205dc6191892214c511400b882e032a004c00b00121eda005c00b0012121406a400b801201040058045813a0fda005c00b0012011406e82d3017503761288186808b002c0f980450177169415d84e51c56052c0db40458012010429780090b620ed400584e505760a2c17681750332126c1a281f30b4a03f2005c0ed0012002c5578aa900822aac4c989d48017176c0768009001602ec0228c43008230fa05dcb7100822db2022c00b01da002402280bb00820fda022c00b01da0024169804518660104617404585a6002c0768009008a02ec020814b18ae2f1c6268923087102ee4d98c4e808b0aec14582ed05760a2c16f8923215216a46fa82310a7e011413f8188801700242628009013a0b4c076800b18660d940a58c311246284c20b85670c3e30dc2fa8c348017002400580dd0139002e00480ed026e105c491800b18e602ea005c92305760a2c09b8417013a16a43508c730e0e002c6314137813a037404e81850b9e075450d83a705760a2c49184e50f4219d47aa83e707c60f8409b88c8830b316450c83a712461f5a076c0090909037615d90a905160b4c2d48e4305e218ec1a5834d04b214fc2e081f08017095400540d5801212ca005c2df05d20bb40ff81890462150a004c00b09ca38ac15d828b01aa037417681c50016035406e84e50f4219e412b84af094a062c306800b094a13943d0867901ba095c257818b0936080c00480d5057603b40c289d1051a059430481d88407002c004804103ef2b7430c8ada830b0b4c1e740ed80160aec14580dd05da035416982df09ca0a342d486790012010403181750332126c076818503b21d1c0fb898683b327843b98af0830b01040c28ad881db2afc2d189d681bb002406a82d30016052c15d828b09ca0a342d48e2b036e0bc44e882590d3d035600582bb051619d400184e50f4216a471586790476037406a895881bb16a415d800b05162564272823b1c560b5c06e853f039a002407689d10f0d035e00c8a8e80130764004801d002a2a5c01ac61914a5002601a800b0012035c0ec8bdb03e6052c15d828b05be13941468bd3078107de24487fa83b3002c27282bb00120a2c2d280d703e638ac0a581b705da05d40cc849b068a00d407e81d9002a07b635c8a6a83b305946b586191ad106de1458e43131203b431d40d780160aec1458e2b09ca002406b82ed036e126c0e2c47112be0b5c1238218836f00d4005800909ca0b4c0a580d7036e07142d287a112d61ee4270847312c20cac0678a05214507161698646836f002c15d828b01ae0bb400482d3029613942d28035068a05d432380fd09360666238821912bd05d615d8e2b0b4a1f8c12a85f3057d03f620b84e51c561db43dc873109c2385423a847312c2380c1ee82a106ae011411782310e1a1e6206bc00b00120b4c0a582bb051613941468e2b0b4a390c4c482f10c760964076853f039a36b400e8a0c8013002c33c800b0012139471586750b520aec11d8acf0f42000c14580d58b760b5c07681ed08da04dc1244009801200d4005867909ca38ac2d482bb04760a34145849b05be03540db8b63140200543b98165176e2eec19f8bb1159e2f04076817517350356005823b09360aec14584e5051a16a47158679001200d406a8963159e0b5c07680dd0a7e073406b8b8d140220943b98bb681af080c06b872d1baa22da06ec32904820bc206bcb9310162e7a06ac2bb051638ac0ec801d040e18442df8b8c8013002c06e80d709ca38ac33a85a9057608ec14687a10b76000c14582df00122b3c07681ed08da04dc06a868d078103b616b82a112ae37c2004c00b0476126c06b803505760a2c16f81b70012258c07e80ed003200544f9819b14a103b6005803501ae08ec24d82bb05160b7c0db800912c603f4076400985760a2c16f823b0936139414685a91c5607cc56782f105ae0d34194853f039a07c40cc833f181e29fc00a800881db400c85184910ef6359c1d18fc2801303b41518287051642a414682df05e2)) (q (ReplayFast.packedGroup 6 0x15fc0a68120834f0104147829f10aa292452b8a5b122a3dd2090c04f0042259409081350a8a238c283822520561c5209ac3651eda11cc13b902b0a5a2464338412192ca0d2c15b82a7094a048207fc0a9009e03240108041004a080414b829301fe069c1128189035a02bc48d827102aa09d4305833904ee04d414e809e84ef26f423a427582aa013c03a82c3081a11cc228823d826a027a0d3c0ff029b0bb43fc40ff8042080414982970152010406480250366259424d80b5069a07bc0d68213056e0a9c14582df03fa1c043838da101fe1a8448a868b0f8103fe1c6838f01fe186428d8511082a3cbc54340ff81fe294c78c8b3881ff053424a84151b0d02d60278021044a0f7c0c440a98192008401281b3015203fc1358965069615fc05a84730a8a141c2b882b7054e04863288ace816b0d341a485930042145c05a82c3056e3a4a07fc0a90042010401281b3047a11cc238854504ea014474e812109ea00dc07f84a7050e0a2c0c58293034e14d44904275847a11c423985450a0e149c81588e3044a0f1c03b423d808200840d9823d03e600840d9827505120bc41a8825884eb032401280210152164c14b81a7078e0b0a054c0210366080405480ab04fe3dba11ece9d0ce600da054c02104020a4c0648025036609d41a68f6f035a084c0d9826b12ca126c02082b7054e0a2c16f81fd0e021c1c3528da1015207dc14f8f19046e298452b827714b902a61c6838f01520e9479789d9047a292a13ac02104020a4c14b8041031208940d6827d058611cc238854504ea3a7472580370a6a03fc14542758a0e42fc13a42c38a2e0b0c725880d1cd10b0e4b288cb0aba09d68158076819305ac010859504020a4c13a80c9044a396c04342b580823a743cc8037036e12c42d740c98366009413a8069019216540108007090208041a68e511ede021c10982c3056a0a2c1ad82df093612c40fe81b70e02100454f42c3836609ac1098007090201041b2803700da0e041d183c90ada3e8c23a849b056e0e341458f4f0e6109ae0208e9d05da09ac01b4069804216541008293052e001c2408719009e01a40c48225015e021c298879904e206dc2d785090a9a027a034c0210b2a080414b800709020d347b7808700d2232c0d581b7057f0adc257819880d3394402785950042001c24088d305da0ae4034806f06aa06dc04f845307010ae672882ed09f639c2154cbbf10aa2a0a153c5a1056e1a1483640c9804a010414f80c9002624a214fcb3f0c322cf2147cbad0c322eaa064c041004209d42ca8201051a001c24084770e6e1a8c34d82630e8a1b240fb80c9028a06ac1e481b7070225841f384e102560f4c2d08d3a84eb05ac010859504020a4c14b800703e6079c130c7e304c21752135c2b5051509a60278dae84cf34fc30c8d3c84c3068c15b86850bc908ee176828a84532e2449e80d2804b0a6c01281271f0e0a6c14383270626163c0d982290475097e30c8d4e84b30d4c183875884af0d9470d4085874e016c042425587da238439287271b421cfc0e18f5907a5091e2e782fa84830d94751423d882e1064686420b8536049a0d4c21b035a09c41054127824e087c02985810b1e06a410690a1050d04ae2b58545025508ee11a82f0845300941a98351053e08a43ac423585360a1c2c18025029e01444568d131cca0c7a048c2350ffa3eac04882c2846b24347d582c3212212820f2c34f00f106ae02784010f55065e2ca8415017a1ccc3a1838b0f7e3e4a08fc175023e3fb2051c197014614742c6848908e211cc2a28041004e06ac441826b079215cc23085071d5a22920d5c5450912009c1bf84cd025e07940ba8506832f028c0c9c8750aae0fec0cb8fe08197358c30c8d648147254405180cb0326032c05185d307f626947f5881708ba12fa0c9c0271122174c1fd89a51fd6064c46484310a4e1e2a0c9c3fb07ae269202cc0591811028e05180cf82e620b2051c0a3019e0c94065802704761ab441780cb004e153c00a8193080e016460482350c32351c20a824108de06aa11ac0cb0a9e064c203802700b2302400a8d811386271c6a48415048206ac80487f31bee3b742b08f9505f20a3c27184e7093a08f411a83a90e3d0906065899f05de09020c9c1cf047e064c4f58459035508ee30e861b17863634544861b0c3a073c4da8b0100b230246ac8415093e1eec4a18975035505ce30e8af2814705cc1af80270196028c06783250d5a101c056823f160e153a09bc61d026d05ce1af80270196028c06783250c3a186c0568d8d16022a24146823f13d5033e065835f01a9032e4a8822704aa091c0658027019e21f4128817320f20d4c33b40cf84aa091c19281b304b2033c11d8219105a101c3568419046e037a067ce91091610247e18027009e1c2412b83930ada1184039814f019e0a2412f81328477096411d832484b309441234257911e0f2212ac227048e0c9412a823b0a9e0634356425586be17d2128c59106be19aa123c951048d092630e82a8848f089c19282470a9e073c00a865d137d091e30e861b1b161dbc5444241804e1de43e18e5705e908ee30d861d1b1a0634544422784ea20c210ccd730c3235d2104c61b1411081e15182038b42074c1d684351e5d07fe2e7865882af166c0ab40e38082038a0f8c02307e1076602082e283ab) (ReplayFast.packedGroup 6 0xec2d386030d2e1a4c6cf8d97137e164c41e8154827300ec00d82190272153c075847d03a60ebc6f38bb2827308642a780eb108a20ba081c03b016a033c01d80250d5e00ec09c8d470076348429e803b0206006c6c084631afa181c2da8d78820700ec6c084631afa35cc0d98a73020635e405580a10c163dba081c3a507da3c5c0cf81030e4904e609a801b007618646a48a751e661b8a09ac03b1209040e1518da10eba080a05ac03b044e04d408180b501d6092209ac13502d600a42ca835f0076009409c859d07721f643cb84cb1f320f942f885888273040c30e8025108205ac08181350c3a16541af861b026e169c2c48a891786074c2ea8013021a1bd43498b010d6622242f34135816a0924081c03b016a00a42ca80250d5e1b042a780130e6e223c20340c39ea61a4c7c486c90d66040a05ac15f016a00ec06780250c3a210430e8029032e186c6c685a1151200a42ca835f007600940098737160209a45e1849f0d8a3c9c1d182a31ca614543cb40b58076033c01d80250d5e030c01d8029032e1ab42d083870b2a009409c82010e2e0a3414b82930a9e20bc42a80b500263d4c23b825b0d0a0adc1c886930d920e142a8840f0d66136c1c140c380760094357803b026a01440148595080e080438b828d0526153c41780131ea6030c34986c9028a1acc0d3838283032134670415f8076089a0aac66b0d5904d60148595026904e620381358f0623ca095c12b169618745ad412b8c361d42094c6191505043e095896081d30a4c0c440c98c322b72043c619167501a633981290cf1011e2e78f80807700940d98047012200ec010859504020a4c14b800709021c64034826b03120894043827d056901a6010859504020a4c14b806903ce0b0415c81f081230144010899f05de185c83d8e731b7a06a419781888077011c09c8021008e3a740208025036600dc01d80a1052e02ac723822b008202442c980211d3a0d940a6866b026a0a3c14e818909f606fc20180af123610ec11e403b807600840d980471d3a010401b802508ce238c0a68225026a0a7427f84f5051e0f9c20682a30aee02c42878e4b0936054c13a803f031208c412580e9037a1be43998729021e071a023c021004a011c2ca8201052e0a4c07f80c9043e014c3f68dff04fa06242ec82eb04a636f2064c047027e19cc01080470b2a0804146800708ee00ec020802501922cbc51d8855170d0326023802502d600ec0d980210b2a0804146800708ee04fc064804102aa253442a801304510326010859504020a4c14b813f000e01a413080b4808f008401281b3008e015406481270f12087c472831905260bac121824504e60992064c047004a06cc064415596661864598410f86e20db423b8d5d074e102c51e40e9998a2cb46658a3910fe2e12023c67311c6010401d8021004a06cc4b2849b094a12bc023828b05120adc14b8225031202d407f803712a6014c0aa80ab069e09f403b404791c6011c010802512ca129432881b301d2049c17582e7043e014c1418189016a03fc298807903aa0c7459a40e9804a008402388e3007606cc2338181069a07bc055810e808f19cc1b280410076008401281b30b1e166c7518201052e03fc01f82b712ca0a2c0af849b094a12bc17580e9006e254c023815588ce15ec0aa80410c8e059c6dd841707da06e452041558082109c55f8ac104aa2b1a074c025009e03a4233810f8af60104323816709a2264c520403b8042009401d896900aa04fc08784ff077a09dc10083fd02aa0a4c33881a791a6089209fc0210b2a0614003410f804a06cc0f9803b019300844b4804111c6032409f81810512043c14b80b5006d0606178829704b104fe02a8349056e0afc07f8287051606642528df105c2075446483e08193015401089690082163c2cd8201048e0a5c1cb80ff007e00dc15b828b159e390c32585e5095e0b8446480731d7e02c412e40a995221864547403f8042163c1008293121500ee01080a90b1e080414b829312160084054858f04020a5c1b280c903e63a8c33982b705160b7c1768e4303aa00ec01f40478b8202aa01fc58f0082009401f88ff122a1cdc0fb403f804a259424d88ab0b1e08041468047073200fc315403b804a0084054858f04020a5c15b828b05da03fc0648965095e0d9475181d50c960b7c339828d0082013c7b680e9007623fc48a81a708ee11cc283902b0fce19c2074c0210456079201dc0a906ca3a8c0f980c9004a008415b828b05da259424d858f04020a5c0ea8e4305be19cc455828d007600fc023c9150b1e03a47c4403f808e00fa074c2130b8206b2023c12110b2004c152810d1ea6030c42a86cf1bea3e243bd8edd0a320bfc26080e9046606d422481810b821fda01dc0a9004a00842c78201052e0adc14582ed01fe03244b284af05be19cc728828d0076009448a86a11f121be47b3403b807600fe59d8619167100ee4b2849b05160b7c455803f007609da01fc28b05be141c01dc50d205619c410981fd0e0236846cb838f071a06f40dd8121007e0eac023803b0fd2200c4a084468243294c30c8a5481ff42fc09f40a986ca0324010802501523db407f857f024209c409a84f511c6089414e845b1c690a763388e6902a602bc0c4428f851642a429a8c0a84ff1994227849884e3009406480a901fe)))) (q (q (q (ReplayFast.packedGroup 6 0x23cc35e8237004a02ec05e810b1a4a349c33c82150836044c5cb80e50d29042e0e8810b0e0a186469640bd8b9e0c5405381d11a56186469440a78e0a397469782e517d50016005800f000a029c01280bb11e6049c21280a30179049e01280bb046e24dc14689eb014608543e480e9803227dc00c86190c3a2d2a05ec6b516aa18745a340a7814e173c0a140a7926e028c0f98025062a010c15182cb0d2a0a84109830f1bbd00160028079814e03a2002c005028600940518987017607cc2e781ff062a2bdc02181d11221001630c80790b96164412b800480f32be401280bb0146035c10a8143004a02ec0ff866115e9002e0078079001600945fd80ba80170e6447f800b120901e6007807903ee028c01280bb11e602f435a8b3e817b186435a8b3c80f3003c03c8025017602f407488f30d6a028c4218b4c81d305dc57740bd804a02ec30e80a711e61ad405186ae814f1864042c61d15d901e603c80250176098c80186a111e602141288aff0c322bf2042cafb0c322be203cc0a3004a02ec00c80790c322a440058b4280f32d040058a8e801f003c48280a3001e009403c89c507f61c2438b80a7010a160447a84a307123f847f588c90666054c29a8e610c9e3e9a042c3fb014e008c1af86e90b12021405e852d11920b1203cc0a3001e016c09980e90046013c05181270b2210240428e8f0a5a309c03c41278146047409341338b42018c051812702d60472093c9f114dd048650d801316350476801820880b70094192400f801e059402d802503e604740af812700b6057c526818d024102565dc83650c5a016c27f814d03ea053c23a877912c2062409e84a5015e024c04a82e10265057e2e783ca823b003c0b2815f032e2934012811c832f277c0cb416580b60586073814280eb0054550400f801e01d401281f3024e23fc52682390ac2292c2318a54824f00c461f40758046003c03a80a301d2098c02784091d1e009405180450366049c78082130d3203fc71e8dc8824f013c2048e8f1f86134c0ec814d079215bc058833910e6084c1f7883e81d300940228015003230544fb89ed08c627ca03ac0a303e617543f18039004a0594022400f801e008c2f4836500ea17d400f8039024d01d60078023033d00e616d84b7168a00e432a816d1f45011e01281610c322c845bb80e918e1003e023804f06ca003c01585a100c617d408785e9024e2ee417982a7045a069c2838475094a0d3c0c580b100e9049e012807b0242049c47f41a7977207d40a78c0c824f049c30c8b3b173e03a46954047808e067e0af81978242073c00a865d028f34b430c8d2e808f1c5c0a380a302d600940b2858d000e11dc02382a3032e400c5aa8d8b05220aa20cbc16b0c32400c1e88a8082cb05ac0b286192006361454183db1aa905960b28d831aa62d4c5de80e91501059610a81650546222c585884e82d7005400c8916828f013c2858717028d05860128b1f16ea288c0748c6e828f028c45585a1004a05845128b2118f62ddc6308c57002603a40868f5318e21b24069858d05820764208800703e2012423b80470d06215456b80c50546189424e8147062e078a0b0c0a3004a186458f8b751446317c62a80e9021a3d4c0098c6f0d9216340ec8007009211dc35f8927018a084c1f381450d31057e01284c4808f0a1c8548441008d056600980c28217042c69941558b562bfa09cc4170e6a1d1445f876c826b1ba424084c710ea0fec21182c5095a02c422f412d86ca00ac7b641279a62030469440e9802642b434440c183a61a8c7da87350ed6081a023c7cf0fc500ee1778617008d009601d80250121011e41f80470486233a055c61711ca05fc10d878c8123008410f80530c2e02442c0899f0bf60834093827301d102460298617043e008483d8ed7012214c413e818905d6231c6de40a185de39cc41f833081030bbc02e8140808f086c10287f9031100ee01d8227008e02040608021111e009448a80b4810302840238081025a02aa060c0a1008e030409a412d818200ec01289050c3a245409640818142011c30e80c100aa00ec01287c10b9e0d8c482861b1d462a246ac8d89074e0202060c021004a1654709861d1082030430d81f9151104b635182630e56040e5438d571a661b8c6c640fd9512295444b8a7c8183186c6c640bd87b2395c042c0c10701011e0508047017a021401d812d1afe08e40128b4d1b0211f453a81611aea163c042803b004a2d3400d8021111e040a05ec047007602840428d811a9229d4012803b01fa2d32042c03b004a021409680bc810b186401d86c10a9e0094357801b03220154042803b004a02f6357801b017902162e7809b16ca1e4c4798085080d03f607e86e2808f0284023803b004a241402a80210b2a1ba40ac8395014e0fec3248e5f087e211a023c0a100762414010803b004a16543748e130c92397c26985730792011c5a68a7503f235fa023c03b004a1abc01d854f0026011a081c73715dd02f613186ac808f163c1b189050c32011c014883b1af90286050815e816b186c30e81fb1601028608180b50076033c09a80a10157009442140a1803600840c881b30c3636cc30e86a10fa6362c05e80ab01423634149860b0c0e07ba081c03b004a1abc05a81030076033c09a80210272163c00d803b0e6e101c017801b06c2) (ReplayFast.packedGroup 6 0x3f9a06cc6a9001100be001836701ba00bc0a3801900820362017c0dd00060104098802f1aea209c6bf413180920372017c003026e0c6c06e400387723f0c1dc802f0092163409880030c9235ba098c61b00820d9c1dc802f0266360453a82910fe5012600c8130805f009406e85e70175000e1b08025005e163405e800301ba387461e402f86ce01040178049017a076a024c0250092037403380ba8093012418d8d88809301041b3861b005f00946358d75026636040e888c48007028c02087e30b1a0ee405e800319e217440ab80230f2d000e05e80a30b4e16340e28025005e000c5238b331a06073c46240038fc60ee42c685a7014601041e6802503661744083815700921e5c368800313cd00be3f183cd005e1eb46008f470baa170c20786330da239cc47b41479522028c5694133969a028c6914131803a0054097ca55014627da094c4151c1d047645081df090e04740c5412787c6423c1f0412187ea077c170811d84ba2582089c55907c503f655d8ca706d2330a065c7e5085a2ca2060c5d1103e168406084650196026c03085fb09760ab414382d70c7e18ec2a085e0819f0c7406740cb82e603062e885a10182032c04d806101fa113425d82ad050e0b5c31f831101ce029a07ec09b00c20d8c2e8881f0b42113425d80d5055a0a1c16b863f0622126c07381791dd21782073c4a5092d032e13380c10195033e4cc821704421e32065c0cf0776174412b84bb055a0a1c146897903d90306051874d01820184073821917d204aa060c74d0146032c5f480fc80eb01d406080bd0226301c113844d00aa173c2d080250cfa057c45084f304fe281423b857b00aa173c2fb81631eb9044e603805501ce089a087c0bd0c8d01d603a80c1021e044c12485a1079a009440f804908ca241400e86a3129e11a403c879b0411044e0608075010e029c2e8808704ae12ec1568287051a1fcc4944087821e014c2e88025010e1a8408084bd0226040c02985d104ae12ec1568287067a0a346d482130bf20832043c31d00a6174440f83cd003a006404380e102f213bc06a82b10f02348c690830b1a3e198c3d4408786ca03540438760822717442f4821904ae034c2cb841702620472087c1130ba21f8c087859903a204da089c5d10fc6028c0298113053e0064080825f1a99044e1af8e1d09760ab42d0828705ae18fc24d83110ba21f8c40f828d1792014c051810f020236a43bd821904260e8c07f84a5025e1a64200818a821f028c0b54075821e01d406080bd0226089c2bd801d09a233f430c8cfa8227162c4bb8226821f02f406080a3021e16640e7894c821f00544a54075817a01d406040fb8032166203ac075044e059c07d810f17ea332a087c5dd0af503ee51f85dd147101d6051896f00e903a667c861919ed01d62cc807512950306060846500b5030605e80c1004a02ec0c384330769030601280bb01d2030407d8c33103e0c744cc874d042e2f2c1588223188601ec6328c6b07da249a07dc365004a0f3407d881f0e9a035403d89650d46126c39a80250a5e070c26240c181d2009405d810f1866313c631831d042e0ac409080c0821f009405d85a106ca03ec40f899901aa38741108223097603fc156810f0b2e066401181ab094a06da07dc025030d03a6012892e817b02f4074800b003a03ea085cb491afa2f7453840e9817a002c0858041014603a407dcaa301f5036631a8aa101b103a600a80e88217010448240fb8082040a06ec025064102f6005802500820c92053c2490d81002e00580a715c224a2053c00b004a14ba02fc1cf074e3c3c38586eb08ee3684602404780aa13fc0a780fb01b9002e02380bd0016029c02f40d9951a2772053c0a7003a040c50580d9000102d630e8a86814f01544a2870f02be00742749003021629fa02fc00b017a011c02f801d016a04ac08181cf05fa25ec37981bb17ce0a8c143828d0f960cec1f3847b122635f202fc9450df2007401281f300be010c15181bb039e400c08580a680bf0d9c397805f09fe11d413b849b205605ea05ec00b008e02f40678bf503d903f65a18619168102f60058047017a03f206cc1cf01b102f600e80bd02261b4c30e861b1b1a11943038103018204da08ec3650bae055430c8afd009625da089c0bd016e042c00e86a10d46098c37787690e561ab408986070431044e00e83a503a23b4467787b30b660dbc1f483eb0826188c261847e821717741b2801d06ce098c3eb8bf50226186454385f50a2102f600e811d003a400c05e8a6e81fb002c02380fd021502d60fd80b5080d042e095801d00020bf4081c15d0a9d03f608580fd17ea245a07ec01d06ce26743518bf50e560c8c089861901fa181c08141138bae012c4bb8a84821700740858a6f041236cc421410b8f4602f65fa80a782522a02023c00b00b600944c9892e801f011c497400b800a23fc007800b000a0e6405389050b96009405d831502160cfc05e410b804a02ec11b8937051a27ac2e58315134619e40728a4d1622208c52a40bd91e602f435a8b36817b00944e781d100321d9c5278e5c814f241401280bb017a029c0a383590eee1c6c3808d97149a166c20d8113093619ea053c5ad046e009405d85e90b9e0c544d180a7021608540ca83c30af1042e2e7831503e6009434a82a30086039602a815e817b)) (q (ReplayFast.packedGroup 6 0x1bc02f801f1d3a010402b80d1006d017e2418763009a010405e8147029e014400f808508ea13ec0c580b11c9601cc1098403186e290402f8cd8810b007c0288477029e234c0268041017a051c24d81a7186e290454a8cd8809b01440a788d306ca3adc02680b880af051c02b8008808f0254023406f8b8e061a032c6190065018e30d8c8080bb072c00440558c3600ca026c1f5068e0bbc14a8bcf1825012e0c4821d01b900ce0b1800180ba058c51a8033190e015408f804d17aa012c614802906be274c028806302aa3af45c080851652004c7a9810d0186000435186c905be1ac43a2838300ca050409d84e1011e40fc1e94065828a01bc7dc80c480c7058c0268bd503b2012c6148163009a2f544e9804100fa00dc0198055023e327c20b8051146a321c65b83ad1ee23f7439687310eb6367c39f8f2b07aa07f427082df0faa11d2026c033009a02ac08f404d82c60f340258c29005216540198c8719860b94278804d1652018c3a087450db21a940fe82131e460a34003847700ca05544288673170101960258c29025a2e0442a8a3480c7012c6148033190e330c0268b2905ca010464f84fd02aa04b451a815917010136025839b1851012e51a8065197e168405b804b193e018c64a8cc30c3a2fd4657404b816e019465f85a100c6325400e85d703220d8402087cd0bea32bc02580eb0d262e043598a3512da0ebc35389b902d201341368b28816f32ec0198c87042a0bdc51a406582c600f60208c9f00ca30a4019803d192a0154065811e807b01946148a35002a010401e8c9e815701540b140658066056c6578041193e019402a85950052047c20a8a350fca1a1c594406582b632bc02eca350082327c64a8017007b0e9c02087d7193d00ce661816100662f5466182ef00ba267c04880ab023e02dc64a816305121474107803d103e20fc59481070542142c65f806506a60c341878415170222ac51a88cf027604342818555101e204432b8806816f330c0af803317aa09344cf80ab023e0d947e0881f197632fc1f684150dfa28d2019c0b7193e02446148033192a0074055811f198613c4055811f0fa2055451a85370aea0fb465f879b197502de0208162806702ac0488c2906be04446578a35002a02dc64f80331652132407e80d4816f02446148a35002a0444657802306be02ac08f810510ee055465f82690e9a2e041d08cb6806702dc01984ea816f02dc0488c29146a00540888caf0156047c276802302462e040868df70762103c1f385a71ec225b40f580e102361fd2088ca350156047c66184f10046010464f835f02460244614801503362ca400087d108561ac40aa8cbf04d21d345c08681196d0416055811f0afa330a048c02104160242055c1630082327c0ae8c950ba604146148241196e0e9430b88e30f1202ac0888231048a055443c8cbe820b330c0828161993e01040af410582c60584594801900c2174c18a867d0f1204145ea84e105be2e043f8815502ca32545fa8a3482c305840b1c15b195d05862e980410a56041401b8389023904161cb878905ce0bac2e980610cfa0c54226831d086609740c4909d1c0e04120afc61d195d035606a8cbe82b718746614055990e064c43a8157198632ec02a83fb098e2f54172815f1f12084c10a86991852056c1878f2282bf0fec0c98b29003230a40c28e0882bb01840b04157877e164401181350b89054e23d901e828f0084028814f053608d40d788ad03620b6411282ed12560a1208fcca90c32329a006c00d1145035e156818881930a5c0b9898102ae0a2a060ca0b029e3fb445684d7091e15a42b984f7060603bc19540858912047a005c00b010a035c0aa80bd0422021406085ed0c322bea060c04101920214060858d02ba21940a980d702aa0d9c01280bb0c32051c2168ae482bb021406b8155017a08420a9c041010a035c0aa80bd02a601d45644153810a03043a6861915fd030604280c101af05cc00440c182aa186401280bb008202f456e8acd15a600742688ae500c2174c3c889e4810b03040aa8025017618d406b82a30182055401280bb010a0d9c0dd86f31baa002c7e88619028d035e0608155004a02ec04280a3050e0a3431a89871b5903060428009113e00a42ca8201052e16a40a9898105762b3c34281dc810b02140aa800901820a1c14590a902b9030604282bb02a902161cc800b004a02ec020861903ee177457b400b81822bd40b1815f004602ec0048abb01462a3c00c80c115ea16340058b01010a2b6c1be8afd017a2b2c30e8086810b010404240c180f2278c0af80c112a2008c2ca8201051a001c23b8a8f10aa19e454c40c182be002405d8abb03a2028c06b85988017057c571817900122aec4198aed008202ec0058acb0182050a0bcc83315da19e40af859510662bb454c816315ea05e428e8a8f13c605ec0e6839c82f700940a98aba82f3057c2ca8177874619220b1c02502e62aea0afc15f15b6010403c415f80f22b440af80091576058c4f1415f804a2aec0af84e482e707840a94163804a2fd405d415fa182002414b88fd05060abc0aec98102af0cdc19681dd0a7d055655e86191575054e47e82bb09ca14fc1458337055e2602099c3650be904c633e825d01ce193c156895e820b129c1558104822b045409340e3930a038a06ec8e50222) (ReplayFast.packedGroup 6 0x325c01c8b2b0026023c65e9003185600a42ca82010aa6001a01cc085001a047c0208ca1146e022464b803312a2255c61583db1971009e042800d023e01046508a370112325c026815506ca00fc75e8027007100fe006811f010a01046508a370112325c0268155033600e2006c073001a00fc64b400d946e003402a8cb103262cac038806902a900fe01f8a36801b0214615800d027e325a034c055138a050c658403f801a01545fa8cb0801b30ac02a800c80370adc01f400d996201046508021012201a46448b830136330400d8f870626047400682df0b020e245eb874f02a9006e0108069170600cc595847d003602ac100828d10aa28da055c0411942163c055409b80823284072809b1656163c00d80ab8ac632e2050c1930269027e09b82188133008c160409782ae1092049c025023d02260448cc1002e0e9c351872b1e2e32f40498cb10c0e0c8c65c4093802e0262044c017082a1b4c049407180e201ce0398ca080e3022408f801900e2105c64b809f012706e46584089812632840448cb9012e32c404f8c970b1a00640bb85250136330204fc019074e054a04bc0931942022465c801917ea325c0458157191202568018cbc811302240eb80190f0e02b2049c0eb011301cc5c1807d006e205c64b8089006501ce020808480e30214026c0731656105c0268cb9116228da026c02305ba163438c82c1031600cc0398b2b079a12bc49d8989056e01c41568c2b009a0802039c1a100e501c600c84170d461cd43a2876d07aa3d64038408f82ae047c0208ca10b2225dc04784151981023e02a8cb102ae034c08f408b80e61634045851d1655022e01182dd0b1a0b040db8a3700823284045811f002625843a684e1126a3302045c58d10c9021602a8cb08103174c04b88f90e4101ce01980718c361864658406f9942186464f40638066072442a8c1f051a00a4100405f8c32328202bc08b0082307a004c02d0011014601280a3054101360148595052e242a023c19d12de07440e786da801b015c0068051009a011c087811e808f011c028c14f00a20bbc040806f0f86152c457817f1416087411080930a260cd4478818880a3003402b8147029e014402f806300e20a3414a829900e6047c05e88d31862331c6708ce7031228f423c80b1039e283a039c071052a017c1ff82c9029a08b2038c05f00e2172c1ff84cf141501c602b800d0156047a031c0a31316047a02fc06303ea017a031c00d00ae018c08f80bd0301018e03180bd044d018e02b814700a201cc3e182df010a02ec0608033051a018c03882150bf9018e03181fd0dfe37543818619192d0216028814f027a13dc04287c305da01440a7813d02a2007c14a81890162246c057839f0382027a042c0a11fd901ce505814f00a2007c0428fed115a135c060848f011e0ff4039408594160a5414c808502ea025437b82c9011e0ff4247856b01f202cc11d81888167282c04a86f7011e02140ba82c907fa123c2b580f909aa053c00f84dd069a2fc431e40958532051c04a4085828e0a6414a8a0b010a025613d822e810b03bc0a78051003e1bdc04785d91c4a0d343da40718c3632b202fc00d00ae051c0a780510146047c1fd80d0801b003402f88ad029e01440fa88d3050e0b3c0c4400d80be22b40a78051003e0d5c0068365050e344c18f400d879a017c7f680b10a520d5c1a6805100e2269c3ce8095001a14042b680b880e3017c1438357115a053c00f80f5063d017e0a78051052a0a64469818901620d340598085079a053c028801f00be15ac08b807102fa09ec48d40718ad615c42f1405f810a03340a78051003e017c09e807102da408a038c085019a017c028814f027a1de4141834d01e601c4077816f0f3a161c05b860f08aa237a05bc1830c7d01c60a780b680bf0f9c1e680b309c203142a587c305be032c1e680b300de0214066805700be0a340a3814f00a2007c811871701760f4c39d8dd50502392c03882131d4e289a065c3cd016603142b68523069a0a5405cc40d045a02e2062c5230a0102ce04280cd029e007c74e847101ee036a042c299052a053c0288175010a120c4698189016202cc1a7850909f604f2059c299052a01440a7808511a6062405883e7003e05d4243848908ee015c02f8033051a0f340a3840d0166392c10984b5018a30747ba8c24818b39e4648853b192d02160ba83cd010a01bc14c8295028e053c0288529059202c4469822d045d02160ba8299052a0f340a78051003e03140428c110195021614c8295029e014400f8e7b091606ac0c58171010a04f41768547031202bc48d826f013d032e14c8295029e014424788d30aee062420680b0818b05d400f80c5091e39ec07680ca81a31a64058822e8197051c05d805f00ae0f340378033051a021416f861b190232b451780150e8d03161e6817505320a540a78051003e15dc2459029081a234c116818901730a0437b405f80be02f41e6806f044d02de00f90228163053c028801f00e609e416440ab80a2053c0518095027a3fb429080a1a08622b204ac287115a0b3c7f684d701e23892042c14f003e1de43e1854b0a0215c4290817501de408a037c14f05de02043e1854b0a0214842918fed05920a6410e80a080bf028c05e804d0af6007c74e805f02ea3fb423880f70b75017e0a3804d017a))) (q (q (ReplayFast.packedGroup 6 0x9400f800f006a15ec2ee8186806b00dc007800b003e00942c88be11f8625dc1d1803103a205ac01d87330716105401a4037801e002c2d680250366007c020807f0c8e177404b857a8017003c02180e9001e04cc151800b009e01a415b822d129a009400f800f026600c400a81cf135600ec1468733051200dc02280530af62f8420481d90611014e012801f001e2fbc01840458266162c00f800f0ae21c6429c850f0936102a005c2a30016009400f800f026600c419f8045148633940e783b30271011600f800f1bb237ac09c803680870094007804517c2010c0ec804b801e03a2022c00f008a15ec0998025003e003c0188bf51299011600f8025001e30d4665803f97ea28fa01bc33f0c8d00d6680861919fd007e00f8041001e02f40b3401f803e002633a82bb09ca0324004400586ce003c0208465185e001402b402d805a3db2015c00f01462cc200fc04100dd003e0078037006a00ac00f8041008a34444ce8d32801f00dc01a804d001e007c0208465010e23fa01bc04b003e00ac007804108ca134401f8619006d012e026800f0bba2fd40258a7b0c3229f2025c04d001e2fd400f802b008211942f684d1133a021c53f4035806a011630c803f801e01340158599039e007c020846514be26740438a84806b00d4026800f008200fc02282910fe6298401f802b003e267454340458056007c0208d8d133a356201fc02b009a003c00f804108ca1d3418d80871a9d00d602680a3007e186401a403f809a028c008800f003e0104232803e80570134007801f0082119400c802b0146004401a8619007f021c59e403580220134007801f008211940438b3e8057003c0268049001e005400e8034801f01340128041008a010402680250a5e013401280bb019e2ee40268025003e0f3440f892f001e259403d849b0ef60e9c262400f809a009405d85d10146196438b800e803f00fc2e980610cfa13e400f8257089a04c425d401f807e1e2401582b1043a007a01fc04d004a0ed40f68ae1009900ee37786f90a3d00de029804d1a9235542e685ed0202353a015c04d004a00ac07180bb0056010401b804d0076042c8038a70807700dc00880b5009a006403085d3083900de008802b01c6013400c8041020610dc03c402b8056029c01b85d307121c4c27c878900c2174c01d4037809a00ac01b8025008a355c56e823f0022356414889eb14c100de008804d004a011400c802b0ba618643c4820f05be07dc0538a790e260e5c27087f1175500ae4c2807100c2174c3c4802b0e2613e401b8389007704c4025403780561c4c27c84f30f120b9c07f8397009a01941758011004a027400c838700c2174c0d9800b006e00ec07388a10262125c09385e500aa09fc26a818907ce0a8c2cd821d11ca08c40de86f90de61ca46ea898303d23f445ce8d310eae2fb201dc78905ce15dc1fa850f20ca01dc24d840f042608741c7803b049e1cb201bc0610ba601340d9814b00d6424c832402b806e1e24008804d004a027400c804b055a0a1c036828d05ae0b54015803f1b9e235c207849b01020e3c47286910e59012e17382eb009501b61a0878905ce00440268025013a00641c380610ba60a1c150811900d20b5c03e83c5007e103c21184df09360e3c39a8863013d00fe03085d30e421784052863c806f01342e98061010a1e241738011004a027400c8387024e0224045803f006e0a1a01fc78905ce0bac02682a3055a062410e808311c900de03085d306c6013401281b305420d5c01f803700d9022e2b580ad057a049425c9049031e422c31e408988860422042c57307ea044a03ec28705ae15a432f808c80e30e1c03e814300e101f64cf842880e301842e983fb134a008c47a811480d3166c156864d159d00460958069002227d2034c90f002301a40268041004a00440388619167e2cec039c3a70dba1c3a038c041167a01a459c804d004a2fd40084069810a01cc038804d00d201f401284eb008206cc092803680d302a40268025002201cc020802300e216340b580a100d227b44fb89ef082a11bc0ec896280d3163401180a10e320b7404c818b009a009400881cf000e166c0ec81a312c201a446e82a30c7220a442782d1051a084c14482b705ce38f46054073809a0094008816b009a009400881d100e63ed2042cb590c322d5a039c12b009a00940088fc903a2067437882a30dd6368402080730c322cf4026802500220a8c0e88fc9033a1bc43758da100e618642d6819909361dcc4fa4073808216b459f8323025e20240cc407196a218645a74065814a0cb44248474809b0134032802680d32584257894680cb069415982eb05150156703850e809b0364013403f9342083200fc01f0242047483284571ff900ee3c482eb01ae0a1a01cc6190025009e0328013810a0104650800d023e28dc0448c97007632240098c2b002a023c04a4013810a003408f8041194228dc0448c970b2a00a401d8c890072009c5c1819b1656001c009810d1ea611dc06186c91d96031a01dc00d023e00e40138b83010a01046508a370112325c0198365011632e40cd8b2b0ab622c461584150b2a38746604039804e2e0c042800d023e01046508a370112325c019804d02aa00e4595803f1912022c107803b1972156c615403f804e2e0c042800d023e01046508a370112) (ReplayFast.packedGroup 4 0x1c04e800f006a02f4570894c800f00042c7802104020a5c00d400580ba0a4c1574001808200040098017017a0014014859512a2001c23b8009164a0e5c5bd80631455001600b80bd0082000400280091931001600b80bd0016010400080050012326a002c017017a01040008013001200143a48a2a802f0104000800f02cd004e00480130002010405e8c9d007a010402f4013800201040078cc50026002463f4013801e010466b8a3b075e005c00580250f620c04617876b054639343788287051a011a000c0090026000401c40138066000605e800f002600c4012800900720002009c04b003a002400780130002333c0e880fb0055004e0078037002600e430c800f159a177c20d80de8027003c2bd800f0e2e186400980a316662e3c2ad8a46803b0074016800f0012320c012803f01390076016801d017a002465a800d023e0fb40948a30801b0034019402d805a00ec01280331246158a01dc09d00121774019402d803a00b404e803b00121774006811e80770e941f6814912ce1ca43b885dd001228ca016c01d001200b401283a502aa1f14049800d8c320032016c365005a009401c401d803a009401a401d8016003c00e8cf3017a0024659401d813a00742b140378c323402005c00b017a00d2005c00b006b0024013400b8016)) (q (ReplayFast.packedGroup 3 0xa443f98a6c80130004026802501460dac0088019154600042a74005801a001c002804d004a2b8405d4005800a001c006804d004a00242e88ae101390026004804d002a300a007c9050017002c006c0010205002e00380090e720132004c00100b60132003c001044d001605380018002003c020807500690006000800705160a1c004859f00090026006801f0002002c00783650baa1f8c751809d004e02f4004857a801b003405e8013003e009404e800721520a1c000800f00d201446688bf5148d004e00f80bd004a027400390a9050e0004007861900d201446678bf51489002605e801f001e01cc4a64007803e) (ReplayFast.packedGroup 2 0x35017a00040078005000e0024001800b000a001c01180588017013430e802e8007001c00280090002013401280670176187400180490636027a004c001000e0134051812b000e013401280050012019c05d8019063600040028007001202fc3a6804d004a019c05d800b0f1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28315 : (runProg 6 (evenMask 217) (s28315,get4 s28315 0) p28315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h73 h89 h120 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u56 := (R u120 Z2840 120)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s28315 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4989,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1070,(R Z6775 u68 68),Z1070,Z1070⟩,⟨(R u70 Z1963 70),(R Z7467 u125 125),(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z2829⟩,⟨⟨Z309,Z5237,Z309,Z309⟩,⟨(R u120 (R u96 Z1247 96) 120),(R (R Z6875 u68 68) u122 122),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨Z2164,Z7571,Z2164,Z2164⟩,Z3235⟩,⟨⟨(R Z559 u73 73),(R Z6010 u68 68),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z7171 u122 122) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2342 u125 125),(R Z7684 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3519⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,(R Z7329 u122 122),Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R (R Z7831 u122 122) u125 125),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5064,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1129 70),(R Z6802 u68 68),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2006,Z7493,Z2006,Z2006⟩,(R u57 Z2949 57)⟩,⟨⟨Z351,Z5298,Z351,Z351⟩,⟨(R Z1359 u122 122),Z7073,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R Z2212 u59 59),(R Z7604 u125 125),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3326⟩,⟨⟨(R Z617 u68 68),Z6170,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1580 32),(R Z7214 u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R Z7751 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3620⟩,⟨⟨Z920,(R Z6566 u125 125),Z920,Z920⟩,⟨Z1817,Z7362,Z1817,Z1817⟩,(R u123 (R u113 Z2612 113) 123),Z3885⟩⟩,⟨⟨⟨Z158,Z5110,Z158,Z158⟩,⟨Z1175,(R Z6824 u68 68),Z1175,Z1175⟩,⟨Z2027,Z7523,Z2027,Z2027⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z478,Z5459,Z478,Z478⟩,⟨(R u123 Z1406 123),Z7110,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2253 48),(R Z7629 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3394⟩,⟨⟨(R Z669 u73 73),Z6255,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1633 32),(R Z7269 u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z7776,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3666⟩,⟨⟨Z979,(R Z6643 u122 122),Z979,Z979⟩,⟨Z1858,(R Z7394 u125 125),Z1858,Z1858⟩,(R u120 Z2672 120),Z4773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5167,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1197,(R (R Z6855 u68 68) u125 125),Z1197,Z1197⟩,⟨(R u112 Z2074 112),(R Z7545 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u57 Z3124 57)⟩,⟨⟨Z519,Z5746,Z519,Z519⟩,⟨Z1476,Z7146,Z1476,Z1476⟩,⟨Z2295,Z7660,Z2295,Z2295⟩,Z3455⟩,⟨⟨Z736,Z6330,Z736,Z736⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2465 48),Z7804,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3763⟩,⟨⟨Z1019,(R Z6743 u68 68),Z1019,Z1019⟩,⟨Z1920,(R Z7431 u122 122),Z1920,Z1920⟩,(R u120 Z2775 120),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5007,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R Z6787 u68 68),Z1088,Z1088⟩,⟨(R u70 Z1969 70),Z7475,(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u120 Z2869 120)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5259,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R (R Z6882 u68 68) u122 122) u125 125),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2171,(R Z7577 u125 125),Z2171,Z2171⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z564 u73 73),Z6102,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1548 96),Z7192,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2346 u125 125),Z7735,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3525⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6446 u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7335,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7841 u122 122) u125 125),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1138 70),(R Z6808 u68 68),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2014,(R Z7498 u122 122),Z2014,Z2014⟩,Z2959⟩,⟨⟨(R Z377 u6 6),Z5330,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 Z1388 89),Z7085,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u123 Z2223 123),(R Z7611 u125 125),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3333⟩,⟨⟨Z628,Z6186,Z628,Z628⟩,⟨(R u96 Z1600 96),(R Z7224 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),(R Z7756 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3639⟩,⟨⟨(R Z930 u81 81),Z6582,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1825,Z7366,Z1825,Z1825⟩,(R u123 (R u113 Z2616 113) 123),Z4704⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5133,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1181,(R Z6839 u68 68),Z1181,Z1181⟩,⟨(R u48 Z2035 48),(R Z7528 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3078⟩,⟨⟨(R Z484 u9 9),Z5561,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1432 32),Z7114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7645,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3417⟩,⟨⟨(R Z693 u6 6),Z6274,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1643 96),Z7274,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z7781 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3680⟩,⟨⟨(R Z986 u81 81),(R Z6662 u122 122),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1869 u68 68),Z7403,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u113 Z2708 113),Z4794⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5185,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1209 32),(R (R Z6860 u68 68) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u57 Z2089 57),(R Z7549 u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3167⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z5958 u68 68),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z7153,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2311,(R Z7666 u125 125),Z2311,Z2311⟩,Z3488⟩,⟨⟨Z748,Z6350,Z748,Z748⟩,⟨Z1723,Z7307,Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R Z7809 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3799⟩,⟨⟨(R Z1036 u68 68),(R Z6752 u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1925,Z7446,Z1925,Z1925⟩,Z2787,Z4925⟩⟩⟩,⟨⟨⟨⟨Z35,Z5035,Z35,Z35⟩,⟨(R Z1094 u81 81),(R Z6793 u68 68),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1978,(R Z7480 u122 122),Z1978,Z1978⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z333,Z5263,Z333,Z333⟩,⟨Z1327,(R Z7052 u125 125),Z1327,Z1327⟩,⟨Z2184,Z7592,Z2184,Z2184⟩,Z3318⟩,⟨⟨Z588,Z6130,Z588,Z588⟩,⟨(R u96 Z1558 96),(R Z7201 u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),(R Z7740 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3572⟩,⟨⟨Z883,Z6466,Z883,Z883⟩,⟨Z1796,Z7353,Z1796,Z1796⟩,(R u113 Z2554 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5078,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R Z6812 u68 68),Z1148,Z1148⟩,⟨Z2018,Z7504,Z2018,Z2018⟩,(R u123 Z3032 123)⟩,⟨⟨(R u70 Z383 70),Z5368,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u123 Z1395 123),Z7089,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2228,(R Z7617 u125 125),Z2228,Z2228⟩,Z3351⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6206,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R Z7235 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R Z7763 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3645⟩,⟨⟨(R Z934 u81 81),Z6602,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1843,Z7373,Z1843,Z1843⟩,(R (R (R Z2651 u50 50) u51 51) u56 56),Z4741⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5141,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1187,(R Z6844 u68 68),Z1187,Z1187⟩,⟨(R u112 Z2058 112),Z7533,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z505,Z5658,Z505,Z505⟩,⟨(R u96 Z1446 96),(R Z7134 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z7651 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3433⟩,⟨⟨Z703,Z6294,Z703,Z703⟩,⟨(R u96 Z1648 96),(R Z7282 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),Z7787,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3719⟩,⟨⟨Z993,(R Z6731 u68 68),Z993,Z993⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7410 u125 125),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2720 113),Z4854⟩⟩,⟨⟨⟨(R u70 Z294 70),Z5203,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u96 Z1232 96),(R Z6865 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7556 u125 125),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3184⟩,⟨⟨Z544,(R Z5974 u68 68),Z544,Z544⟩,⟨(R Z1516 u125 125),Z7158,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2315,(R Z7672 u125 125),Z2315,Z2315⟩,Z3496⟩,⟨⟨Z765,Z6370,Z765,Z765⟩,⟨(R (R Z1737 u33 33) u50 50),Z7313,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7818,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3821⟩,⟨⟨(R Z1041 u68 68),(R Z6757 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1950 u6 6),Z7453,(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R u120 Z2816 120),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5059,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u6 6),(R Z6798 u68 68),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1993,(R (R Z7487 u122 122) u125 125),Z1993,Z1993⟩,(R u57 (R u49 Z2898 49) 57)⟩,⟨⟨Z347,Z5269,Z347,Z347⟩,⟨(R u89 Z1339 89),(R Z7065 u122 122),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2188 u122 122),Z7599,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3322⟩,⟨⟨(R Z612 u68 68),Z6146,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u32 Z1574 32),Z7207,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),Z7744,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3616⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6534,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1812,Z7357,Z1812,Z1812⟩,(R u113 Z2602 113),Z3879⟩⟩,⟨⟨⟨Z152,Z5100,Z152,Z152⟩,⟨Z1161,(R Z6819 u68 68),Z1161,Z1161⟩,⟨Z2022,Z7508,Z2022,Z2022⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨Z470,Z5380,Z470,Z470⟩,⟨(R u89 Z1400 89),Z7101,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u123 Z2234 123),(R Z7622 u125 125),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3384⟩,⟨⟨Z660,Z6238,Z660,Z660⟩,⟨(R u96 Z1608 96),(R Z7254 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z7770,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3658⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6630,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1847,(R Z7385 u122 122),Z1847,Z1847⟩,(R u120 Z2667 120),Z4757⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5146,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R Z6849 u68 68),Z1192,Z1192⟩,⟨(R u112 Z2067 112),Z7539,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3115⟩,⟨⟨(R Z509 u73 73),Z5733,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1456 96),Z7140,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z7655,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3446⟩,⟨⟨(R u70 Z715 70),Z6314,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1653 96),(R Z7289 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2456 48),(R (R Z7795 u122 122) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3759⟩,⟨⟨Z1014,(R Z6738 u68 68),Z1014,Z1014⟩,⟨Z1905,Z7425,Z1905,Z1905⟩,(R (R Z2759 u50 50) u53 53),Z4863⟩⟩,⟨⟨⟨(R u70 Z298 70),Z5217,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R u96 Z1241 96),(R Z6870 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,(R Z7563 u125 125),Z2144,Z2144⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z555,(R Z5994 u68 68),Z555,Z555⟩,⟨(R u32 Z1530 32),(R Z7164 u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,(R Z7677 u125 125),Z2332,Z2332⟩,Z3505⟩,⟨⟨Z773,(R Z6390 u122 122),Z773,Z773⟩,⟨Z1755,Z7322,Z1755,Z1755⟩,⟨(R u112 Z2483 112),(R Z7824 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3830⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6765 u68 68),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1956,Z7457,Z1956,Z1956⟩,(R u120 Z2822 120),Z4969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4993,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z6779 u68 68),Z1076,Z1076⟩,⟨(R u70 Z1966 70),Z7470,(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2833⟩,⟨⟨Z310,Z5247,Z310,Z310⟩,⟨(R u89 Z1281 89),(R (R Z6877 u68 68) u125 125),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2166,Z7572,Z2166,Z2166⟩,(R u123 Z3254 123)⟩,⟨⟨(R Z560 u73 73),(R Z6014 u68 68),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1535 32),Z7178,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,(R (R Z7686 u122 122) u125 125),Z2343,Z2343⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6426,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,(R Z7331 u125 125),Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z7834 u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5065,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1131 70),(R (R Z6803 u68 68) u122 122),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2007,Z7494,Z2007,Z2007⟩,(R u57 Z2950 57)⟩,⟨⟨Z353,Z5304,Z353,Z353⟩,⟨Z1360,Z7078,Z1360,Z1360⟩,⟨Z2217,Z7606,Z2217,Z2217⟩,Z3327⟩,⟨⟨Z618,Z6174,Z618,Z618⟩,⟨(R u32 Z1581 32),Z7217,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R Z7753 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3632⟩,⟨⟨Z922,Z6570,Z922,Z922⟩,⟨Z1818,Z7363,Z1818,Z1818⟩,(R u113 Z2613 113),Z3886⟩⟩,⟨⟨⟨Z159,Z5116,Z159,Z159⟩,⟨Z1177,(R Z6825 u68 68),Z1177,Z1177⟩,⟨Z2028,Z7524,Z2028,Z2028⟩,Z3052⟩,⟨⟨(R Z480 u9 9),Z5511,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1419 32),Z7111,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R (R Z7631 u122 122) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3395⟩,⟨⟨(R Z670 u73 73),Z6258,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1636 32),(R Z7271 u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z7777,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3668⟩,⟨⟨(R Z983 u81 81),(R Z6649 u125 125),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1866 u68 68),(R (R Z7396 u122 122) u125 125),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u120 Z2673 120),Z4774⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5173,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1198,(R Z6856 u68 68),Z1198,Z1198⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7546,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,Z3163⟩,⟨⟨Z522,(R Z5875 u68 68),Z522,Z522⟩,⟨Z1482,(R Z7149 u122 122),Z1482,Z1482⟩,⟨Z2304,Z7661,Z2304,Z2304⟩,Z3456⟩,⟨⟨Z737,Z6334,Z737,Z737⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2466 48),(R Z7805 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3764⟩,⟨⟨Z1022,(R (R Z6745 u68 68) u122 122),Z1022,Z1022⟩,⟨Z1922,(R Z7433 u125 125),Z1922,Z1922⟩,(R u120 Z2776 120),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5014,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1089 u81 81),(R Z6789 u68 68),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u70 Z1970 70),(R Z7476 u122 122),(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u120 Z2870 120)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5260,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7039,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2177,Z7589,Z2177,Z2177⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z565,Z6110,Z565,Z565⟩,⟨(R u96 Z1549 96),Z7193,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2347 u125 125),Z7736,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7338,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2549 113),(R (R Z7847 u122 122) u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1140 70),(R Z6809 u68 68),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2015,(R Z7500 u125 125),Z2015,Z2015⟩,Z2962⟩,⟨⟨Z378,Z5342,Z378,Z378⟩,⟨(R u89 Z1389 89),Z7086,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2224,Z7612,Z2224,Z2224⟩,Z3335⟩,⟨⟨Z634,Z6194,Z634,Z634⟩,⟨(R u96 Z1601 96),(R Z7226 u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z7758 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3641⟩,⟨⟨(R Z931 u81 81),Z6586,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1827,(R Z7367 u122 122),Z1827,Z1827⟩,(R u113 Z2617 113),Z4733⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5138,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1184,(R Z6840 u68 68),Z1184,Z1184⟩,⟨(R u48 Z2039 48),(R Z7530 u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u123 Z3086 123)⟩,⟨⟨Z499,Z5603,Z499,Z499⟩,⟨(R u96 Z1440 96),(R Z7115 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z7646,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3420⟩,⟨⟨(R Z695 u6 6),Z6278,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1644 96),(R Z7275 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),Z7783,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3708⟩,⟨⟨(R Z988 u81 81),(R Z6678 u122 122),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1870 u68 68),Z7404,(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u113 Z2713 113),Z4816⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5186,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u32 Z1215 32),(R (R Z6862 u68 68) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u57 Z2095 57),(R Z7551 u125 125),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3176⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5962 u68 68),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1503 89),Z7154,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2312,Z7667,Z2312,Z2312⟩,Z3489⟩,⟨⟨Z749,Z6354,Z749,Z749⟩,⟨Z1725,Z7310,Z1725,Z1725⟩,⟨(R u112 Z2473 112),(R Z7811 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3800⟩,⟨⟨(R Z1038 u68 68),(R Z6754 u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1929,Z7448,Z1929,Z1929⟩,(R (R (R Z2810 u51 51) u53 53) u56 56),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R Z6794 u68 68),Z1095,Z1095⟩,⟨Z1988,(R Z7482 u125 125),Z1988,Z1988⟩,(R (R u120 Z2890 120) u128 128)⟩,⟨⟨Z343,Z5265,Z343,Z343⟩,⟨(R u89 Z1335 89),Z7054,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2185 u122 122),Z7593,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3319⟩,⟨⟨Z590,Z6134,Z590,Z590⟩,⟨(R u96 Z1559 96),Z7202,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z7741,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3613⟩,⟨⟨Z894,Z6470,Z894,Z894⟩,⟨Z1798,Z7354,Z1798,Z1798⟩,(R u113 Z2555 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5083,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1149,(R Z6814 u68 68),Z1149,Z1149⟩,⟨Z2019,Z7505,Z2019,Z2019⟩,(R u123 Z3035 123)⟩,⟨⟨(R u70 Z395 70),Z5374,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u89 Z1397 89),(R Z7092 u122 122),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u123 Z2229 123),Z7618,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3352⟩,⟨⟨Z647,Z6210,Z647,Z647⟩,⟨(R u96 Z1605 96),(R Z7237 u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z7765 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3649⟩,⟨⟨Z936,Z6606,Z936,Z936⟩,⟨Z1844,(R Z7380 u122 122),Z1844,Z1844⟩,(R (R Z2652 u50 50) u51 51),Z4746⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5142,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1188,(R (R Z6845 u68 68) u122 122),Z1188,Z1188⟩,⟨(R u112 Z2061 112),Z7535,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z506 u73 73),Z5712,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1450 96),(R Z7136 u125 125),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z7652,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3434⟩,⟨⟨(R u70 Z705 70),Z6298,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1649 96),(R Z7284 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z7788 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3724⟩,⟨⟨Z999,(R Z6733 u68 68),Z999,Z999⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7414,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2726 113),Z4860⟩⟩,⟨⟨⟨(R u70 Z295 70),Z5206,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u96 Z1235 96),(R (R Z6866 u68 68) u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7558 u122 122),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z545,(R Z5978 u68 68),Z545,Z545⟩,⟨(R u32 Z1521 32),Z7159,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,Z7673,Z2326,Z2326⟩,Z3498⟩,⟨⟨Z768,Z6374,Z768,Z768⟩,⟨Z1749,Z7314,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R Z7820 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3823⟩,⟨⟨Z1042,(R Z6760 u68 68),Z1042,Z1042⟩,⟨Z1951,Z7454,Z1951,Z1951⟩,(R u120 Z2817 120),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5060,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,(R Z6799 u68 68),Z1122,Z1122⟩,⟨Z1996,Z7489,Z1996,Z1996⟩,(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨Z348,Z5272,Z348,Z348⟩,⟨(R u89 Z1341 89),(R Z7067 u125 125),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2189,Z7600,Z2189,Z2189⟩,Z3323⟩,⟨⟨(R Z613 u68 68),Z6150,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u32 Z1575 32),Z7208,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z7745 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3617⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6538,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1813,Z7358,Z1813,Z1813⟩,(R u123 (R u113 Z2603 113) 123),Z3880⟩⟩,⟨⟨⟨Z154,Z5103,Z154,Z154⟩,⟨Z1164,(R Z6820 u68 68),Z1164,Z1164⟩,⟨Z2024,(R Z7509 u122 122),Z2024,Z2024⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨Z471,Z5381,Z471,Z471⟩,⟨(R u123 (R u89 Z1401 89) 123),(R Z7104 u122 122),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u123 Z2235 123),(R Z7624 u122 122),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3385⟩,⟨⟨(R Z665 u73 73),Z6242,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1627 32),(R Z7256 u125 125),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),Z7772,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3661⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6638,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z7388,Z1850,Z1850⟩,Z2668,Z4758⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5147,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,(R Z6851 u68 68),Z1194,Z1194⟩,⟨(R u120 (R u112 Z2070 112) 120),Z7540,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z510 u73 73),Z5738,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1457 96),(R Z7142 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z7656,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3451⟩,⟨⟨Z720,Z6318,Z720,Z720⟩,⟨(R u96 Z1655 96),(R (R Z7291 u122 122) u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z7799,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3760⟩,⟨⟨Z1015,(R Z6739 u68 68),Z1015,Z1015⟩,⟨Z1906,Z7427,Z1906,Z1906⟩,(R u120 Z2764 120),Z4878⟩⟩,⟨⟨⟨(R u70 Z299 70),Z5224,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R u120 (R u96 Z1242 96) 120),(R (R Z6871 u68 68) u122 122),(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨Z2145,(R (R Z7565 u122 122) u125 125),Z2145,Z2145⟩,Z3211⟩,⟨⟨Z556,(R Z5998 u68 68),Z556,Z556⟩,⟨(R u32 Z1531 32),(R Z7166 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R Z7679 u122 122),Z2334,Z2334⟩,Z3506⟩,⟨⟨Z774,(R Z6398 u125 125),Z774,Z774⟩,⟨Z1756,Z7323,Z1756,Z1756⟩,⟨(R u112 Z2485 112),(R Z7826 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3854⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6769 u68 68),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u70 Z1957 70),(R Z7458 u122 122),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u120 Z2823 120),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R Z6783 u68 68),Z1077,Z1077⟩,⟨Z1967,(R Z7471 u122 122),Z1967,Z1967⟩,Z2839⟩,⟨⟨Z320,Z5253,Z320,Z320⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z6878 u68 68) u122 122),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2167,Z7573,Z2167,Z2167⟩,(R u123 Z3255 123)⟩,⟨⟨(R Z561 u73 73),(R (R Z6018 u68 68) u122 122),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),(R Z7187 u125 125),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2344 u125 125),Z7733,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3522⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6430,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,Z7333,Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R Z7836 u125 125),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5068,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1133 70),(R (R Z6805 u68 68) u125 125),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2009,Z7496,Z2009,Z2009⟩,(R u57 Z2953 57)⟩,⟨⟨Z372,Z5305,Z372,Z372⟩,⟨Z1368,Z7082,Z1368,Z1368⟩,⟨(R u123 Z2218 123),Z7608,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3328⟩,⟨⟨Z621,Z6178,Z621,Z621⟩,⟨(R u32 Z1582 32),Z7218,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z7754,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3633⟩,⟨⟨Z923,Z6574,Z923,Z923⟩,⟨Z1821,Z7364,Z1821,Z1821⟩,(R u113 Z2614 113),Z4172⟩⟩,⟨⟨⟨Z160,Z5125,Z160,Z160⟩,⟨Z1178,(R (R Z6826 u68 68) u122 122),Z1178,Z1178⟩,⟨Z2029,Z7525,Z2029,Z2029⟩,(R Z3075 u59 59)⟩,⟨⟨(R Z481 u9 9),Z5537,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1430 32),Z7112,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z7643,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3397⟩,⟨⟨Z671,Z6262,Z671,Z671⟩,⟨(R u32 Z1640 32),Z7272,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),Z7778,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3670⟩,⟨⟨(R Z984 u81 81),(R Z6650 u125 125),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1867 u68 68),Z7401,(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2674,Z4779⟩⟩,⟨⟨⟨(R u70 Z284 70),Z5178,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1199,(R Z6857 u68 68),Z1199,Z1199⟩,⟨Z2083,Z7547,Z2083,Z2083⟩,Z3164⟩,⟨⟨Z531,Z5883,Z531,Z531⟩,⟨Z1486,(R Z7151 u125 125),Z1486,Z1486⟩,⟨Z2305,Z7663,Z2305,Z2305⟩,Z3460⟩,⟨⟨Z739,(R Z6338 u122 122),Z739,Z739⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7304 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2468 48),(R Z7807 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3793⟩,⟨⟨Z1024,(R (R Z6747 u68 68) u125 125),Z1024,Z1024⟩,⟨Z1923,Z7444,Z1923,Z1923⟩,Z2780,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5019,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u81 81),(R (R Z6790 u68 68) u122 122),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1971,(R Z7478 u125 125),Z1971,Z1971⟩,(R u120 Z2872 120)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5261,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1307,Z7043,Z1307,Z1307⟩,⟨Z2180,Z7590,Z2180,Z2180⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z567,Z6114,Z567,Z567⟩,⟨(R u96 Z1556 96),Z7198,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,Z7737,Z2348,Z2348⟩,Z3531⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7339,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R (R Z7850 u122 122) u125 125),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5075,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1141 70),(R Z6810 u68 68),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2016,Z7502,Z2016,Z2016⟩,Z2965⟩,⟨⟨(R Z379 u6 6),Z5345,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z7087,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2226,Z7613,Z2226,Z2226⟩,Z3337⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6198,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z7228,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z7760 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3642⟩,⟨⟨(R Z932 u81 81),(R Z6590 u122 122),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1828,(R Z7369 u125 125),Z1828,Z1828⟩,Z2628,Z4734⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5139,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1185,(R Z6841 u68 68),Z1185,Z1185⟩,⟨(R u48 Z2045 48),Z7531,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u123 Z3087 123)⟩,⟨⟨Z501,Z5635,Z501,Z501⟩,⟨(R u96 Z1444 96),(R Z7117 u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z7648,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3424⟩,⟨⟨(R Z697 u6 6),(R Z6282 u122 122),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1645 96),(R Z7277 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z7784 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3710⟩,⟨⟨Z989,(R Z6686 u125 125),Z989,Z989⟩,⟨Z1871,Z7405,Z1871,Z1871⟩,(R u113 Z2714 113),Z4818⟩⟩,⟨⟨⟨(R u70 Z292 70),Z5197,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u32 Z1218 32),(R Z6863 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z7553,Z2110,Z2110⟩,Z3181⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5966 u68 68),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),(R Z7155 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2313,Z7669,Z2313,Z2313⟩,Z3491⟩,⟨⟨Z761,Z6362,Z761,Z761⟩,⟨(R (R Z1735 u33 33) u50 50),Z7311,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7814 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3813⟩,⟨⟨(R Z1039 u68 68),(R Z6755 u68 68),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1930,(R Z7450 u122 122),Z1930,Z1930⟩,(R (R Z2813 u51 51) u53 53),Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5057,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R Z6796 u68 68),Z1102,Z1102⟩,⟨Z1989,(R Z7483 u122 122),Z1989,Z1989⟩,(R (R u120 Z2891 120) u128 128)⟩,⟨⟨Z344,Z5266,Z344,Z344⟩,⟨(R u89 Z1336 89),Z7056,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R Z2186 u122 122),(R Z7594 u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3320⟩,⟨⟨Z591,Z6138,Z591,Z591⟩,⟨(R u96 Z1560 96),Z7203,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z7742,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3614⟩,⟨⟨Z895,(R Z6482 u122 122),Z895,Z895⟩,⟨Z1800,Z7355,Z1800,Z1800⟩,(R u113 Z2558 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5091,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R (R Z6815 u68 68) u122 122),Z1155,Z1155⟩,⟨Z2020,Z7506,Z2020,Z2020⟩,(R u123 Z3044 123)⟩,⟨⟨(R Z404 u68 68),Z5375,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 Z1398 89),(R Z7094 u125 125),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2230,Z7619,Z2230,Z2230⟩,Z3357⟩,⟨⟨Z648,Z6218,Z648,Z648⟩,⟨(R u96 Z1606 96),Z7250,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R (R Z7767 u122 122) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3651⟩,⟨⟨Z941,(R Z6618 u122 122),Z941,Z941⟩,⟨Z1845,(R Z7382 u125 125),Z1845,Z1845⟩,(R u120 Z2665 120),Z4751⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5143,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1189,(R (R Z6847 u68 68) u125 125),Z1189,Z1189⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z7536 u122 122),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3108⟩,⟨⟨(R Z507 u73 73),Z5720,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1451 96),Z7138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),Z7653,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3439⟩,⟨⟨(R u70 Z706 70),Z6302,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1650 96),(R Z7286 u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R Z7790 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3756⟩,⟨⟨Z1001,(R Z6734 u68 68),Z1001,Z1001⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7420 u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R Z2731 u125 125),Z4861⟩⟩,⟨⟨⟨(R u70 Z296 70),Z5207,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u120 (R u96 Z1236 96) 120),(R (R Z6868 u68 68) u125 125),(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7560 u125 125),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z546,(R Z5982 u68 68),Z546,Z546⟩,⟨(R u32 Z1522 32),(R Z7160 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,Z7674,Z2328,Z2328⟩,Z3500⟩,⟨⟨Z771,Z6378,Z771,Z771⟩,⟨Z1751,(R Z7317 u122 122),Z1751,Z1751⟩,⟨(R u112 Z2480 112),(R Z7822 u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3824⟩,⟨⟨Z1044,(R (R Z6761 u68 68) u122 122),Z1044,Z1044⟩,⟨(R u70 Z1954 70),Z7455,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u120 Z2820 120),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1124 70),(R Z6800 u68 68),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2002,Z7491,Z2002,Z2002⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨Z349,Z5280,Z349,Z349⟩,⟨Z1347,Z7068,Z1347,Z1347⟩,⟨Z2198,Z7601,Z2198,Z2198⟩,Z3324⟩,⟨⟨Z614,(R Z6158 u122 122),Z614,Z614⟩,⟨(R u32 Z1576 32),Z7211,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z7747 u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3618⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6546,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1814,(R Z7359 u122 122),Z1814,Z1814⟩,(R u113 Z2604 113),Z3881⟩⟩,⟨⟨⟨Z156,Z5104,Z156,Z156⟩,⟨Z1166,(R Z6821 u68 68),Z1166,Z1166⟩,⟨Z2025,(R Z7511 u125 125),Z2025,Z2025⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z472,Z5395,Z472,Z472⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z7106 u125 125),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2237,(R Z7626 u125 125),Z2237,Z2237⟩,Z3388⟩,⟨⟨(R Z666 u73 73),Z6246,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1628 32),(R Z7262 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z7773 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3663⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6641 u122 122),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R Z7389 u122 122),Z1852,Z1852⟩,Z2669,Z4763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5152,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1195,(R Z6852 u68 68),Z1195,Z1195⟩,⟨(R u112 Z2071 112),Z7542,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u57 Z3118 57)⟩,⟨⟨Z512,Z5744,Z512,Z512⟩,⟨(R u96 Z1458 96),(R Z7144 u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R Z7657 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3452⟩,⟨⟨Z724,Z6322,Z724,Z724⟩,⟨(R (R u96 Z1658 96) u128 128),Z7293,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2458 48),(R Z7800 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3761⟩,⟨⟨Z1016,(R Z6741 u68 68),Z1016,Z1016⟩,⟨Z1918,Z7428,Z1918,Z1918⟩,(R u120 Z2773 120),Z4904⟩⟩,⟨⟨⟨Z300,Z5225,Z300,Z300⟩,⟨(R u96 Z1244 96),(R (R Z6873 u68 68) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,Z7568,Z2156,Z2156⟩,(R Z3233 u59 59)⟩,⟨⟨Z557,(R Z6002 u68 68),Z557,Z557⟩,⟨(R u32 Z1532 32),(R Z7167 u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,(R Z7681 u125 125),Z2336,Z2336⟩,Z3514⟩,⟨⟨Z775,Z6410,Z775,Z775⟩,⟨Z1759,Z7324,Z1759,Z1759⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7827 u122 122),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3858⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6770 u68 68),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u70 Z1959 70),(R Z7460 u125 125),(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z2827,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5004,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1083,(R Z6784 u68 68),Z1083,Z1083⟩,⟨(R u70 Z1968 70),(R Z7473 u125 125),(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u120 Z2867 120)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5258,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z6880 u68 68) u125 125),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2169,(R Z7575 u122 122),Z2169,Z2169⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z562 u73 73),(R (R Z6026 u68 68) u125 125),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1547 96),Z7190,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2345 u125 125),Z7734,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6438 u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z7334,Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R Z7837 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5070,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1137 70),(R Z6806 u68 68),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2010,Z7497,Z2010,Z2010⟩,Z2958⟩,⟨⟨(R Z374 u6 6),Z5306,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R (R Z1383 u25 25) u59 59),Z7083,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2219,(R Z7609 u122 122),Z2219,Z2219⟩,Z3331⟩,⟨⟨Z622,Z6182,Z622,Z622⟩,⟨(R u96 Z1599 96),Z7219,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z7755,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3635⟩,⟨⟨Z927,Z6578,Z927,Z927⟩,⟨Z1822,Z7365,Z1822,Z1822⟩,(R u123 (R u113 Z2615 113) 123),Z4236⟩⟩,⟨⟨⟨Z161,Z5127,Z161,Z161⟩,⟨Z1180,(R (R Z6828 u68 68) u125 125),Z1180,Z1180⟩,⟨(R u48 Z2032 48),Z7527,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3077 u59 59)⟩,⟨⟨(R Z483 u9 9),Z5543,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1431 32),Z7113,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z7644,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3399⟩,⟨⟨Z678,Z6266,Z678,Z678⟩,⟨(R u32 Z1642 32),Z7273,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R Z7779 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨(R Z985 u81 81),(R Z6651 u125 125),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1868 u68 68),Z7402,(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z2678,Z4789⟩⟩,⟨⟨⟨(R u70 Z285 70),Z5184,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1200,(R Z6859 u68 68),Z1200,Z1200⟩,⟨(R u57 Z2086 57),Z7548,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3166⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5887,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1497 89),Z7152,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2310,(R Z7664 u122 122),Z2310,Z2310⟩,Z3465⟩,⟨⟨Z741,(R Z6346 u125 125),Z741,Z741⟩,⟨Z1712,(R Z7306 u125 125),Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z7808,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3794⟩,⟨⟨Z1028,(R Z6750 u68 68),Z1028,Z1028⟩,⟨Z1924,Z7445,Z1924,Z1924⟩,Z2785,Z4921⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5034,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z1093 u81 81),(R (R Z6792 u68 68) u125 125),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1977,Z7479,Z1977,Z1977⟩,(R u120 Z2873 120)⟩,⟨⟨Z331,Z5262,Z331,Z331⟩,⟨Z1322,(R Z7050 u122 122),Z1322,Z1322⟩,⟨(R Z2183 u122 122),Z7591,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3317⟩,⟨⟨Z573,Z6118,Z573,Z573⟩,⟨(R u96 Z1557 96),(R Z7199 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R Z7738 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7342 u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2552 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5077,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1143,(R Z6811 u68 68),Z1143,Z1143⟩,⟨Z2017,Z7503,Z2017,Z2017⟩,(R u123 Z3031 123)⟩,⟨⟨(R u70 Z382 70),Z5363,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1394,Z7088,Z1394,Z1394⟩,⟨(R u123 Z2227 123),(R Z7615 u122 122),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3339⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6202,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z7229,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z7762 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3644⟩,⟨⟨(R Z933 u81 81),(R Z6598 u125 125),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1834,Z7371,Z1834,Z1834⟩,Z2648,Z4735⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5140,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1186,(R Z6842 u68 68),Z1186,Z1186⟩,⟨(R u48 Z2048 48),Z7532,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 Z3088 123)⟩,⟨⟨Z504,Z5636,Z504,Z504⟩,⟨(R u96 Z1445 96),Z7130,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z7649 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3427⟩,⟨⟨(R u70 Z702 70),(R Z6290 u125 125),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1646 96),(R Z7280 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R Z7786 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3716⟩,⟨⟨Z992,(R Z6698 u125 125),Z992,Z992⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7408 u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u113 Z2719 113),Z4821⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5198,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1229 96),(R Z6864 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2130 u121 121),(R Z7554 u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3182⟩,⟨⟨Z543,(R Z5970 u68 68),Z543,Z543⟩,⟨(R u89 Z1509 89),(R Z7157 u125 125),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2314,(R Z7670 u122 122),Z2314,Z2314⟩,Z3495⟩,⟨⟨Z763,Z6366,Z763,Z763⟩,⟨(R (R Z1736 u33 33) u50 50),Z7312,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z7816 u122 122) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3820⟩,⟨⟨(R Z1040 u68 68),(R Z6756 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1948 u6 6),(R Z7452 u125 125),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u120 Z2815 120),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5058,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u6 6),(R Z6797 u68 68),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1990,(R Z7485 u125 125),Z1990,Z1990⟩,(R (R u120 Z2892 120) u128 128)⟩,⟨⟨Z346,Z5267,Z346,Z346⟩,⟨(R u89 Z1338 89),Z7058,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2187 u122 122),(R Z7596 u125 125),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3321⟩,⟨⟨Z595,Z6142,Z595,Z595⟩,⟨(R u32 Z1573 32),Z7205,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z7743,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3615⟩,⟨⟨(R Z904 u17 17),(R Z6490 u125 125),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1809,Z7356,Z1809,Z1809⟩,(R Z2574 u122 122),Z3878⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5097,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1160,(R (R Z6817 u68 68) u125 125),Z1160,Z1160⟩,⟨Z2021,Z7507,Z2021,Z2021⟩,(R u123 Z3045 123)⟩,⟨⟨Z459,Z5379,Z459,Z459⟩,⟨(R u123 (R u89 Z1399 89) 123),Z7097,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u123 Z2231 123),(R Z7620 u122 122),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3359⟩,⟨⟨Z654,(R Z6230 u125 125),Z654,Z654⟩,⟨(R u96 Z1607 96),Z7251,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z7769,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3654⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6626 u125 125),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1846,Z7384,Z1846,Z1846⟩,(R u120 Z2666 120),Z4752⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5145,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,(R Z6848 u68 68),Z1190,Z1190⟩,⟨(R u112 Z2065 112),(R Z7538 u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3109⟩,⟨⟨(R Z508 u73 73),Z5727,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1452 96),Z7139,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z7654,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3443⟩,⟨⟨(R u70 Z714 70),Z6310,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u96 Z1652 96),(R Z7287 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R Z7793 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3758⟩,⟨⟨Z1005,(R Z6736 u68 68),Z1005,Z1005⟩,⟨Z1899,(R Z7422 u125 125),Z1899,Z1899⟩,Z2734,Z4862⟩⟩,⟨⟨⟨(R u70 Z297 70),Z5211,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u96 Z1238 96),(R Z6869 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R Z7561 u122 122),Z2136,Z2136⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z547,(R Z5990 u68 68),Z547,Z547⟩,⟨(R u32 Z1523 32),(R Z7162 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R Z7675 u122 122),Z2330,Z2330⟩,Z3501⟩,⟨⟨Z772,Z6386,Z772,Z772⟩,⟨Z1752,(R Z7319 u125 125),Z1752,Z1752⟩,⟨(R u112 Z2481 112),Z7823,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3825⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6763 u68 68) u125 125),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1955,Z7456,Z1955,Z1955⟩,(R u120 Z2821 120),Z4951⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5063,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1127 70),(R Z6801 u68 68),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2004,Z7492,Z2004,Z2004⟩,(R u57 Z2947 57)⟩,⟨⟨Z350,Z5287,Z350,Z350⟩,⟨Z1350,Z7072,Z1350,Z1350⟩,⟨Z2204,(R Z7602 u122 122),Z2204,Z2204⟩,Z3325⟩,⟨⟨(R Z616 u68 68),(R Z6166 u125 125),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1578 32),(R Z7212 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z7749,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3619⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6558 u122 122),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1815,(R Z7361 u125 125),Z1815,Z1815⟩,(R u113 Z2605 113),Z3883⟩⟩,⟨⟨⟨Z157,Z5105,Z157,Z157⟩,⟨Z1167,(R Z6823 u68 68),Z1167,Z1167⟩,⟨Z2026,Z7522,Z2026,Z2026⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z475,Z5401,Z475,Z475⟩,⟨(R u123 Z1404 123),Z7109,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2249 48),(R Z7627 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3392⟩,⟨⟨(R Z667 u73 73),Z6254,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1629 32),(R Z7264 u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),(R Z7775 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3665⟩,⟨⟨Z967,(R Z6642 u122 122),Z967,Z967⟩,⟨Z1856,(R Z7391 u125 125),Z1856,Z1856⟩,(R u120 Z2671 120),Z4768⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5160,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1196,(R (R Z6853 u68 68) u122 122),Z1196,Z1196⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z7543 u122 122),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,Z3121⟩,⟨⟨Z518,Z5745,Z518,Z518⟩,⟨Z1466,Z7145,Z1466,Z1466⟩,⟨Z2292,(R Z7659 u125 125),Z2292,Z2292⟩,Z3454⟩,⟨⟨Z735,Z6326,Z735,Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7295,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7802 u125 125),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3762⟩,⟨⟨Z1017,(R Z6742 u68 68),Z1017,Z1017⟩,⟨Z1919,Z7430,Z1919,Z1919⟩,(R u120 Z2774 120),Z4905⟩⟩,⟨⟨⟨Z308,Z5230,Z308,Z308⟩,⟨(R u120 (R u96 Z1245 96) 120),(R Z6874 u68 68),(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨Z2159,Z7569,Z2159,Z2159⟩,(R Z3234 u59 59)⟩,⟨⟨Z558,(R Z6006 u68 68),Z558,Z558⟩,⟨(R u32 Z1533 32),(R Z7169 u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2339,(R Z7682 u122 122),Z2339,Z2339⟩,Z3517⟩,⟨⟨Z777,Z6414,Z777,Z777⟩,⟨Z1760,Z7326,Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R Z7829 u125 125),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3859⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6771 u68 68),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u70 Z1960 70),(R Z7465 u122 122),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2828,Z4984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28315 ok28315)
