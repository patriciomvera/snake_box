import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36822 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 9224263834251578359834) (lf 1138821)) (node (lf 26940786663461) (lf 774702707247513624) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 738678858970333196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930637) (lf 747674506776330252) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 918823944650850332) (lf 945847186716246054) (lf 112711552966797)) (node (lf 855780697969049742) (lf 963856090620674076) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12322848423588720623686) (lf 141297310842902) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16577872054) (lf 945833992576712718) (lf 16577872054) (lf 16577872054))) (node (node (lf 3557007381) (lf 981880387217866798) (lf 1098989367538040882) (lf 3557007381)) (node (lf 3825655849) (lf 7527109346167288709164) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 141301337702442) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 111055640870932) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069837) (lf 963886879429279828) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 137453651968154) (lf 882780298318872584) (lf 137453651968154) (lf 137453651968154)) (node (lf 3408193) (lf 891795194289471510) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 882795691481841700) (lf 40134926016521)) (node (lf 11879653541) (lf 1134990677303558168) (lf 11879653541) (lf 11879653541)) (node (lf 14027399305) (lf 1125988426924900364) (lf 14027399305) (lf 14027399305)) (node (lf 16175161519) (lf 1062926485121548300) (lf 16175161519) (lf 16175161519))) (node (node (lf 87420906365067) (lf 878304192522305566) (lf 9002920926362240368678) (lf 87420906365067)) (node (lf 11879686313) (lf 6862972508620426952734) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 891801247240732698) (lf 5436465229) (lf 5436465229)) (node (lf 139105067032763) (lf 909809593067159572) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118209782161559) (lf 98966986227764) (lf 8707773037675025088580) (lf 118209782161559)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 141303619682354) (lf 135804116164807) (lf 135804116164807)) (node (lf 3375385) (lf 1098987168514752532) (lf 3375385) (lf 3375385))) (node (node (lf 52231030431771) (lf 119857707204698) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 8855419052257054507084) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 9002749773083725561864) (lf 6376054863) (lf 6376054863)) (node (lf 3539273) (lf 9224281846451064619030) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900803498022609028) (lf 734172511369134104) (lf 7305793448880598712356) (lf 900803498022609028)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 1157554856136638478) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974449) (lf 891790796242714638) (lf 1974449) (lf 1974449))) (node (node (lf 26939175854093) (lf 900812295390167080) (lf 135247849472042) (lf 26939175854093)) (node (lf 93091568025198314593337380) (lf 7822338308443889827870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 1157533966891794468) (lf 14027432081) (lf 14027432081)) (node (lf 114852675792886373586534460) (lf 1125984577425457172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 828750302635278472) (lf 900822190994817082) (lf 9224317901636362715206) (lf 828750302635278472)) (node (lf 137451571470490) (lf 8855256909476329340980) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901717) (lf 1157559257941311558) (lf 8120901717) (lf 8120901717)) (node (lf 3490079) (lf 1126034055449444372) (lf 3490079) (lf 3490079))) (node (node (lf 270367) (lf 6862900443329807499280) (lf 270367) (lf 270367)) (node (lf 1728707) (lf 1135024762164019286) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 9002893888271801679880) (lf 1777825) (lf 1777825)) (node (lf 3424599) (lf 9224110711864247484442) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1206988891270283277) (lf 963859940656201752) (lf 9224281854147646013476) (lf 1206988891270283277)) (node (lf 1062952877965025420) (lf 7527109337371195686940) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082829) (lf 107762944606228) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727329169461) (lf 7453178238191565750286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674566190327676371080) (lf 927836092177694764) (lf 1108019656671526954) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 1134999473530830888) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1157532867514368038) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056895) (lf 909818389160312852) (lf 1056895) (lf 1056895))) (node (node (lf 102814874558603) (lf 981894680869027912) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091067) (lf 900819989488533558) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 1157560360539963508) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375405) (lf 9002749780780306956310) (lf 3375405) (lf 3375405))) (node (node (lf 99517145063557) (lf 1080943083862753296) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 141296371138568) (lf 1630279) (lf 1630279)) (node (lf 565285) (lf 1098955282677137420) (lf 565285) (lf 565285)) (node (lf 3482023) (lf 891797393312727066) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 9224317877447106904090) (lf 1597579)) (node (lf 10920724719606218145800) (lf 7896026202248525037592) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 88520081621004) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 9076545758776975998988) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980976582794) (lf 963859940924637212) (lf 1125991174495420454) (lf 7527046286980976582794)) (node (lf 3288719377) (lf 981870489130188828) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 1157536164975558678) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445950812216) (lf 9002893891570336563214) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801187861) (lf 1135014320159031342) (lf 1098993765584617522) (lf 46732801187861)) (node (lf 3825639449) (lf 8043699245025388494892) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907479) (lf 107762944606258) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293453) (lf 135247849472020) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 1080980471888609364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 1062924286098046984) (lf 8389369947) (lf 8389369947)) (node (lf 3522881) (lf 1098960780235522070) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188989886728962057) (lf 819744752043212816) (lf 1062939679261016100) (lf 1188989886728962057)) (node (lf 11879653513) (lf 6346391615862070296604) (lf 11879653513) (lf 11879653513)) (node (lf 50033081294923) (lf 725162012908371982) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108044462) (lf 9002893890470824935436) (lf 16108044462) (lf 16108044462))) (node (node (lf 113810124972175) (lf 954870333990141982) (lf 9076743931454231822374) (lf 113810124972175)) (node (lf 16174686377) (lf 819742002056183838) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 1157559254988521498) (lf 5436448841) (lf 5436448841)) (node (lf 1135045111048913082) (lf 1107967979624251412) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 963870386419859607) (lf 900819991971561526) (lf 9076743947946906239044) (lf 963870386419859607)) (node (lf 32439015923739) (lf 1135001672554086444) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108004270019068102) (lf 1157533969039278148) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3490073) (lf 1062960569982205972) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550798358) (lf 10939777144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 9298239989218691383372) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 9224119709167897591816) (lf 6375989279) (lf 6375989279)) (node (lf 3260747) (lf 9076861016248450646038) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597722763) (lf 878296495538143256) (lf 9002893903664964468772) (lf 9597722763)) (node (lf 59926403964941) (lf 8855211860285916020764) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 88521021014036) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 1098956382188765198) (lf 16846332147) (lf 16846332147))) (node (node (lf 82208726765350394861289480) (lf 963862690173468712) (lf 1062957271447273514) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 918821193858514974) (lf 103366442524836) (lf 103366442524836)) (node (lf 1728595) (lf 1157540563961659428) (lf 1728595) (lf 1728595)) (node (lf 139104664527037) (lf 882795691481792532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972878685320454280) (lf 963872585778118714) (lf 9076897071433748742214) (lf 972878685320454280)) (node (lf 4094124077) (lf 7822338320538517733428) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 1157562556744679498) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 693636808805924886) (lf 3227943) (lf 3227943))) (node (node (lf 1319071) (lf 7527046280379342618640) (lf 1319071) (lf 1319071)) (node (lf 5704851525) (lf 1080983765792981082) (lf 5704851525) (lf 5704851525)) (node (lf 1990891) (lf 639588115719241740) (lf 1990891) (lf 1990891)) (node (lf 3375457) (lf 7748380193164053757978) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112709673787531) (lf 1134996726496591896) (lf 9224317882944665042980) (lf 112709673787531)) (node (lf 26941189349415) (lf 9297996768450533867548) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 111061479538708) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554908754132) (lf 738668407033200654) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 188437) (lf 94568939716652) (lf 1062957271447273522) (lf 188437)) (node (lf 101717107859607) (lf 6862999537914772619308) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 1157540564095877158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105597) (lf 1107976775717404692) (lf 2105597) (lf 2105597))) (node (node (lf 120407194820747) (lf 954875282128011340) (lf 120407194820747) (lf 120407194820747)) (node (lf 12684992669) (lf 9298077847537477845046) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 6051162634893771505672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359023) (lf 7231871356900223533078) (lf 3359023) (lf 3359023))) (node (node (lf 810740302977712260) (lf 6862891440528599253016) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 179226167279687) (lf 141296371318792) (lf 179226167279687) (lf 179226167279687)) (node (lf 16107765928) (lf 693631311247785996) (lf 16107765928) (lf 16107765928)) (node (lf 3375481) (lf 1098962979258777626) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 13221568645) (lf 3441023) (lf 7231871364596804927524) (lf 13221568645)) (node (lf 92919941079177) (lf 7822338305145354944536) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270279) (lf 882782501436162060) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091565) (lf 891789696731267084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 25840603766799) (lf 1134996726765027356) (lf 9002893904764476096550) (lf 25840603766799)) (node (lf 7583703085) (lf 6862945487022662680606) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1157560354231730198) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827377979483) (lf 9224317870850037137422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836387863) (lf 900818892459933748) (lf 1126029657402867762) (lf 47830836387863)) (node (lf 8120639513) (lf 918828890439909420) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 141300800766002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 945863679390810132) (lf 3293455) (lf 3293455))) (node (node (lf 87971467575436) (lf 116559172321364) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 1080966173606936634) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 7748515298953851863062) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001325701) (lf 927831143100301328) (lf 882795691481907236) (lf 92919001325701)) (node (lf 1342104577880981547) (lf 7379409283991684235292) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 1157509776159227918) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 9076743917160580661260) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697611) (lf 89620801847326) (lf 9224471006431507546150) (lf 113811198697611)) (node (lf 1378133375436881971) (lf 7822257243650597011486) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 1157516374705487908) (lf 5436416017) (lf 5436416017)) (node (lf 1130536563082215610) (lf 84665750994964) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 84628054144109948558278664) (lf 963870386754863158) (lf 9224471022924181962820) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 9297996778346138517550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270018969750) (lf 1157554859760517188) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3440925) (lf 1062964968028782612) (lf 3440925) (lf 3440925))) (node (node (lf 105014032031895) (lf 7600743184681767469072) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105529) (lf 1135019264740130892) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 882780298319118344) (lf 778321) (lf 778321)) (node (lf 3457357) (lf 738675004639838234) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13624270987) (lf 819744752580083736) (lf 7748524313849688014884) (lf 13624270987)) (node (lf 97318390243469) (lf 8043564128240474112028) (lf 97318390243469) (lf 97318390243469)) (node (lf 59929625469003) (lf 141298384551956) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315731) (lf 675618012249899022) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 92369916510248) (lf 1098987168514752554) (lf 82209907429036952849055752)) (node (lf 134153036538020) (lf 9298140884738121613342) (lf 134153036538020) (lf 134153036538020)) (node (lf 133605361377491) (lf 1157560355171254308) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153060609204256956) (lf 1062939679260966932) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 50029859676187) (lf 1080966176089964602) (lf 9076743951245441122378) (lf 50029859676187)) (node (lf 4094074909) (lf 7822347327737772490804) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 1098993768604794962) (lf 14564368585) (lf 14564368585)) (node (lf 3457321) (lf 7453178242589612261398) (lf 3457321) (lf 3457321))) (node (node (lf 1351843) (lf 7600869285471334072336) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 138546921832568) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 738667307118788620) (lf 1990819) (lf 1990819)) (node (lf 3490145) (lf 84665751126042) (lf 3490145) (lf 3490145)))) (node (node (node (lf 86321394720901) (lf 756694358065217564) (lf 9076897052742051069988) (lf 86321394720901)) (node (lf 11142112670088899641358) (lf 8043699236229295472668) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1062963875027697860) (lf 129753177489428) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 138554908508340) (lf 8707601871202370748430) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 221207) (lf 819750800632234030) (lf 909835981346619442) (lf 221207)) (node (lf 135801968320663) (lf 7822230229749414133804) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 1157562554328760358) (lf 134704738771141) (lf 134704738771141)) (node (lf 3350935) (lf 108856349114388) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 1080976071694614604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 9298140897932261146678) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 639585915219591176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391797) (lf 9076545764274534137878) (lf 3391797) (lf 3391797))) (node (node (lf 161631296618535) (lf 6420178589958019465240) (lf 161631296618535) (lf 161631296618535)) (node (lf 113263121064130) (lf 1157540562082611208) (lf 113263121064130) (lf 113263121064130)) (node (lf 16846266603) (lf 738667308058443788) (lf 16846266603) (lf 16846266603)) (node (lf 3473785) (lf 7748515301152875118618) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 882795696314450053) (lf 734170311808974864) (lf 9002758795676143108132) (lf 882795696314450053)) (node (lf 101716168335497) (lf 9298122867041077215256) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 1157540562351046668) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399415980) (lf 882782497342373900) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1215997190170869775) (lf 783715955963707422) (lf 7748524314949199642662) (lf 1215997190170869775)) (node (lf 11879702701) (lf 7527046288075924013086) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 141297579278362) (lf 13893197967) (lf 13893197967)) (node (lf 1702429936701104186) (lf 82466190835732) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 5838921751) (lf 954870335466537012) (lf 8707755023276515573828) (lf 5838921751)) (node (lf 12416622761) (lf 9298113870836938735660) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748119) (lf 141301337702450) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440913) (lf 1126007667169984532) (lf 3440913) (lf 3440913))) (node (node (lf 1302559) (lf 1135024764781297750) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 7896161338824648720460) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 693629112761401352) (lf 6376087639) (lf 6376087639)) (node (lf 3293511) (lf 9076689879462610255894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187435657) (lf 963877532305375248) (lf 1062939679261081636) (lf 110511187435657)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 88520215904270) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132188794928) (lf 738668406630416398) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837190414786698) (lf 783718705078321192) (lf 111055640870954) (lf 927837190414786698)) (node (lf 29140480991253) (lf 9297996769550045495326) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 141298250432548) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792889672658419804) (lf 945840589646282772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101715094462601) (lf 100066497855542) (lf 9224281872839343685702) (lf 101715094462601)) (node (lf 104466222637210) (lf 981880384734838830) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401673) (lf 1157562556342026308) (lf 5973401673) (lf 5973401673)) (node (lf 3359007) (lf 1099008059235991572) (lf 3359007) (lf 3359007))) (node (node (lf 855771900802187414) (lf 6862891436130552741904) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9445588753034933305504) (lf 116556689244244) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 1062924286098292744) (lf 729169) (lf 729169)) (node (lf 3457359) (lf 7748371185964799000602) (lf 3457359) (lf 3457359)))) (node (node (node (lf 24740957921293) (lf 918823944382414872) (lf 7748542328248197529636) (lf 24740957921293)) (node (lf 130303739076749) (lf 8043591149838238384156) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 10804936724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867061) (lf 9224047654872394416142) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 1098993765584617514) (lf 114908697059465)) (node (lf 65424767508519) (lf 6641602578033813061672) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089990970954113218) (lf 141298384584742) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 115457138711704186634616894) (lf 91262283989012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6107160603) (lf 918844286085726280) (lf 9076897078030818508882) (lf 6107160603)) (node (lf 8389107741) (lf 1135006070600597556) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 1157559260491448428) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 738672805616582678) (lf 3244331) (lf 3244331))) (node (node (lf 3020234789) (lf 837748703984304144) (lf 3020234789) (lf 3020234789)) (node (lf 7822338331541218279556) (lf 725156514947497992) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 892997) (lf 882782497342128140) (lf 892997) (lf 892997)) (node (lf 3375473) (lf 945840589646413850) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112711552868493) (lf 810737553593761820) (lf 1062940778772643878) (lf 112711552868493)) (node (lf 105015105872015) (lf 8043708243428550230044) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027648652) (lf 141304022384660) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 66528440148023) (lf 1062927584633110542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 679963) (lf 927837191689322542) (lf 1107994367903711282) (lf 679963)) (node (lf 1107986675685179542) (lf 810742498980167724) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134154714497220) (lf 108862456250410) (lf 134154714497220) (lf 134154714497220)) (node (lf 3514795) (lf 134148203560980) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 112163273293900) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 8043699252721969889338) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 738665108095533064) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391803) (lf 909809593067323414) (lf 3391803) (lf 3391803))) (node (node (lf 95668787273890) (lf 6641602569237720039448) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535120453701) (lf 141296639574028) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 8707601870102859120652) (lf 16846250187) (lf 16846250187)) (node (lf 3219847) (lf 9224254827052323602458) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1335429) (lf 3416479) (lf 9076707896060143026202) (lf 1335429)) (node (lf 22542605918217) (lf 7600842268271616311320) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095304) (lf 1157515273583230988) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727060930605) (lf 747674507313201164) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 927831143905607708) (lf 1062940778772709414) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 88520752775190) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135805928128694) (lf 1062927584633176078) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 29139004497941) (lf 1080959579020197934) (lf 1107996566926999602) (lf 29139004497941)) (node (lf 3825655833) (lf 8043618180232095678508) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 141303082745898) (lf 65426781003847) (lf 65426781003847)) (node (lf 3326217) (lf 115454224252948) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569883) (lf 963886881576763476) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341855) (lf 927843786276061242) (lf 8523341855) (lf 8523341855)) (node (lf 1126020317460381850) (lf 891787497707831304) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440961) (lf 909809593067388950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 783715955024183312) (lf 891802890870800420) (lf 40134926082057)) (node (lf 101716168319113) (lf 83571340410904) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270217) (lf 1157562552583929868) (lf 14564270217) (lf 14564270217)) (node (lf 16174932143) (lf 1098955282677383180) (lf 16174932143) (lf 16174932143))) (node (node (lf 96216999387275) (lf 918823944785068062) (lf 9224281855247157641254) (lf 96216999387275)) (node (lf 11879686289) (lf 8043564129339985739806) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 1157536165243994138) (lf 5436465225) (lf 5436465225)) (node (lf 138005018534075) (lf 945838390622994452) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 9224281871739832057924) (lf 118209782210711)) (node (lf 67624059232283) (lf 981879285223211052) (lf 67624059232283) (lf 67624059232283)) (node (lf 118211661586583) (lf 135247849472033) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408153) (lf 1107994367903711252) (lf 3408153) (lf 3408153))) (node (node (lf 34636696838159) (lf 131952335110256) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105535) (lf 9298140910026889052236) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 747672308289945608) (lf 8523604055) (lf 8523604055)) (node (lf 3162443) (lf 9002956946363166375958) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900812294115631236) (lf 734173610880778264) (lf 7453367401470543560740) (lf 900812294115631236)) (node (lf 59926403964965) (lf 6862963500321660567580) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1157559254183215118) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177937) (lf 909805195020632078) (lf 16175177937) (lf 16175177937))) (node (node (lf 26939175854089) (lf 918826693899681832) (lf 137447141163050) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 8043699237328807100446) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 909817295487451172) (lf 16174948553) (lf 16174948553)) (node (lf 139105067245805) (lf 747687700647411732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 972865490711134344) (lf 918836589504331834) (lf 9003074066341757288518) (lf 972865490711134344)) (node (lf 137451705688218) (lf 9297978767246163886132) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385241) (lf 1157540566511796298) (lf 5973385241) (lf 5973385241)) (node (lf 3522847) (lf 1126035154961088532) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 7600770206279531741200) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 117656200872022) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 9076743914961557405704) (lf 2105553) (lf 2105553)) (node (lf 3359067) (lf 747682203894595610) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1207006484530069517) (lf 981874339165716504) (lf 8707809048879858073636) (lf 1207006484530069517)) (node (lf 1062952877763625100) (lf 8043618171436002656284) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 141300398063636) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664576213) (lf 7748326143371455447054) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7674638256168252850316) (lf 954857689941966892) (lf 891820483057057842) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 6641611587432091074604) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 891803996489564198) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056893) (lf 945847186716147732) (lf 1056893) (lf 1056893))) (node (node (lf 120407060603019) (lf 109962102505544) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685058221) (lf 7822338321638029361206) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1157562559563251828) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 9076536757075279380502) (lf 3391789) (lf 3391789))) (node (node (lf 99517413499013) (lf 79173293899792) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1157509775756574728) (lf 47834058006599) (lf 47834058006599)) (node (lf 16174882985) (lf 1107962482066096140) (lf 16174882985) (lf 16174882985)) (node (lf 3506545) (lf 909811792090644506) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 106663500660868) (lf 3539325) (lf 9224434971037418749978) (lf 106663500660868)) (node (lf 10920724719606218129416) (lf 819738703521300504) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 110514274869385) (lf 141296639754252) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 9224119711366920847372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 981874339434151964) (lf 7453367402570055188518) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 1080949680932519964) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 1157554856673509398) (lf 14027448523) (lf 14027448523)) (node (lf 13872528070710259286072) (lf 7748542316153569624078) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1237015) (lf 95668451393582) (lf 1108000964973576242) (lf 1237015)) (node (lf 8120639541) (lf 8855355984270085161004) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 141300398063666) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 137447141163028) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 116559172272212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 981886981401952314) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 1098953083653881864) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 1107967979624480790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432581) (lf 837759150552727568) (lf 1098968476816850980) (lf 84122371432581)) (node (lf 12416524425) (lf 6420178592157042720796) (lf 12416524425) (lf 12416524425)) (node (lf 181424653697099) (lf 1157507577135939598) (lf 181424653697099) (lf 181424653697099)) (node (lf 131957100495022) (lf 9076680866765797359628) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113811198713999) (lf 963859941058854942) (lf 9224317884044176670758) (lf 113811198713999)) (node (lf 16174686353) (lf 7379535385880762466334) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1157560354500165658) (lf 7583965261) (lf 7583965261)) (node (lf 1135045111048782010) (lf 738675003700232212) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 117659959230615) (lf 918834390481076278) (lf 9224317900536851087428) (lf 117659959230615)) (node (lf 67623924949035) (lf 819750798149206062) (lf 67623924949035) (lf 67623924949035)) (node (lf 972895731106496662) (lf 1157536168062566468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522841) (lf 1098989367538040852) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614550798350) (lf 138549404876924) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 1080976069211586636) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 74770146476040) (lf 8523603999) (lf 8523603999)) (node (lf 3293515) (lf 9076897045045469675542) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10403029131) (lf 783715955561054232) (lf 9076680879959936892964) (lf 10403029131)) (node (lf 59926403915789) (lf 9297933718055750565916) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 141297579147284) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662547) (lf 1107963581577723918) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 981877088682983464) (lf 1098986069003108394) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 8043708244528061857822) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 1157554857613033508) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153060609606975724) (lf 891802890870751252) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 963877535123947578) (lf 9224480031222948347974) (lf 1269787)) (node (lf 4094124061) (lf 8855355988668131672116) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1062964971585765458) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 693636809342795798) (lf 3309863) (lf 3309863))) (node (node (lf 1319069) (lf 8043555114444149587984) (lf 1319069) (lf 1319069)) (node (lf 5704884293) (lf 1135026961321525338) (lf 5704884293) (lf 5704884293)) (node (lf 1925315) (lf 8707502790911056789516) (lf 1925315) (lf 1925315)) (node (lf 3408225) (lf 8707610884998695272474) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95118293049483) (lf 89620399243288) (lf 9003074047650059616292) (lf 95118293049483)) (node (lf 26941189349391) (lf 837755301054070812) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 115454224113684) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554908754100) (lf 738668407570071566) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 221205) (lf 1135001675037114412) (lf 1098986069003108402) (lf 221205)) (node (lf 135802102669479) (lf 7379508371979579588652) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 1157554857747251238) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105585) (lf 1125991174495322132) (lf 2105585) (lf 2105585))) (node (node (lf 120409073901723) (lf 954875284275494988) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091053) (lf 918834387998048310) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 6124949611188743929864) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457327) (lf 7305658333195195957270) (lf 3457327) (lf 3457327))) (node (node (lf 810742502000967812) (lf 8043483061248158040088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 179226167328839) (lf 88519813251080) (lf 179226167328839) (lf 179226167328839)) (node (lf 1638568) (lf 693631311784656908) (lf 1638568) (lf 1638568)) (node (lf 3408249) (lf 1107970178647736346) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 11074117765) (lf 3473791) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 11342766245) (lf 8855355973274968883224) (lf 11342766245) (lf 11342766245)) (node (lf 119310502125705) (lf 1157532865769537548) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057627309) (lf 909804095509184524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789811215) (lf 89620667678748) (lf 9076680881059448520742) (lf 43432789811215)) (node (lf 3288670225) (lf 8043537107742221467678) (lf 3288670225) (lf 3288670225)) (node (lf 14027448463) (lf 1157515274522755098) (lf 14027448463) (lf 14027448463)) (node (lf 69827377979451) (lf 9224434964440348983310) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447000599) (lf 918833290969448500) (lf 1108019656671526962) (lf 47832447000599)) (node (lf 12416639157) (lf 8855364991469339918380) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 115454224252961) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326223) (lf 1062957271447273492) (lf 3326223) (lf 3326223))) (node (node (lf 103364831715482) (lf 116561319805012) (lf 103364831715482) (lf 103364831715482)) (node (lf 516145) (lf 1135009369135480890) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 675614714251886600) (lf 8389369933) (lf 8389369933)) (node (lf 3211591) (lf 8707745990788493377558) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110511187370117) (lf 954852740864573456) (lf 891802890870865956) (lf 110511187370117)) (node (lf 163830319906859) (lf 7600770212876601507868) (lf 163830319906859) (lf 163830319906859)) (node (lf 129206509478091) (lf 738678859104550926) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200706608) (lf 9076861010750892507148) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 113811198828687) (lf 1134996726899245086) (lf 9224480013630762303526) (lf 113811198828687)) (node (lf 1482805) (lf 8043618172535514284062) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 90170758348836) (lf 7583965201) (lf 7583965201)) (node (lf 2072701) (lf 882790193923571732) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 963877534855512118) (lf 9224480030123436720196) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 837765196658720814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108003719927611542) (lf 1098986069003108385) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3473693) (lf 1098993765584617492) (lf 3473693) (lf 3473693))) (node (node (lf 105014032031887) (lf 684626316653428752) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 1080977168723214414) (lf 1450145) (lf 1450145)) (node (lf 1056863) (lf 891787497708077064) (lf 1056863) (lf 1056863)) (node (lf 3490125) (lf 7231862351899992031258) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624369291) (lf 837759151089598488) (lf 8707755005684329529380) (lf 13624369291)) (node (lf 130304007577765) (lf 783712105525526556) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 10804871188) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 675618012786769934) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 783720904101576748) (lf 1126008766681628714) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 981871588641816606) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 981902380739748034) (lf 1125990077601628196) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827243728991) (lf 1098968476816801812) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3959660571) (lf 102265521111098) (lf 9224434997425697816650) (lf 3959660571)) (node (lf 8389107765) (lf 8855392017465150701620) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 1157559258746617938) (lf 14564368537) (lf 14564368537)) (node (lf 3506473) (lf 7748326147769501958166) (lf 3506473) (lf 3506473))) (node (node (lf 1368227) (lf 819734305474789392) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 141303082745889) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 747674506507747340) (lf 1597603) (lf 1597603)) (node (lf 3514795) (lf 882790193923702810) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112709673787525) (lf 774708756574732316) (lf 9224471005331995918372) (lf 112709673787525)) (node (lf 97318524477583) (lf 8855355975473992138780) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 141303082745876) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 9002749776382260445198) (lf 2023543) (lf 2023543))) (node (node (lf 417815) (lf 837765199141748782) (lf 945864778902454322) (lf 417815)) (node (lf 855785096552431766) (lf 7896017206044386557996) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1098997070630109380) (lf 10804936746) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3416479) (lf 111055640805396) (lf 3416479) (lf 3416479))) (node (node (lf 981886983818403978) (lf 112161125761100) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341807) (lf 1080963974583681078) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 639585917232857096) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424565) (lf 9224119716864478986262) (lf 3424565) (lf 3424565))) (node (node (lf 161631833489447) (lf 6862900447727854010392) (lf 161631833489447) (lf 161631833489447)) (node (lf 117661167575234) (lf 1157554855733985288) (lf 117661167575234) (lf 117661167575234)) (node (lf 15906726091) (lf 7231862344203410636812) (lf 15906726091) (lf 15906726091)) (node (lf 3506553) (lf 8707745992987516633114) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1122313) (lf 734172510832263184) (lf 9076545771971115532324) (lf 1122313)) (node (lf 12416524455) (lf 963853891597418520) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1157554856002420748) (lf 14564270277) (lf 14564270277)) (node (lf 1080994218401956012) (lf 891789696731332620) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1216014782356914191) (lf 810737553727979550) (lf 9076689888258703278118) (lf 1216014782356914191)) (node (lf 11879702697) (lf 7600833264370896437278) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 88521021210650) (lf 13893165199) (lf 13893165199)) (node (lf 1702428837122097210) (lf 82466727706644) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 47832447049751) (lf 963869287243235380) (lf 9002902928456405270596) (lf 47832447049751)) (node (lf 12416622745) (lf 954857687458938924) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 129753177489458) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457297) (lf 909835981346619412) (lf 3457297) (lf 3457297))) (node (node (lf 17044242358287) (lf 117658683949142) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 8855392030659290234956) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 9224065665972369047560) (lf 6376087631) (lf 6376087631)) (node (lf 3342663) (lf 9224263832052555104278) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261177481) (lf 981874338628845584) (lf 1098968476816916516) (lf 110512261177481)) (node (lf 26941055131685) (lf 711654511084814364) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206375243915) (lf 909815644944941070) (lf 129206375243915) (lf 129206375243915)) (node (lf 1974509) (lf 747675606019375118) (lf 1974509) (lf 1974509))) (node (node (lf 927837191354310794) (lf 810740302842593320) (lf 115454224252970) (lf 927837191354310794)) (node (lf 64324987412517) (lf 837756400565698590) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 882795697723179044) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792889672658419772) (lf 1062934181702746132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 119307280507017) (lf 1135007172595253302) (lf 8707809067571555745862) (lf 119307280507017)) (node (lf 137451705696443) (lf 1080959576537169966) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 909835987185123398) (lf 8120901719) (lf 8120901719)) (node (lf 3408159) (lf 1108015258624950292) (lf 3408159) (lf 3408159))) (node (node (lf 855771900802187406) (lf 7600761199080276983824) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1614019) (lf 1135023662786642004) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 1098953083654127624) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391829) (lf 8707601877799440515098) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42333143965709) (lf 927831143637172248) (lf 8707773020082839044132) (lf 42333143965709)) (node (lf 846773498580074636) (lf 8855247889082935050268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 8657453076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121131093) (lf 693632410759413774) (lf 8121131093) (lf 8121131093))) (node (node (lf 97316510998665) (lf 837764099630121004) (lf 1126015363751493674) (lf 97316510998665)) (node (lf 34638307680295) (lf 819747499614322728) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 91270270042150) (lf 1744981) (lf 1744981)) (node (lf 14093889002893577273406) (lf 91262820859924) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 50031738740763) (lf 918844288233209928) (lf 9224480037820018114642) (lf 50031738740763)) (node (lf 12685107381) (lf 8043618185729653817398) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978123) (lf 1157560360003092588) (lf 67626206978123) (lf 67626206978123)) (node (lf 3260715) (lf 7305649325995941199894) (lf 3260715) (lf 3260715))) (node (node (lf 3557105701) (lf 900799098767605776) (lf 3557105701) (lf 3557105701)) (node (lf 918844288368394372) (lf 630578723279699976) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892965) (lf 891789696731086860) (lf 892965) (lf 892965)) (node (lf 3408241) (lf 1062934181702877210) (lf 3408241) (lf 3408241)))) (node (node (node (lf 95118293049477) (lf 819744752848519196) (lf 882796790993535014) (lf 95118293049477)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1157509776696098838) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 1125977980355821582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 679987) (lf 954858789453594670) (lf 1126008766681628722) (lf 679987)) (node (lf 1107989974220062870) (lf 810742499382820908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134154915848388) (lf 111061479538730) (lf 134154915848388) (lf 134154915848388)) (node (lf 3547567) (lf 135247849406484) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 963883580894396494) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309023) (lf 8855355991966666555450) (lf 4228309023) (lf 4228309023)) (node (lf 137453652033738) (lf 747672307484491784) (lf 137453652033738) (lf 137453652033738)) (node (lf 3506491) (lf 1107967979624415254) (lf 3506491) (lf 3506491))) (node (node (lf 100066833784994) (lf 7527046284777389129752) (lf 100066833784994) (lf 100066833784994)) (node (lf 48933166964805) (lf 675616918576742412) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 9002749775282748817420) (lf 1941613) (lf 1941613)) (node (lf 3244411) (lf 7453376403172240179226) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 1597573) (lf 3441021) (lf 9224281848650087874586) (lf 1597573)) (node (lf 31338833174537) (lf 7527082313574408159256) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039078920) (lf 747686058225090572) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129722466349) (lf 7231871351402665394188) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7526974222789667537028) (lf 954852741669879836) (lf 1098969576328544294) (lf 7526974222789667537028)) (node (lf 3288719405) (lf 981870488727535644) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623630) (lf 141297310908438) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 135805928128694) (lf 1098956382189010958) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 46731190542357) (lf 1080971124630487086) (lf 1126010965704917042) (lf 46731190542357)) (node (lf 8120639543) (lf 837764097147093036) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 141303619682346) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 129749620244500) (lf 3178765) (lf 3178765))) (node (node (lf 85835946946058649289785356) (lf 981901277938794580) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325111) (lf 8043735281518988918842) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 909801896485748744) (lf 6241869909) (lf 6241869909)) (node (lf 3473729) (lf 945838390623223830) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188972293469110281) (lf 878297594512916496) (lf 909817289648717860) (lf 1188972293469110281)) (node (lf 12416524453) (lf 1134990677437808664) (lf 12416524453) (lf 12416524453)) (node (lf 7969930299079227113608) (lf 88520215658510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772278959) (lf 1107962482066341900) (lf 15772278959) (lf 15772278959))) (node (node (lf 113809185431691) (lf 927831144039825438) (lf 8707809049979369701414) (lf 113809185431691)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 1157540563290570778) (lf 7583965263) (lf 7583965263)) (node (lf 138004481663163) (lf 1062931982679457812) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100066162573463) (lf 98966986276916) (lf 8707809066472044118084) (lf 100066162573463)) (node (lf 34638576115755) (lf 1080958477025542188) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116164759) (lf 141303753916466) (lf 135804116164759) (lf 135804116164759)) (node (lf 3424537) (lf 1126008766681628692) (lf 3424537) (lf 3424537))) (node (node (lf 86440483642843358226989070) (lf 131954482593904) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548473) (lf 981896877409255500) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 7305658325498614562824) (lf 6376054815) (lf 6376054815)) (node (lf 3195211) (lf 9076743922658138800150) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900812294652502148) (lf 756694357796782104) (lf 7748515306650433257508) (lf 900812294652502148)) (node (lf 33538124898317) (lf 7527046286976412385308) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058123378647646346) (lf 1157562552718147598) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177905) (lf 945833992576466958) (lf 16175177905) (lf 16175177905))) (node (node (lf 26939175837705) (lf 954855490918711336) (lf 891820483057057834) (lf 26939175837705)) (node (lf 134702591025317) (lf 8855355976573503766558) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 1157536165915082788) (lf 14027399313) (lf 14027399313)) (node (lf 139105067245757) (lf 90162772344852) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 972878685320454294) (lf 927843788759089210) (lf 9076861042636729712710) (lf 972878685320454294)) (node (lf 1548349) (lf 819754096684089396) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1157554860163170378) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 6051225692985136201750) (lf 3162407) (lf 3162407))) (node (node (lf 270361) (lf 8043492064049366286352) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 1135024762298269782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 9224479997138087886856) (lf 1712289) (lf 1712289)) (node (lf 3539291) (lf 7231871359099246788634) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1207006484530167821) (lf 1080953530968047640) (lf 9002956954059747770404) (lf 1207006484530167821)) (node (lf 8707709976289488437388) (lf 8855274910680699322396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 108862456250388) (lf 112713566560397) (lf 112713566560397)) (node (lf 134706483601589) (lf 9076491716680959082510) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850312) (lf 963864889196724268) (lf 909834881834975282) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 909818394999078950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1056889) (lf 1062940778772611092) (lf 1056889) (lf 1056889))) (node (node (lf 120409073885339) (lf 109962102554696) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 7896125297933001785398) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 1157562559697469558) (lf 67626341195803) (lf 67626341195803)) (node (lf 3457325) (lf 747680004334469142) (lf 3457325) (lf 3457325))) (node (node (lf 810742502202319010) (lf 1134986279391297552) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468220762757857351) (lf 1157515273314795528) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1966280) (lf 9076473701182937939980) (lf 1966280) (lf 1966280)) (node (lf 3539313) (lf 945840589646479386) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 9463472261) (lf 3359103) (lf 747687700915863588) (lf 9463472261)) (node (lf 97318121824421) (lf 8043618169236979400728) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399367) (lf 88520081686540) (lf 14027399367) (lf 14027399367)) (node (lf 130307900154029) (lf 76969169731596) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980976582788) (lf 981891931620196380) (lf 7748515307749944885286) (lf 7527046286980976582788)) (node (lf 3288703017) (lf 85770363666460) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 1107967979624341526) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872528070710125068344) (lf 9224281842053018107918) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 2080579607) (lf 819754099167117364) (lf 1126015363751493682) (lf 2080579607)) (node (lf 3825541145) (lf 918828890037256236) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151174) (lf 108862456250418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 891820483057057812) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663781805736230924) (lf 116561319755860) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1107960283042840584) (lf 6241820749) (lf 6241820749)) (node (lf 3178821) (lf 7305793441184017317910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454789) (lf 900809545336029200) (lf 1107975676205809700) (lf 92918464454789)) (node (lf 6789194545579406164104) (lf 6641539521041959993372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 725164211931660302) (lf 181425459003467) (lf 181425459003467)) (node (lf 16107815086) (lf 9224254819355742208012) (lf 16107815086) (lf 16107815086))) (node (node (lf 96217938911371) (lf 981874339568369694) (lf 9224434977634488516646) (lf 96217938911371)) (node (lf 8855234388183685070992) (lf 7527109338470707314718) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 1157562553523453978) (lf 5436448785) (lf 5436448785)) (node (lf 1135045110511911098) (lf 747682203089190932) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 117659959279767) (lf 927841589735833654) (lf 9003074065242245660740) (lf 117659959279767)) (node (lf 67623924949019) (lf 8043618181331607306286) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108004270019068054) (lf 945863679390810145) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3375389) (lf 1107996566926999572) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550765582) (lf 138551552360572) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 1135019264605880396) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 1107960283043020808) (lf 778333) (lf 778333)) (node (lf 3342667) (lf 9224480004834669281302) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624254603) (lf 878297595049787416) (lf 9224254832549881741348) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 774704906270769180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 90170758299668) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846348531) (lf 1125977980355641358) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 92369916461096) (lf 1126007667169984554) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 8855419026968287068190) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 1098968479837356068) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153060609606975676) (lf 909817289648668692) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2080612379) (lf 981886984287633466) (lf 8707809069770579001418) (lf 2080612379)) (node (lf 8389107771) (lf 9298077846437966217268) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1157554860700041298) (lf 14564384969) (lf 14564384969)) (node (lf 3326247) (lf 7231817313704694988822) (lf 3326247) (lf 3326247))) (node (node (lf 1319065) (lf 774698309201002512) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 131949852033136) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925283) (lf 675616911396077580) (lf 1925283) (lf 1925283)) (node (lf 3440993) (lf 9076545766473557393434) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112710479093899) (lf 734173611149213724) (lf 9076861023945032040484) (lf 112710479093899)) (node (lf 25841409253391) (lf 7822338307344378200092) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 115459526115348) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706416484532) (lf 7231862345302922264590) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 417813) (lf 94568939765804) (lf 1107993268392067122) (lf 417813)) (node (lf 105015642742935) (lf 7527082324569524437036) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771155) (lf 1157559255793827878) (lf 134704738771155) (lf 134704738771155)) (node (lf 3219847) (lf 3355787284) (lf 3219847) (lf 3219847))) (node (node (lf 837756402579759242) (lf 963882481382768716) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091037) (lf 954863185017077814) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 630578717978099720) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522863) (lf 7748380190965030502422) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 9297861658262689251352) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 1157532865501102088) (lf 118211393167559) (lf 118211393167559)) (node (lf 16107765928) (lf 9224065668171392303116) (lf 16107765928) (lf 16107765928)) (node (lf 3424633) (lf 1125984577425653786) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 13221601413) (lf 3506559) (lf 7748380198661611896868) (lf 13221601413)) (node (lf 97318121824393) (lf 9298077831044803428376) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512009) (lf 891801246301208588) (lf 13490512009) (lf 13490512009)) (node (lf 139104127393965) (lf 1062926485121482764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43433863553039) (lf 756694358199435294) (lf 9224254833649393369126) (lf 43433863553039)) (node (lf 7583703081) (lf 6641602572536254922782) (lf 7583703081) (lf 7583703081)) (node (lf 13893198023) (lf 747686059164614682) (lf 13893198023) (lf 13893198023)) (node (lf 68727731871803) (lf 738672804676943892) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3691241495) (lf 927840490224205876) (lf 1126035154961088562) (lf 3691241495)) (node (lf 12416639145) (lf 9298086849239174463532) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 115459526115378) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375377) (lf 1098986069003108372) (lf 3375377) (lf 3375377))) (node (node (lf 846764701413228684) (lf 981902377450422358) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499761) (lf 1080973870188331080) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 9076473698983914684424) (lf 6241755165) (lf 6241755165)) (node (lf 3227975) (lf 9002893895968383074326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110512261111941) (lf 954870333050617872) (lf 909817289648783396) (lf 110512261111941)) (node (lf 163831125213227) (lf 7822131141761518780444) (lf 163831125213227) (lf 163831125213227)) (node (lf 113813212455051) (lf 1157515273717448718) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132188794928) (lf 9224434963340837355532) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 783713206245908618) (lf 89620801896478) (lf 107756703334442) (lf 783713206245908618)) (node (lf 33538661834789) (lf 8855274911780210950174) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 141298250367012) (lf 14027448525) (lf 14027448525)) (node (lf 68727732084845) (lf 891797393312530452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 981884785264377910) (lf 7748542346939895201862) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 7600977388355065577518) (lf 138001394393243) (lf 138001394393243)) (node (lf 1777753) (lf 1157559257807093828) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 1108000964973576212) (lf 3490077) (lf 3490077))) (node (node (lf 105014031999119) (lf 5829873768000938803216) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105521) (lf 1135020364251758670) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 909801896485994504) (lf 761945) (lf 761945)) (node (lf 3539277) (lf 7305649328194964455450) (lf 3539277) (lf 3539277)))) (node (node (node (lf 909811796654784651) (lf 878304192119652376) (lf 9002902910864219226148) (lf 909811796654784651)) (node (lf 103915460010125) (lf 6862999529118679597084) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 17247322132) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389599349) (lf 7453160223793056235534) (lf 8389599349) (lf 8389599349))) (node (node (lf 97316511015053) (lf 810742501865848876) (lf 945866977925742634) (lf 97316511015053)) (node (lf 1499191) (lf 1080950780444147742) (lf 1499191) (lf 1499191)) (node (lf 1089988771796639938) (lf 1157562554194542628) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 14093889002893577470046) (lf 1107975676205760532) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 9224480033421971603530) (lf 6107144219)) (node (lf 4094009373) (lf 9298113875234985246772) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 1157560358258262098) (lf 14564270233) (lf 14564270233)) (node (lf 3522857) (lf 9076491721079005593622) (lf 3522857) (lf 3522857))) (node (node (lf 1351717) (lf 7527109330774125920272) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 141303753916449) (lf 117111747289221) (lf 117111747289221)) (node (lf 133056612024482) (lf 76968632680460) (lf 133056612024482) (lf 133056612024482)) (node (lf 3539297) (lf 891797393312661530) (lf 3539297) (lf 3539297)))) (node (node (node (lf 95118293082253) (lf 783715955829489692) (lf 9224480012531250675748) (lf 95118293082253)) (node (lf 11879702695) (lf 9298077833243826683932) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027697804) (lf 134148203487252) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69827109511255) (lf 747675606824828942) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 679959) (lf 900815593925050414) (lf 1062958370958917682) (lf 679959)) (node (lf 1107989974287311014) (lf 8043591158634331406380) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 118761551708356) (lf 17247387690) (lf 118761551708356) (lf 118761551708356)) (node (lf 3449251) (lf 115454224187412) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621706) (lf 1135019267223158860) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341791) (lf 100064014827574) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 675614712372822024) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 82466727870486) (lf 3359031) (lf 3359031))) (node (node (lf 161631833538599) (lf 7600770210677578252312) (lf 161631833538599) (lf 161631833538599)) (node (lf 117661570228418) (lf 1157559253780561928) (lf 117661570228418) (lf 117661570228418)) (node (lf 2056427) (lf 7305649320498383061004) (lf 2056427) (lf 2056427)) (node (lf 3539321) (lf 9002893898167406329882) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 22541666230281) (lf 734173610343907344) (lf 9224119724561060380708) (lf 22541666230281)) (node (lf 11342766217) (lf 1080947481506611224) (lf 11342766217) (lf 11342766217)) (node (lf 119310502109321) (lf 1157559254048997388) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930401964) (lf 909804095509250060) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1216014783430656015) (lf 819744752982736926) (lf 9224263840848648126502) (lf 1216014783430656015)) (node (lf 11879702673) (lf 8043555122140730982430) (lf 11879702673) (lf 11879702673)) (node (lf 936862535504150670) (lf 141297579343898) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139105067229371) (lf 882787994900283412) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 100615985504407) (lf 963877534721294388) (lf 9076689904751377694788) (lf 100615985504407)) (node (lf 12416524441) (lf 963864886713696300) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 141303082745906) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490065) (lf 945864778902454292) (lf 3490065) (lf 3490065))) (node (node (lf 52228882915351) (lf 117660831432790) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 954875279242330188) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 6125057697579801018376) (lf 8523604059) (lf 8523604059)) (node (lf 3424585) (lf 7748542320551616135190) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261243017) (lf 89619862323216) (lf 1107975676205875236) (lf 110512261243017)) (node (lf 59926672416811) (lf 9297870667660967264284) (lf 59926672416811) (lf 59926672416811)) (node (lf 129207314800843) (lf 1157536164438687758) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177937) (lf 78068681179150) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187857) (lf 819747502097350696) (lf 129749620244522) (lf 1187857)) (node (lf 64324987412501) (lf 8043681222930297585694) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 1157532867380150308) (lf 14027432137) (lf 14027432137)) (node (lf 114852675792889672658288700) (lf 1098962979258581012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119309428007063) (lf 100066497904694) (lf 9002956972751445442630) (lf 119309428007063)) (node (lf 1126004373065261210) (lf 1135002772065714222) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 1157536168196784198) (lf 5973401625) (lf 5973401625)) (node (lf 3440927) (lf 1126029657402867732) (lf 3440927) (lf 3440927))) (node (node (lf 855771900802154638) (lf 8043483056850111528976) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630403) (lf 1080981566367072342) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 1107960283043086344) (lf 1777873) (lf 1777873)) (node (lf 3424597) (lf 9002749782979330211866) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217707533) (lf 954852741401444376) (lf 9002920925262728740900) (lf 42334217707533)) (node (lf 1062952877965025444) (lf 7527091322972686172188) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082885) (lf 17247387668) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121131061) (lf 693632411296284686) (lf 8121131061) (lf 8121131061))) (node (node (lf 114908697043081) (lf 900814494413422636) (lf 1099008059235991594) (lf 114908697043081)) (node (lf 30239992635415) (lf 8043618178033072422952) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 141298384650278) (lf 64327135158341) (lf 64327135158341)) (node (lf 14093889002893308837950) (lf 882796790993436692) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 102815008792731) (lf 954873083104755784) (lf 9224480056511715786868) (lf 102815008792731)) (node (lf 12685107373) (lf 9297996782744185028662) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 1126029660020228204) (lf 67626206978075) (lf 67626206978075)) (node (lf 3309867) (lf 7453223278585886048278) (lf 3309867) (lf 3309867))) (node (node (lf 99517413531813) (lf 7600977371862391160848) (lf 99517413531813) (lf 99517413531813)) (node (lf 954873085387358340) (lf 1157502079175065608) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 958533) (lf 945832893064839180) (lf 958533) (lf 958533)) (node (lf 3441009) (lf 1125984577425588250) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479093893) (lf 837759151358033948) (lf 891803990382493734) (lf 112710479093893)) (node (lf 11745419407) (lf 9298113862040845713436) (lf 11745419407) (lf 11745419407)) (node (lf 52232104534087) (lf 1157516373765963798) (lf 52232104534087) (lf 52232104534087)) (node (lf 135805995245751) (lf 882783596854001678) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1946361877) (lf 954870335063883822) (lf 945866977925742642) (lf 1946361877)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 141300800765994) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 107756703334420) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069845) (lf 963883583041880142) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341879) (lf 9298077849736501100602) (lf 8523341879) (lf 8523341879)) (node (lf 120410617757850) (lf 74769609424904) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 1125982378402332694) (lf 3350935) (lf 3350935))) (node (node (lf 100067236438178) (lf 7822194189957278826520) (lf 100067236438178) (lf 100067236438178)) (node (lf 40136939708425) (lf 1157507577001721868) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 9076536751577721241612) (lf 8389533805) (lf 8389533805)) (node (lf 3277179) (lf 7748524308352129875994) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 1335435) (lf 3473789) (lf 9002956948562189631514) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 9297969744653746339864) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125765) (lf 1157516373094875148) (lf 119310502125765) (lf 119310502125765)) (node (lf 8389500973) (lf 8707610877302113878028) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 954870333855924252) (lf 1107976775717503014) (lf 7527046280383705464964)) (node (lf 3288719401) (lf 9298140883638609985564) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 909815645481811990) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13872528070710259515480) (lf 7748515294555805351950) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 46732801155093) (lf 95668451344430) (lf 1062964968028782642) (lf 46732801155093)) (node (lf 3825639465) (lf 7822338316140471222316) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 141304022384682) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195149) (lf 134148203626516) (lf 3195149) (lf 3195149))) (node (node (lf 85837127537679366701088780) (lf 981901280086278228) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325103) (lf 963872583295090746) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 945830694041583624) (lf 6241869901) (lf 6241869901)) (node (lf 3506497) (lf 1062931982679687190) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188989886728896521) (lf 810737552788455440) (lf 945846087204552740) (lf 1188989886728896521)) (node (lf 11342749833) (lf 6198817663272125448220) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 141296773791758) (lf 1663051) (lf 1663051)) (node (lf 16108044494) (lf 1125976880844259340) (lf 16108044494) (lf 16108044494))) (node (node (lf 96217938927759) (lf 954852741804097566) (lf 9002956955159259398182) (lf 96217938927759)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 1157554856941944858) (lf 5436465169) (lf 5436465169)) (node (lf 1135045111048913114) (lf 1098960780235292692) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 117658348617879) (lf 837769597188259894) (lf 9002956971651933814852) (lf 117658348617879)) (node (lf 67624193450035) (lf 94566456688684) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116066455) (lf 141304022384690) (lf 135804116066455) (lf 135804116066455)) (node (lf 3473689) (lf 945866977925742612) (lf 3473689) (lf 3473689))) (node (node (lf 86441664234464075638292494) (lf 138549404860536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548465) (lf 1080976068808933452) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 9076545756577952743432) (lf 8523604047) (lf 8523604047)) (node (lf 3244363) (lf 9224317875248083648534) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900812294652559497) (lf 774708756306296856) (lf 8707745998485074772004) (lf 900812294652559497)) (node (lf 59927477723179) (lf 8043555121041219354652) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058124478159274122) (lf 88520752545812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 1062927584632930318) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 954870334661230632) (lf 945863679390810154) (lf 44531361882121)) (node (lf 134702859460773) (lf 9298077834343338311710) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 945846092506480676) (lf 16174948497) (lf 16174948497)) (node (lf 139105067180221) (lf 90163309215764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822190145161576584) (lf 954865386523361338) (lf 9224434995226674561094) (lf 7969822190145161576584)) (node (lf 4094124085) (lf 8043618184630142189620) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 1157560357721391178) (lf 5973286937) (lf 5973286937)) (node (lf 3211559) (lf 6125012669280108625942) (lf 3211559) (lf 3211559))) (node (node (lf 270353) (lf 6641602564839673528336) (lf 270353) (lf 270353)) (node (lf 5167980613) (lf 9298239996915272777818) (lf 5167980613) (lf 5167980613)) (node (lf 140751985574048) (lf 6051171644292049518604) (lf 140751985574048) (lf 140751985574048)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95117487743115) (lf 89620399194136) (lf 9076743930354720194596) (lf 95117487743115)) (node (lf 1433647) (lf 837755300651417628) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 141300532297748) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664330421) (lf 9224065669270903930894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 981879287706239020) (lf 945863679390810162) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 6715425585324827770924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1157536166049300518) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1056881) (lf 1098969576328445972) (lf 1056881) (lf 1056881))) (node (node (lf 102815008776331) (lf 927853684363739212) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091061) (lf 8855355989767643299894) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 630578715964833800) (lf 67626072694859) (lf 67626072694859)) (node (lf 3506477) (lf 747680004871340054) (lf 3506477) (lf 3506477))) (node (node (lf 774711505958748292) (lf 5829873772398985314328) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 179225630408775) (lf 88519813185544) (lf 179225630408775) (lf 179225630408775)) (node (lf 1966248) (lf 6051225687487578062860) (lf 1966248) (lf 1966248)) (node (lf 3252619) (lf 1062934181702942746) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 11074084997) (lf 3383707) (lf 747687701452734500) (lf 11074084997)) (node (lf 101716168335525) (lf 837753102030815256) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 882794047046451212) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 882782497342308364) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 89620667629596) (lf 8707745999584586399782) (lf 1171471)) (node (lf 3288702993) (lf 1134992876461064220) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 1107967980363235350) (lf 14027448519) (lf 14027448519)) (node (lf 2056315) (lf 9002956941965119864846) (lf 2056315) (lf 2056315))) (node (node (lf 30238650343447) (lf 837768497676632116) (lf 1099008059235991602) (lf 30238650343447)) (node (lf 8120639529) (lf 9298077842039919706156) (lf 8120639529) (lf 8120639529)) (node (lf 103366625961301253300994070) (lf 111061479538738) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3244303) (lf 909834881834975252) (lf 3244303) (lf 3244303))) (node (node (lf 103914386186381) (lf 1135023665269669972) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 981886981804605498) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1125974681820758024) (lf 8389369941) (lf 8389369941)) (node (lf 3293509) (lf 7453367393773962166294) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499205) (lf 918823943845543952) (lf 1125990074983727140) (lf 110510650499205)) (node (lf 32438747504683) (lf 6862900449926877265948) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459019851) (lf 693632416597884942) (lf 181425459019851) (lf 181425459019851)) (node (lf 15705161902) (lf 8707754992490189996044) (lf 15705161902) (lf 15705161902))) (node (node (lf 113810124955787) (lf 1080953531370700830) (lf 9076897053841562697766) (lf 113810124955787)) (node (lf 32439284441139) (lf 7600896314765679738910) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 747687708901818404) (lf 7583965257) (lf 7583965257)) (node (lf 9298289549712696230074) (lf 84665214124052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 954863187500105782) (lf 9076861041537218084932) (lf 13745439023113)) (node (lf 67623924883483) (lf 8855274920576303972398) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076770979996205891734) (lf 1157540566109143108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391773) (lf 1126010965704917012) (lf 3391773) (lf 3391773))) (node (node (lf 87421577519247) (lf 6420151563962208682000) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 112158642733132) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 1125974681820938248) (lf 778329) (lf 778329)) (node (lf 3391821) (lf 738675004102967322) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10403045515) (lf 810737553325326360) (lf 7453376408669798318116) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 7600842270470639566876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 141298250317844) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 5682272792713718054926) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 1134999476013858856) (lf 1062958370958917674) (lf 82209907429036952849072136)) (node (lf 134152768102564) (lf 981871588239163422) (lf 134152768102564) (lf 134152768102564)) (node (lf 133605092925651) (lf 1157559255659610148) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153060609606910140) (lf 945846087204503572) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 32437673631771) (lf 981891933633462330) (lf 9002956974950468698186) (lf 32437673631771)) (node (lf 4094074925) (lf 918833288486420532) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 1098993765584617505) (lf 14564384921) (lf 14564384921)) (node (lf 3424553) (lf 7305604289999667413014) (lf 3424553) (lf 3424553))) (node (node (lf 1319057) (lf 7600842263873569800208) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 1135039055949430896) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 693631310173995020) (lf 1990851) (lf 1990851)) (node (lf 3473761) (lf 9224119719063502241818) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112711552835723) (lf 878288799225069596) (lf 9224434976534976888868) (lf 112711552835723)) (node (lf 34637770743823) (lf 7896125283639350624284) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886822541) (lf 141301337702420) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513849524) (lf 7748371179367729233934) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 679957) (lf 810743601377476654) (lf 1126007667169984562) (lf 679957)) (node (lf 135802505322663) (lf 7600869300864496861228) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 1157560355305472038) (lf 134704470319301) (lf 134704470319301)) (node (lf 3252619) (lf 107756703268884) (lf 3252619) (lf 3252619))) (node (node (lf 981871590655615114) (lf 981896879892283468) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564735) (lf 963870384271835190) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 9076428662987640897544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277107) (lf 8707610882799672016918) (lf 3277107) (lf 3277107))) (node (node (lf 30239724216359) (lf 702645113209454616) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583378350274) (lf 909815644542287880) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1941739) (lf 6125057699778824273932) (lf 1941739) (lf 1941739)) (node (lf 3449251) (lf 7453367395972985421850) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 13221798021) (lf 3539327) (lf 8707610890496253411364) (lf 13221798021)) (node (lf 11879653543) (lf 918817895323631640) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1157536164304470028) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399416012) (lf 1125976880844193804) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 43433863667727) (lf 774708756708950046) (lf 7453376409769309945894) (lf 43433863667727)) (node (lf 7583703057) (lf 6862963501421172195358) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1157516374034399258) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827243499579) (lf 747680004065902612) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 5838725143) (lf 954862087988478004) (lf 7748524331441874059332) (lf 5838725143)) (node (lf 12416639129) (lf 927836089694666796) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 115457378631730) (lf 135804250415315) (lf 135804250415315)) (node (lf 3408145) (lf 1107993268392067092) (lf 3408145) (lf 3408145))) (node (node (lf 103364831715468) (lf 117658683899990) (lf 103364831715468) (lf 103364831715468)) (node (lf 466993) (lf 1135017065716875336) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 693629112224530440) (lf 8389369885) (lf 8389369885)) (node (lf 3260743) (lf 9076680872263355498518) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92919001391241) (lf 963859940119330832) (lf 945846087204618276) (lf 92919001391241)) (node (lf 163831125229611) (lf 8043492070646436053020) (lf 163831125229611) (lf 163831125229611)) (node (lf 129207314784459) (lf 88520215838734) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200477232) (lf 9076897039547911536652) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 927828394321764490) (lf 774711505823563816) (lf 108856349179946) (lf 927828394321764490)) (node (lf 64325524299827) (lf 837756400163045406) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448521) (lf 90170758414372) (lf 14027448521) (lf 14027448521)) (node (lf 68727329366109) (lf 909811792090447892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 1080963977066709046) (lf 9002920943954426413126) (lf 84628054252200188107194376)) (node (lf 138001528610971) (lf 9298077843139431333934) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401685) (lf 1157560357318737988) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 1126015363751493652) (lf 3522845) (lf 3522845))) (node (node (lf 720663361889681550) (lf 6420169578360718196752) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 2105505) (lf 1080980467258097748) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 945830694041829384) (lf 761937) (lf 761937)) (node (lf 3359055) (lf 7453223280784909303834) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155085) (lf 900809545872900120) (lf 9076689887159191650340) (lf 1155085)) (node (lf 130304812884133) (lf 7527082315773431414812) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 3355713556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727597867093) (lf 9076473702282449567758) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 878300894926897196) (lf 1126010965704917034) (lf 114908697059469)) (node (lf 31339772796967) (lf 1134993975972691998) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970819895490) (lf 91270269976614) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 14093889002893577470014) (lf 1125990074983677972) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 50031738724379) (lf 102265521160250) (lf 9003074072938827055186) (lf 50031738724379)) (node (lf 8389107757) (lf 1080962875072053300) (lf 8389107757) (lf 8389107757)) (node (lf 977398781112287384) (lf 1157562557281550418) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195179) (lf 9224065673668950442006) (lf 3195179) (lf 3195179))) (node (node (lf 29140078370853) (lf 8043618164838932889616) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965122) (lf 141304022384673) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 958573) (lf 76969169551372) (lf 958573) (lf 958573)) (node (lf 3285391) (lf 909811792090578970) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112710479126669) (lf 878297595318222876) (lf 91262820892710) (lf 112710479126669)) (node (lf 11879702671) (lf 918820094346887196) (lf 11879702671) (lf 11879702671)) (node (lf 1062962225558880396) (lf 141303619682324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69827109511223) (lf 78068681359374) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 417819) (lf 918829992434565166) (lf 1098987168514752562) (lf 417819)) (node (lf 1107989974287310998) (lf 8855247897879028072492) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134154915848402) (lf 141300398063658) (lf 134154915848402) (lf 134154915848402)) (node (lf 3482023) (lf 129749620178964) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 112161125810252) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 1135007170112225334) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 693629111150739464) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359035) (lf 891795194289405974) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 8043492068447412797464) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1157562552315494408) (lf 1646665) (lf 1646665)) (node (lf 1925323) (lf 7453223273088327909388) (lf 1925323) (lf 1925323)) (node (lf 3187075) (lf 9076680874462378754074) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 40133852274697) (lf 756694357259911184) (lf 90163309264932) (lf 40133852274697)) (node (lf 97318121808009) (lf 1080947481909264408) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490495625) (lf 1157560353560641548) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399170220) (lf 945832893065084940) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1216014783430770703) (lf 837759151492251678) (lf 7748542329347709157414) (lf 1216014783430770703)) (node (lf 16174686383) (lf 774706005782396958) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 882790198017556506) (lf 1712209) (lf 1712209)) (node (lf 139105067163867) (lf 891795194289242132) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 118208171548823) (lf 981883685752750132) (lf 7748542345840383574084) (lf 118208171548823)) (node (lf 833265998702641304) (lf 8855419034664868462636) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415255) (lf 134151224066098) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522833) (lf 1062958370958917652) (lf 3522833) (lf 3522833))) (node (node (lf 52228882915343) (lf 1135026963804553306) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 9298113888429124780108) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 738665109035188232) (lf 6376087583) (lf 6376087583)) (node (lf 3457353) (lf 9002920917566147346454) (lf 3457353) (lf 3457353)))) (node (node (node (lf 756688309946753156) (lf 89619862372368) (lf 1125990074983792676) (lf 756688309946753156)) (node (lf 33538124898341) (lf 711654511487467548) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478226456770) (lf 945844441963970574) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974481) (lf 882783596853755918) (lf 1974481) (lf 1974481))) (node (node (lf 9346855575561) (lf 837761900606865448) (lf 134148203626538) (lf 9346855575561)) (node (lf 64324987297813) (lf 7600977379558972555294) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 891802896977936420) (lf 16174948557) (lf 16174948557)) (node (lf 114852675792889672121417788) (lf 1107970178647539732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119309428007049) (lf 107214598553654) (lf 9076743949046417866822) (lf 119309428007049)) (node (lf 1126004373065261210) (lf 7527091336166825705524) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 1157554859894734918) (lf 5973385289) (lf 5973385289)) (node (lf 3473695) (lf 1108019656671526932) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 702640715162943504) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 1080981566769725526) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 1125974681821003784) (lf 2105561) (lf 2105561)) (node (lf 3359063) (lf 9076536759274302636058) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217805837) (lf 954870333587488792) (lf 9076707901557701165092) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 819740902544556060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 107756703195156) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528305913909) (lf 7305604285601620901902) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6493974569610265067656) (lf 918828892922937388) (lf 1126029657402867754) (lf 6493974569610265067656)) (node (lf 65424633258023) (lf 1080956278002286632) (lf 65424633258023) (lf 65424633258023)) (node (lf 46734814781461) (lf 882796797234806822) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105473) (lf 891803990382395412) (lf 2105473) (lf 2105473))) (node (node (lf 120407194837147) (lf 963880282359513160) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 837769594705231926) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 1157562559026380908) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326251) (lf 7748371183765775745046) (lf 3326251) (lf 3326251))) (node (node (lf 95119098552453) (lf 918813497277120528) (lf 95119098552453) (lf 95119098552453)) (node (lf 954875284410613892) (lf 74775447896072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 958501) (lf 1062926485121302540) (lf 958501) (lf 958501)) (node (lf 3457393) (lf 882790193923768346) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112711552835717) (lf 900809546141335580) (lf 909818389160411174) (lf 112711552835717)) (node (lf 12819226767) (lf 954848891365916700) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 88520752709654) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577872086) (lf 891790796242960398) (lf 16577872086) (lf 16577872086))) (node (node (lf 3556974613) (lf 963865988708352046) (lf 1062960569982206002) (lf 3556974613)) (node (lf 3825655861) (lf 819749698637578284) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 115459526115370) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 108856349179924) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 981897979403911246) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 918836587021303866) (lf 4228243487) (lf 4228243487)) (node (lf 137453652033690) (lf 74770146295816) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375425) (lf 882787994900512790) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 9297933715856727310360) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 1157509776025010188) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194637) (lf 9224110704167666089996) (lf 7584194637) (lf 7584194637)) (node (lf 3375485) (lf 9076689881661633511450) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p36822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c1db83b524e149ce3758b73052a2dd418786e91656185c30c85fb0dbe170c1db83b50fda1fc437a86f70fba1d4431c820b0966006c4e9927180f2039a8ffc6570a82163c34684e723fe1faa3c7c7c70f1d2d7e37586e9165618645ba8b77127a24fc1d883ab074649942ea865123c62d1432c926716bd499632585d4a4c71bec3954b2b87562cac1d885c90dd246349314b2b96ea1ba45bb8655165607542fd86eb16e61ba45bb86df00ae096457f829106ae093c3b187650de61bdc3ed88070d8216dc31c4b2ba4ca17cc2e485fb0dd62dcc3748b770dbe170c1db83ab032e297c2cb83590d82200437987db165619a46958c4f0c3e2dac0ee84ab15b649be14a8638a4cb17245ba86e916ee2d14335865924ca2caa936c1dd0bcd2d7e19d8b5ea4d7055c934c6951959499e6b18d0506563482932c0570bf62dd43758b730dd22ddc36f85bf24c6075412c8aff0c3e0a441ab824f08de1d9427d86f716da201c32b858f0d81498e5ba86e916ee0ec41d582d3168a498632c8ced999e33b463b4ca99a06306c1208cca96570eac1db819714be307463b8179165632a292fc3b70756065a621c19714bd2cae49e893f076e0ec41d58c77032e297c595800b1886333c1698b4519db0ae46904c438b7e0edc1d89193001e2db40a4810514152cae60e893d0b860edc1da83ab1656013c071925f03f6274c108805904b62bfa595cced076a0e8c0278d0518860a041368b2aa4bf310c2e183b7076a2fd407280bf13a546ae32891aaa4bb013c0ba525b8dd61ba42f78616a4b306bc0b752578096002a3fbd243194d1d1601387450dff1fdc37f51ab8dd21a9c2bb8b428e9b1d348d583e8a4ab0cac68e52538a460fd2928c04f0015488669f847f1881059e1c481670375292e90e92209487290c1a683491495290e521835714d11666372853b0b3216ea927c53b0dca0c141bc8679240d4936902878287eb0ef41fa522f897a48ba925d2030319492625b800b242e0eec2125247874606ea922c1610015490e0258086a483072c0c952018b764804274523f8dc2161434b923b8b7648ec36c523d8b76471c91dd1f90f9148e61e0852aa46f1bcc3b882c2a40f0e649038782901b203440787fea46b072c1af8385077148261c59208a44b48942be515f875a0e748af49f1812a024c4f852338c921752918c29904c148be1e78424a45b105c2e351bb8aa213da609c26d2375101e1dd84b7080e171c218855107bd303e6078c13077148ae32682f6989f0f3c2394c4d989e31341dc5229886212724fac9f50122280a913c7810731101e25b84070b8d489626984d50ca21602911c43108e948860fe822ca43f0eec1ee51fba3f60e6290ec1d103a608b290dc3bb07bd48663238680880f101c24e5217877a002a90ac49d0bee18a2909c2dd1dd148460258082a41f193433f520d8dc21b94511520b8df61f52904c1f705e5481e34592058dea1fb2901c5bb0e5e200c3e552018f9647fe40187ba8fa31be43e885baa3fb415c28290668ecf164c305824f08b61d9c3d9c7d30f6547ee3bf91f9901e20328fbc4310af941a6834856920c147d665e8cbb077147ce19690b4a3e317c430e51ef8be2186a8f6c2a106c60774600cc0318020ee28f5c2a106c6077412d4cd399a633541dc51e9839a474c2df83b8a3cf06343b9c2c30e621fbc3b951e58c9a17528f1c1dd06c60b2a0a0c1cd028147862f885d4a3bf1be43c351dda17a175c85f51db99ea33cc1dc4cd98bae420a66bccd719b20ee28ecc3850671475e83985d720dd475677b85d71df1314e6298c550771461e21591870469051e0e68555028d474e0e681468e1b10ac38687f90f4947461dd85d4a39f1c3c3ca47e7a2ca1e92387c7e70e1d1b7637085a30db91dde4078776a39b17d42ea51cb8852115a377c70f0dde1d240f843ef877a0fba8e4c6e10b4e1b728e3c6e10db94716401872ea3870e643ef87e10f091fee3f387fa8f7f203c3df51c1901e1eda8dfd187085946f63ab8232a3771bb48da51b98b86002c008800d08f146de1da83ab002e005413251a5a34a0f9a3ccc7c70f3146d613682368ebf01248b146f18de21d7a8d9c42f2363461c11b517fa2fe0f9a8d7c6f10e9946b63a683eb23571bc43cd51a98ff21c328d3c6eb0bca179c1fb81ff07ce07c48d2c7990f8e1d2a8b5d16b07cd468e2fa91a18dd6189a3d3c7e70f4d467e2ef85dd1979467627b8b6ca32b1bac3749194a33732d42ed8d02a3331bac37483b50756013400a84650c2e09740455197881217928cac4630c2d35866b084dd1a6d458e00a800a9687458c64e80eb18b92d060838c76967f1bac3748b3f168218045a151938b7e005c27d519185ba32428c7c6e907620eac8c6c2c90cd51c163fb87048edf1f5c3b7518b81a6012405c51898f5610ba8c3c75d0f571f1c3d551858bae34128c1c42f23030fac8bfd1750f491e363fb878ca2fb148433f4d2b8dd617923a3c5d91a551bb63ab86ed0e8e07c28bdc3ab07460ce2032c24b08a605e403251798092002a8bbc6eb076a0ec42ec85db197a17942f3841f045945d63fc87928eb31f9c3ac5173a2d208da8b8c24908a62c228b7c52309b12f1e302860b178d45b66a985d71a9945ae1fb85e4a2d307d48b3c75722cb1fe43a3516381da03dc6255161876a0e8c8afc1d30501) (ReplayFast.packedGroup 6 0x39402481a714ee022c2cb835903ba2d3c1858761020649e23b0c1c323cd069e2e183b5076e039404791b900ae075492d86e917621bac5d586df0b7e0ec41d5807516220a44301835717a62fcc12787610eca1bf437b8739100e052463981930d82285c097814b0b5a322c0d381af15910b068dc8013076e0eac05e82c103ba023404383278096064a160c5bf076e0ec45a7927903472ebc18586e917620d4c3758bab052e071c8dc801303aa1b7c1db83ab0a92068c0818a7703264a1c379877110020b041938b7f87321e0c37a87ed0d190c9e3748bb10dbe4914564815d02be2dfc5d283270b121af2922c97912ee0dd49228b7ea50f2ebc18592838dbe0b0e3f5868c83472ebc2a4830b0dd22ec41a986eb175612cc14b81c72372015c0ea86df076e0e8c16187710de61c5c3918781019a04cc1cc808f0216068c0de8ac8a4ff170c1db83b50076039a8dcc3b7075649f48dc819714ed49f637585e6a4f3052450b51b9a3722d3c92d86e917621bac5d585c3076e0ed40ee81e1044e2c440738adb13bd49d637592718426179a8dcd25b175e1ba45d886eb07620e8c159865924e235643358d1d0c8e179c6ad8213237233aa938c6e917621bac2fe8baaa3730bd416f8432968b1ba43758b450c3d467637586e90cd6172430b4b758e5e200c3914b738dee1f7a5b7c3b107562db632982d296d715249394b45876a0eac12d4b2b876a0eac59581e3001a0992595c3b50756002c57f81dd0086019c1304aff876a0eac12e4adb82ee08e43018059011a306a52fc6eb0bce00f42f2493f8fe21e7e3f0879e8eab004c005465583aa0b4a319c6fb0ea910ce695865516ea1bac5b986e916ee24fc2198b6b0c0218cc5b686571ab2282c1e58d3094171ba41d883ab0ce20f7c00b82c88c67282c1e186eb16e610cc5b584ab0dd22ddc300859316ea1b7c1d883ab0c66015c22d87af0f621bcc37b87db100e18e41ca8291052a1b0457f8adb0ca619645a289d383ba0b4a319c43316d618cc00d85c3076e0ed40738b2b13a5282e319801b0b7e170c21286eb16e61ba45bb843316d6180432a83b7076231cc0a484f5141604bc6458523025510ce52f8655233a356421986550dd216fc5b686690c8e192c6ad8d4d237234c42048d3f0a52140c5b751b989be31ca219c65514be46746ac8633003624f449f85c30b7e0edc1d883cf245e11c4639814909ea282c325812f0baa322c2199252a33b2dd43748b770b7e194c32b8b6d15530f3c27d4a5f8c66006c32a86eb16e61ba45bb85c30b7e180c9438aff24e2274c8ce847900ae020452f91b916da49d49418aa8a4eb18cc00d8b750b7e0edc1d8854924e92aa63748b7706b2165c3758b7309660a5c0e38b750dbe0edc55451b98dd22ddc1ac85970dd62dcc2598297038e2dd436f83b70cae1504554c68d0fd61fb437986f50e5e1c643e6818b019a16ec0a5819f011e491c554519d8dd62dcc3748b770c062bfc943863300362dd436f85bf076e0ec41d583c3079e2db432b85410b1e1a343f586f30f7613a40a48a0b020a49e2595c6eb16e61ba45bb86010caa306c02d925f14bd1d3e029800a8c6719545ba86eb16e61ba45bb893d127e170c31986030c022bfc5b59287165649f42388479009a015c03c808113a6297c0e382970b2e0d643a787170de61cbc0c5818d233a152450591b924fd4a1e5ba85bf076e0ec4188928924e94a06037800a96572dd45b685410dd22ddc32b86eb16e618cc3008b6b0c062bfc32a86df076a0eac34687ed0dea1c64595927117ea274c14b86710e9e49b6936826496572dd45b685410dd22ddc32b86df0d1a1fb437a87190dd62dcc319860116d6180c57f86550b864a043a7841f08f11d3e02b807913a6071c59546338caa2dd43758b730dd22ddc36f8bf3250218cc3ee86f50fda4a243a78b6d0cae1504346474f96ea19545f99289083e1bac5b992810c661f7437a874f1a624a1c2a48a0b007a2b6c2f0820a8f1b1e343c85289861e0c4456d803d14154a1e32a8bf3083e1bac5b992810c661f7437a87ed16ea1b7c2df92858d1a4a0e32984fa8c671bac5b986df0c654a0614a829715b600ec4e9527f8b7e0edc1d88148a4fb19543758b730dd22ddc1e78b6b0c02107c5f9519d829619545ba86eb16e61ba45bb86df0b8616fc1db83ab09f6064c3298a5f0d1a49cc0bc87ed0c06180437a8aff16d61c6423c807913a62d8614b8b2b8966034232acb2b16ea1bac37485bf0c2e19548ce85410a8a2db45b083cf09e949ee14b84b30c7149de1a986c0a33b195437586e91656185c30c83b70756467493b927994be02040cb52778bf62dd43758b730dd22ddc36f85bf076e0ec42cb83590d8249cc4008397061e0c443798adb14161f6c0a48639007a12bc5b0519d96ea1ba45bb85bf0ca6195c8ce527386b2165c34686c118871fac5afc8031001195637586e91656185c30c85fb16ea2dcc5bb86df076e0eac5af8adb061e0a5432a92730d1a1fac3f686f30dea20043ee86390b6e12cc36089d306b201e46215273a4e6075437586e91656185c5ba85bf0a7615042a28b6f16da2d8426783cf231e13ea939c6550dd62dcc5af8adb052a2dd418785fb0dbe16fc1db83b124e61a342dc85490c72282c3ee81490dea006c3a7820a8cab1ba45ba865516ed49d60a48a0aa4e3)) (q (ReplayFast.packedGroup 6 0x1bac2df83b7076204140b341698dd6170c1da83b7064e039c4f085bf07622f7400f81678292287a061c6eb0b860ed41db832701ce278405686f30e5e1ba45e783590b2e070c06183cf0346016c0c5814b1685030e93a86eb0b860ed41db832701ce278405686f310021ba45e78597179a1b7c2df84250bce030c02c805b164a0b040ee847916ae17ec93b40c38b7e0edc1d88bfd029213d427d85231a6e04aa056c6e90dd62f3c1ac81c3064e2f3436f85c30b7e0edc1da87230fd6030c5ab80ad143e152418881350266006c08280e7176e278400e801f15be2e540b381d503ba2c9402c9285051e0f0c1e781a3095a1d9a0b3c6df07620eac0b340ad8b7e0edc1d88145064e1bac2e183b7076a02b44f080e7006e00e42f640ad8dd62f349418bbf01862d5c95380ad061e05a456f40ad8dd6030c5ab9283177e1e040e186e90dd62f3c1ac86df0fd62f3429d92a707321f2c2df83b707620eac0a48169015a003c0b3c2d30ca61a32056c3b7076216fc0a480bd0dd6268c4d2804300161bac5e6853b0dd22f3c2cb81c3064e1b7c2e180ad15aa16941bf85bb167612b425382c117664a64058843508161272056c6eb076e0474219837106f22e4459d80ad02cd05a61db83b10b7e052400d86eb179a14ec3e587170dd22f3c2cb81c31346269436f803d00622e5425885bb0b32033c2d28bc9011e2b54923816900154a0e37587810dd22f3c1ac81c3179a1b7c08f812115aa10cc182837b07321bac0618b570b7e0edc1d8814925064a9c4f080370bd94a9e19386eb05260a3c56f91eb16494a0e3758039007a27841498ade81871e0439d87230dd21bac5e7835903860c9c5e686df0b860edc1da830b13be287c94185af0a7615145df8b952536047c0908ad508660dec1cc81ad011e038c4f080c30dd616fc1d883930526030456f81ad007a2b5408f91d281871bac5e692830a8a2e5429d8bbf0b5e1c8c4ef8a1f06161e0439d86e9179e0d640e183270dbe2ff408f812115aa10cc1bd8399035a0a4c0618adf007a2f72941c6eb179a0c2c3748bcf0cb24a0a934c6df0d19277e18581c30a92040c09943278dd21bac5e78bcd00ae0c9c50f81c50a920c449538b5724d24ab41db83ab03261bac4ef89a3134a495a948d257076e0eac0c952698dd60c9c50f929115aa4a9c5ab89df134626941db83ab0016012402592a90206312c0cd8c268ea305449344207840e1c9c3f08750a48b071492252b38a420bda953d2a707620eac93a82c8a5631ba4277864b0cd11e0e1cc81350f061c963f7872493bf1bac1938a1f07620eac009801513be4abe16481a693bf1ba43758bcf179a16fc1d883ab13bd4a468c886eb13461ba45e789a5179a0ec41d5800b002600541648b570cb2069c6764d41a5223502956ca8b0b2e040c9458b7502654aae3c18398a3230edc0249190a54f1bac4d189a5254e4a8c00542c38de60b0a954c19315154a9e37583b50762004c006822d0bcd277e27d82d3176e277c5ab52a380962d0a950c4150bc91c36386809ca49b49341cc52158dd6170c90a862ca53f071409b80d10e731c943f78718864f4a7494d810b00ae1bac4d189a5076e0eac1d1800b0092012c0268327248e2a2c56a929f254610cc0908bbf0b4a4a8437486eb179e0d642cb81c30dbe0eac1d1818b0e5a1cd437e86f90e7220240d486bd06ea1a3c952c33f17214a8e37486eb179e0d642cb81c30dbe0dec951818b0e5a1cd437e86f90e7220240d486bd0b3e1a3c2c08bc8a5471bac1d583a325411dd64078774a543053c19c8b90a53f1bac3748bcf179a0ec41d586530cb20b345ab529d8b7e0edc1d8800d02910c9e1db83ab064d4a6e1db83b10b7e0512901d20303154a6637585c3076e0ed41d584730872014402984351792038c0ca9247176627845458ad501260544618529786221a2409b92958fe64a4e3e98728a5232fd41fe8d34a51f0144005528d8dd609f4314528b86b2063293bc65924ed4a2637586e90cd2172430c52878dd61ba430c52799ab21f2238dc7250fde1f3237bc6f70e351f1637d87c49ab3203c39c465b8dd235645e8865b1775491609b8b750319479e10881e8a373322c68e83b107460bdc6ad82e10865464602592469a6f0ec41d182f305ea191c665c5270cfd2d3e37485d10cd5019e033800a94ef1bac3748a77169e2f3a0f4c1d103d12f4e69b844d1a8d2ebe511867914352eae3748bd10cf22f125d2c5bb0d1a48143e64b4f8c0a2ca253bc6eb14ed2d061889272962334948c88cee95931bac2f64a778c02182c5924a178dd6170c2df84250bc9277e32c8b4083471bac5d586e9176217f492d8d1d0346332c4bc8b4f057231ca4bcc3b107560b22403c41f07b51dc6375821d0bcd1d8e37d871e8ec319640818c7685830ed40d1925b0dd22ec43758bab0756099458886031951093e0ff927c834749f437581a30bc9069e37485bf0cd619c432584f4834746e402b81d50dd22ec43758bab034e006c01d89df038e0a5c25980d10e2e1bcc3b181a3169e0774588860306ae093a0d1c1a7007a285c01d89df175e1ba45d886590345069e8dc801312f225dc5d786e917620edc1d581a70cb22d3c0ee82c124ae064a160c5c3076e0ed4046808b009203920d3d1b90026015c0ea8baf0dd22ec42e185bf076e0ed41d882c113be) (q (ReplayFast.packedGroup 6 0x17c435640ad864e1bac2e183b7076a0ec41d583a3015a042c0b380e723d2278450f80c30346016c5ee812f17f105a630f8a771835030e3758bcd076a0e8c1d583b1015a042c0b391e9143e170c1db832701ce278406186e9179e05a428486570cb22edc5ab8c4f172a2b2400f8bdd00b2274c59245098b860c9c06184750bf61bac5e683b507460eac1d880ad0216059c8f48a1f062215243748bcf0dbe49ca0b4c5c3064e030c23984750bf61bac5e683b507460eac1d880ad0216059c8f48a1f062215241db80e713c21ba45e783590b2e070c36f85bf0ca64ac436088010de61f2c3f586890ce614b45df85070a1230645f880c70b75059e06186e90dd62f3c1938bcd0dbe170c5b68a1f0a920c44397865302ce0b0423a85fb24e5059e0e186e90dd62f3c2cb83590036059c5db81690dea062c19383b50756017c5928261064e1bac0e186e9179e165c1ac801b02ce2edc0b486f50316017c592844916da287c5e685490622139c0818b570e5e194c056810b13461b7c1d883a30bf62d1436081dd10021bcc3f586890ce60bdc21981fb05c20b9466e472f8dd21bac5e7859706b2006c0b38bb702d22db450f8bcd0a920c44273810316ae0ec41d582cc8deb1bac00d8167176e2db450f86e9179e165c1ac8169179a152418884e702062d5c1d883ab0dea194c16646f58e5e1bcc3f586eb16da287c5e68549062249a22cccca308a62ffa273c1c30b3105a606180ad02161bac2df83b707620e8c0a581b915aa053c0a88b91179216043528ade82cf030c056810b0dd21bac5e783590b2e2f3436f85bf076e0ec41d186570a82059c0a581b915aa05445e485810afa1a3c26486bd100a1bd43de84e7020a2aa20b3c6eb179a1ba45e780ad02160d642cb85bf076e0ec45b740c3815a042c37486eb179e0d642cb8bcd0b7e0edc1d880c30296059c00d8169176e2dbe55489a58a82070c18881050b3304dc5ba818882d3059c06186eb02d22f242ba80530b7e13d437589a3134a004400542c3812631020b3c6eb0586059c5db42c38dd62f341da83a307560ec4056810b23d2287c18885490dd22f3c36f8657058616620b3c6eb0186014c4d189a500161bac1da83a307560ec4056810b23d2287c2e183b7064e039c4f080c302d22f242ba8b6f172a2b2400f8bdd00b2016c59282c103be059c5f285e117d92dbe2df83d309e905a62ac80c300a605dc0b981690cf92cee12d86188cfb0eac1d1833a8ccb0c141bc839888ab19942ea41698ab202b408586e90dd616fc1db83b1074617e4353864d0ca20bdc2968433177e044c55440c3815a042c37586e9076e0ec41d181b915aa030c5e4815116da287c087843302d232b42fc922b0d4d05a637486eb179e0eac1d1868f0d2a4a92061c0ad02161bac2df83b707622aa422a86eb074602b408583b703722b5437485bf0222043c5df843301862cec5db84cd0afe14b42fc867d0d51030e375845502d2030c5db8b3b820a312a22ac6eb074602b408583b703722b541d5819d029e2e4459d8bb716da287c08284550d1e0cfa5b6c0ad02164a6a59dc6eb074602b408583b703722b540a78b9102d216fc1d88adf81862aa60a28a1e81871bac1d180ad02160edc0dc8ad5134626942df8111021e2efc21984cd018614b23b3c3590b2e1af437ccc430d11115637486eb179e0d642cb81c3064e2f3436f85c3076e0ed432b85410d7a200440288090de61bd437c87230f961ef439a85bb09d24a2c22a82c108622ecc25384a313c22e54073927f0072006c56f8a1f061e04da0b3c6eb00220f441ea8b95176e059c3b347bb87560ed412d86eb0dd2068c30f8a77195105a61d583a30bf20cfa061c67d0ba902b637486eb179e0d642cb8bcd0dbe0ec41d580ad0de6200406181690bf649dc3608b6d16ad05a606183270dd60ed41d883ab0746099459281690f7630041218c0a8f7705a4375832707560ed40618265164a09241258cb482d31bac06180ad0de620043748bcf06b2165c5e686df24ee1b045b78b568187030c92d86eb0dd22f3c5e68359015a1bcc40085970dbe030c2fd86c10cae2edc32981690b7e2aa2061c1690186003c05686f30f761ba43758bcf0b2e0c9c4d18bcd0b860ed41d58b3b08f20f0c1e78bb70cae15042748105143e00f413081e69677068c59d81a3064e0ed41d58c1b04c229da59dc3270dd60ed41d5805f04c22c923c0c5fb0b860ed41d5805304c211d453b81a282d3030c1138ac8818702b4379872f0dd21bac5e7859703860c9c5e685c3076e0ed407389e10f02194c32c8b5702d24a2c02c8b2503ba2b2437580ad0de616640618bb682d31bac2cc8bb70b860ed41db832701ce27843d786e9179e165c2df83b102d2052427d8a1f07860f3c0d1805b095a2cec22d47818dd602b43798599176e200439786e9179e0d642cb86df0d8217ec3c080c302d12cee53b8bdd03ba007456f41698dd60edc1d885bf0292287c0818b570b860ed419380e713c22e54564816903ba016459247818dd6170c1da83b7064e039c4f086e9179e165c0e1928b00b60b0423c83cf172a1d9e37585c3076a0edc19380e713c216fc1d8814917c2007c50f45998dd6170c1da83b7064e039c4f088010f761cbc3748bcf06b2165c0e18bcd0dbe195c2a086c10bf6059c94584e900b60f0c23c82c082cf) (ReplayFast.packedGroup 6 0xc4432986df0d1a1fcc3e98729038a030c08581351a561fb43f787cd0fd6200c3d789ad0b860ed41d583c325620a441ef83cf1762157c0cb80e7151e27944ef801d00b62d6457091eb02d1157e05684ab0dd226ac4d686df076e0eac02b925703262a3c2ca85bb08ae109c2be8bcb0abe158c65243df8dd226b469582910dbe194c1db83b10b7e05245128bd10186042c39a83ab17760f7c0828a8f032e01b42b0429187a20f4c50540c39a561ba45e88653076e0ec42df8149144a0c4436f85490d1a1fb43f787dd0ce2102493e80c307da2ed405684a5034e1ba436f83b107560b240ee8b29052218da061c6e9076e0ec42df814901862892338cd2b0dd20edc1d885bf029228942e18425256216fc29580c3818618e6323867e81871ba41d883a3018514262c391ca88770c3c1888ae1007a2892061c2f701850b06325918e81871d445bb40558876030c02a83bd0dd61ba42e183b7076a0eac0cb82c10ce2068c30f81690dea038c07381af0c72142400546398dea004401586390df3148c09346718ac21be20b4c6eb0dd205a40d145618dd20ec41d5850900160f5400b82c90ce114261d883ab03a20b245a742c188760eac1db81970ac21424160843307620e8c37c82f70c8e1ba433483cf1a5514261db83b10b7e05141d581970dd61ba42e183b50346187c53b8c731916306c28486390f02039c5f9812f13651e061de801108160f6a31cca771a9a31cc2df84f51a62137c53f805f1635158621d80c300aa1bac37483b707464ac437c81a30c3e29dc60d8d31089e35142ba816f0ac206f2160c43b05aa486416092b10df2068c53b86e90dd618e437cc5c308e611e42f992868c73187c8dc42c185aa48641db83b10b7e05141d581970876194c056852d0df21d443c086030c722a341608a808f032c9c58e82c18cf20b0231cc2d5243216fc296865308760eac1db81970762051437c8751038a030c0a583bd0dd61ba436f86390e5e2f0c08281131772322c27a861f079e0fca3a8c6e917560b045e246398dbe18e237cc0ad0dd21b7c50089ef1446289450d8baf06ae165c18286030a761be4360443b80aa0ef41da83ab04b6074421d4735838a0c442a48133252a1a32397c59706b21b040c486fd90121bee3e987348c730c445b544558c8e175221dc00b064f078c00b81a68583044c64840c3a2f6030a0b3c167151229ac0ad8a3e82cf274c55d8151171d030e1d583b7032a01541de86e90b860ed40b3843b0b0215fc061864b12ae0b04335800b001e078c19380e70de510ee0b383ab076e065402a83bd0dd2170c1da86490d5217342fc85f10cd215f423a8261099a1bcc1f9800b005e039a193c5c3086e4a1c958847885830eac1da825b015a1ba45c98b050c061eec6548437250d059e0b386e90c921aaa0b3c3ab076e06541de85c3076a0e8c19380c3171e255c21d80e3248e276455d815117fe30c402c805b017e024c048872f05822f8c5c1878104c2096c3068281001e479c24a845502cd10ee0618b8f07560edc0ca832700aa16fc1d883a3087632b42b08ca30ace329421a8145037231ec5078abb021e044421992b3170d15861de86e90b86125c22084470b9217cc1f8866909070f3c23c443b811e1ba45c983590b2e2e3c32983e1015a1b7c1db83a302a22aec0dc84350876355c35e85690ac21ffc6a486fd092e1edc5c184a5090510ee2b58c1902f231ba21ac3bd0c9645ba061c43b01860cb41978cf4864f1ba45478a8914d61a5421d80c39a0e0ca469340558ca60edc1da83ab064e065402a8051086a09844e683ab07460ce402886fb0186023c37480af01621e0431c8a8f147e2a24535869502b632b2061c6e901851bee37485810afa17c432886a88c730eac1d183390bf61ba437d80c30c711bee0e186e90dbe2e4c5c78abb0b2e0d64360859f06fe054440581ab0ccb1bec3a1463993a610ee64c8cad0656327221ac05500a2023c1d583b7064e06540008653077a1bac37485c3074610d42e48669087617ec30f85f108e6313c2c0833f25620fc41f980a5015e02c43c086390e5e199460b8c0b17fe30641178569171d199637486df0b7e0edc1d88665029201644f189e513b626cc2a28b408e5f1ba45948a9f16461d445824665838602b414586e90dbe16fc1db83b1003601040a2812108661cbc2598059019e2ca4593871d06b2477c332472f8dd21b7c4f189e513b60c142a29272887701441de85c3076e0ed423a81a30de629dc07380a51a8a306c1f8844f081634c221ac05107560edc0ca85c3250e11d437980a5234101561d583b7064e06542e183b501c6268c02a86f3086a10ec8d046f38dd61ba40d1861f14ee1cba31cc0ad0dd21b7c54789bf149a290c25982970c06287c40086f30fb618e250fc6e9151e1b7c36086bb0b121a3c2c08a8893c3470c31c49d382ae053c56949cd877a1bac2f383f10812170c23989cd03ba069a4e6c3b507562d1413249a3864e0eac1da80550dd61ba413085f30c2e10d48d0478194a61ba459e8b3924d62cca193c6eb0dd2170c1db83b507561e0402780e3032e0c9c0d1872f233a187c8f585e68e5f0ed41d58c1b04c21bd628489bf00be2732284c05b00ba2932193c0530b8600043758167189e17920b3c5c308e60ef420483dc815b1bac1db83ab064e02b40cb8a8a8187)))) (q (q (ReplayFast.packedGroup 6 0x198c2ea49a38dce49ba403c2a301c508c616f832b03ea459c1184801898e0aac07247ed86da1b3a3efc4b524511f7625e85c68c6f1b9c31b47c5898a038a3ddc6670d99065e0e581968f6f0a8c13046bf86b21afa3a8cd590e411d3600888068e87153425b85c68e5317bc317471f878a12a422d471d8b7649e40d6471b83860d2c0ab81888e3306a42b787c50e8519c629e81110265196e0e3805b0b2a06322f6c1c306aa01640c645618dc6163c33086c08abf0aec15f8efe88770c442a483d38b761c6c0994169809a1102035c54f028900c601886e902d201ac02485ec82d30f4c0068013087500c61e980310dd20ed41d5855f02d2003c12d85611652333c60e82411a0905a62e183d302d211cc03580510cb505a637483b507562ec43388261165205a402f925f151d19c6374855f0dd60ed41d5861f04b6089c93e455f8dd20edc2e183b50756039c4f2855f0e3219c413047198dd22ec4594805d02d119c692d855f8b860f4c035847308f217cc2af84972341157e50b83d380d6023c37480ad0dd61b7c1db85c30b7e0ed41d883ab05860f4c32d8049009e01440ca8a8f038619c407389e5052e12cc37a85fb24f61f8c3e9871d019e015402d8bb10abe0524512801f020a2e5c9178bba8deb170c1da83ab04c211d43794671883e17922afc06b07a6196c0248bf9006231dc374804f07560edc0ca8a8f05862f442e185bf076a0ec4073814917c22794512801d003e016c02c8ae1172e2ec4594922f23d6157a1e9c0310dd22f441db85c30b7e0ed41d883ab0022005400b819701ce0b4c0a48a8f13ca2d64512810318ee2f8432f801f17760f4c5cb465b8dd217b64d589ad0015158e3a681f280db096c239861e80d701b40358d2b082a102421dc0310dd20edc2df83b107560b4c0a4856109f62d645128c77020e2eea161c4091a55093e327867e84170c3c105406d80d61ba437583b70b860ed403689e525420392036c06b00da1054036800f017a089c021406d80d600c43748bd10b7e0ec41d5806d00ae004c1278b97058631dc20484fb1776197c1668b5887bf193c8be42c38dd2015c1278b97076e0ec42df8149144a01ac018843b151e04145dd840909f5093e37483b7076216fc0a48a2500622f44056801f0bda2fd42b18be080db1ba41db83b10b7e052451281d500620eac0cb806d151e04140818bbb16b213ec12780591652077493e424f87861ba45e880ad07620e8c5ee85ed003a2e5c57083cf23da05a2035c6e9076e170c2df83b507620eac12780e513ca01ac0a48197144a2a3c0368105177634ac9178bb100b605a490a925b246101b65fc8be1017e309a035c24f0dd226ac4d683b7074601ac56b81bb00da495a035c6e900d62a3c02b85c3076a0edc12780e513ca2f4405685bf07620524512806d05860f0c2f68b970cb6007457083df184e319c0488093167a2ed48d3849d0c4a314493a91988cb7093c37485c3076a0edc07289e500d62a3c16185bf015a2f4402b83b1029228941e185ed172e01b43758be107be179a2f6c54909660a5c0e3801f01a2101438f85b98f161e82161c6e9076e0ec42df8149144a00c42e1842509f62e5c5dd801f020a2f82036c0310dd2170c2df8015002610942b08d41172d01ae01886e9135626b42df82c315ae01ac036800a858700c437489ab135a0edc2df83a30376495c036c01500fa01ec27d85b9165101ae37485c3076a0edc12780e513ca02b4375804d00d601b424e8b290c3e2ec45da8605058510ee37489ab135a4a421efc0310dd20ec41d58a8f020a040c5dd8b59079e0b4c0ee808c849f1ba45e88d2b087634ac2f6841f07be1ba432d87df0fc21fc45e886df049e2b8401e8227144a15242b0868c8cb702b436f86368b731ba45d88031015a1bac11c86050c3e196a2dbc1050b2249121efc01b00621ba45e880ad076e170c2df83b50b7216dc25984ab13ca2ec4071803b007201e403b805715c228945948a8f061e0d54922810507bd17b605686e9052a0a5c570803b13c9158e01886e90b7e0f0c27183de8ac300c43748bd10b7e0ec41d582d309f6157e5ac865f17750f7e27d8bba83271f8c061c7d30e39015614b84b3019900c632986e917a21bac36f83b7075601540188d2b0326065c54783df144a0c442a4868d0fda1fbc38c87dd018649fc2f340c38386006c05686e90dbe0ed41d589e5007e0a5c259927b044e030c06843df94be01520c9c0551a56006c37480ad0dbe015c0c98a25007227940e382970966034438e87d30fc618da0c9c05700aa006c32986e917a202b436f81c50622152434687ed0fde1c640c98b6113c9064e02a8d2b0dd600ec2f3403180aa006c32986e917a226ac4d680ad0dd61b7c1db83ab002200340d38197151e070c0c98b970bda12bc2a28031005a28944f28311052e1a343f687ef0e321f74068927b00b217ec5958b2883271ba41d583b7001a065c54781c3001e006c3298bd1015a1b7c1da8033005e28944f283110a920a5c259868d0fda1fbc38c87dd01a249ec061c0590bf6099459440558ca61ba45e886df076e170c2df83b1075605245128d2b0186042c39a83df034e109402a819300260b220c9c6e9144a26ac4d683b70b7e0eac92b8193151e04145dd84f50a46002c8c8812687bf1ba45e883b7076216fc0a48a250a92) (ReplayFast.packedGroup 6 0x10ac07c847b048d2d5e5e2809f17ba176c07a85f516ae1d5c8ba916517a20fa41f583f708f618bc1338bf08ef71dec5f8c1f117c707fc2f5477b84ce1dea5abc2350466099c1368bd101f21dee19080fb1cd63d647d8823d143e156423d91828b6745d45ae83ea85b348144084247943e3ec211ecf5915ae3ec204fc5db0bea1a3c20483f101f211ec24d8be304da2d5c11b8233047a091c304842b0f4a46a48b2809d013e07d40e3837b05be0b9416c83310ef61ddc3a0877f0b6606a25f2c7410ef52d5e1dd875d0f5610ac2eb844908a60f6c001801516ae379a5f1c0fb1cd52f8613681f497bb13f45e585030bb62f4607d903285c70b8c16c8788979f03bc6eb4bcd8f721f325e5c40907e52f261fb83e8978b176c07d900e9787175c80c4bbf802a487c2a585c69777176c5dcc5d920212ede12e88ec976b0bd45d9c317024d2ec61368232975f2ce436d4bab83fe079a5d0d11b135a3a225cbc337170d2e5623f918108552e4e0d780b4972307f40fc81b3171f0c5417b4337866a0cda5c3c6490bea1ac25c1c2c5041e07a25bbc4c101c90cde19b83b896e30db40cb4b6f8fd62d7c35e4b6d84ea08340fc4b6b817e018a5b0c0fb20612d7623d862e96b733342e34b5795922d5c6fd4b598e121d725abc04b22c52d3e13e81f8968b099c1194b41809600541dd800a964f17d41de8b26967b0d741304b398fa2205259bca1f15ae099c190823696670ef44f8c1d113e12cae00b81ea965310ac1fb844907b52c9e0e8923294170ef492b440b881601024fac453085527c60099256935b11fc1f549a58c6a2dcc3e645b98a8e16e238cc1c10e31203e0e1924a90070ddc91f47f9896226b23b3c6e30ecd10ee0e2843a8fdf1b8c93947e18dca4a5a3eac315241116de2a185b68fa716444d2472f83861cba3e7c6e323fd1f1e4f889f48f17014c50547358dca1cd2338c1c50ce11c7e2c6871e8d7f1b8c35f477d8dca49da346c6e50d191a2e372868a8d0f1b94343418b8386062a0c4c1c3031106160e18184830f070c0c3418d8386063236cc6e10db11b6e37086da8dab1b8436a46d78dc21b5a064c1c70191032e0e380ca8d131b9434446bb8dc61aea068c1c701a103360e380cc826f071409b4131838a04c2099c1c5026504d60e281348d7b1b8c35e46c18dc61b0235cc6e30d7118d637386348edb1e2c3b647378f161cda3a0c7d30e811c2e3be870a8e071df438147098f8e1c223dcc7e10f711ec63f087b08ed71f843b547658fc21d923e0c7ef0f811ef63f787bc8f3b1fbc3ce47af90061eba3bcc8030ef11f0e40787c28e031fe438045bb8faa16ea3e6c7cf0b751f2e3e685ba8f931f2c2dd47878f9216ea1ccc78707311e163c283988ebf0eec3af41a9838206a20d5c1c1035506960e081a4819f071c06741ad838206b24d1c4af13451eee37487ba8fdb1ba43f64807839e201a3e2c1cf0f8901ae0e6806a87bb005c1ee4169877e05a2148c3bb05212c961ae92308ac30d4c2b04055838e015238dc58b0e352c8e373927a963b15449174b1b897a313a588c31923c5039e0e780e681c3073c07040df839e037a072c1cf01c90f6e1dd83da81c7073c0714191839606420cac1cb0329110e1df8442837b07240de41b9839206e21ecc3bb07b113561e084d489a70f0426943d787760f5a1f9c3bd07e50fc61de83f089af0f0426b44d98782136221fc3bf087d111e1df8446829307340a44143839a050a0a2c1cd028907e60e981f888830efc2204445877e1112582c5f323291b4637486d083f7074c0fd41fd83a607f20f3c1d103cd07960e881e483d707440f541b7839206da0ddc1c903751b3e37486ce8d9b1ba436646cb8dd21b2a400c1cf10011d361dd874c8f130e642dd920b0f111dfe3bf839895c30e643c5878895bf06bc05b4adb8092034c0434ad7835e497256ac0d30169287e0278a1e95a7140c2b39182942f1dc450b47938ff21e4c8b54769901e1da2564c3bb24652aee07d8d249553355c07d8d26953f351c2818d42951f19442ea4a8d801a495a545c2d509fa286a389c77d0e251c463e38710876f0edc2e183b501ca00340714a0b8aea111a3fec6e90ae61a9a3ebc7d70ff9280623f8a1a8867282c50086e90866282c3498b70951346940fa4a81806217f40564a7f876a0ec41d583a319a6178469c4a778bc23382535c56d085d297e94e925e94a7090411a4a4d89ea19a2512ca2518fa2c441708cdc947f06bc0964a2596220b7c1728c8494471a4c34891b2943f06bc05d4a1ba35a07d2507cce905be3462505c6e908662d6c3488b5c94031a5c34a803093cb1ba40d18b7d0d222de24f1cc07049233aa4eac4530492273237ac42707560edc0ca86f50b8611d437586e907460cfc2c08a0b13ca278c4ed89d514c22dec56d8b7c93b7109c4ed856d13a5278e37586e913c5279650585c3084e11d4374822f14022cdc34989e49417109c2c086e91416276c4e9856d13b1282e21385810b8611d44f789e49403109c4ed832f13a527be58086971611279621385810b8611d46118cad1abe45c41248b0102b62a624f1cb8914c62e3456d89d693b7166465349d996061a4c59049d39846114c6af49cda37e08d24dfcd0101de31524d9cba31742180c584472b88de185a2dcc137080616e439549ad803e0a3c02c929e8cc7)) (q (ReplayFast.packedGroup 6 0x1e643d5875901f208cc11b8609064210b42ac8b8717423fd456b8f9501d23c5263ec1e7047208cc3ab917518fa3332652c09f0a0617d40e883bb002e03e456485d701f63fa46528757046609245a08e22994b45d44d68d92978b324406a8bc5013e17d40e88ac90bae32941098d26994b005c28181e7047208cc3ab9175135a03ec8428e8504fa3272648cc91194a17646924cf58ab22e1a652c09f164e3292648c09f0bea07445648c910bae33d280ad275042607449198009000a07a40f38b8306c648c41dc85c50396073c2388084978b17645e24fc58a52049a2d9c4dd1dcd035606a85b29cdf0c6c65dc553028916ce13385b304da32ec2ec90e71a8303b47884d1981da377265dc5f5013e07441dd80171592175c747910901ee494480345b3813e32742d98b978bb242322d9c09f193a17d40e88ac90bae429a156c5f5013e074456485d72279035604f85d71a8203ec06a85d901f23f7a06ac09f0bb2175c68c82671976140c6a08c9d172e3f1407d8673202a43ac06a82d505ca39bc7bf40d583a217d491986730b661e9415681d10bea48cc0028d0b1a1210ac21784530ab2035470c501581f639f27e2c5d9013e327407d907a9cdf06bc51f81250a9e14a25cbc5030bea027c13381d1011e09b423f89ad242a337c84880f90f2a48cc7e287a7000a10bc2ac8b970442379e32085e69a83099c64e85f503a22b246a08de701f603e47f44de7802e0eec0e880fb1b2749447424d4184da349e07d90849a33175c2ec85f51976346469242ad88f6287c17c8533126503565cb82210c82035412882ac9a4b03ec8714d19813e07445648cf581f643da66ed2050d19333628183e8997732ec04f8b271796331e2ec85d7224d2f2e20683bd05862f2c20483dd0a96175c6a885c69977027c5938c91194b17642eb8ca381f643aa64ec21303f1324620683bd05862f2c20483dd0a96175c07d8d1f0b8d322e8fd86da990b18ac63dc2ab01712e5e5cb8225844a0b1616281e898cf13044034c51802645e2627c0fb01de3b6a621c24900c52efe11384150bd11dee3bd87ac96bb03b476742fb883e11aa04fc09f0ca20f0417d81d323990236046800101112d6e0068044965331ec042440d891e10341f8409f85f6027c2ed8b290bb24112594c5f503a6027c62743e588fe2ca217dc5db16b6319c17d85d907ca40c4297c0ed1d910f9632883c10bea175400191ab0bae0f9416f8cb7207613bc62843e58bb2175c2fa91ab0a5e2d7432883e50f2a1e6c3ac91af03ea099c317847b085610bc3048559188608d21f2c65107ca10b42ac84d7177e13bc81d43e58ca20f042fa85d5000617ec224845324360f6c27783e51bf52efe32884d709de03b47694b5d8ca20f042fa85d500061e948ba8b5d09fa0fa42d983f705be40c45df903a96bb194426a8c010aee2d74277903118ab03dc7d94b5da0762cde07b8fbc8a5f17d43288cbf208241542778c5523a10bee2eb85d918ce2d6c2ed809f208a41446648cc720ca17d481b82df190a0bec3cd91af03ea099c6458b5d08550bee04f85db18ce17648228b5b20a2175c8328c850bea40dc16f864923a2000c594847b08fe39bc17d875722ca16cc0fa850b01ee099c7af8a1f1f710bee04f85db16b6414463385d9208a175c83286490bea47440018c85165211fc737847b206e0b7c6638cc90ce6322c216855919220fa41fb921f01ee13c47dc8b370a5e24c417cc2fb073a0be2648c55908fe39bc23d850b1ebe2cdc07b8fb8991719242fa91d10006112490d83db09e248b2594cb2907cd32162fa903705be1e948ba91650b6607d40f9850b04ce09b40ff8f5f1cde03dc7dc8a1f08f60f9c63ec3f70bd5309e224842c8b6745942d981f487cb00542fa91ab0ca20f041fb83e507d211ec27e84d509d60f3c61385d50b8e001c26184c50c56021c042829918f70da412e45b384ce16ca633c5db1772027c80a85f50ca20f046578cb10bae406427785d518ab000c628d21f2436106c3ee4c4386421ac21f2c3f707ca310c2174b5b8bb2176c5ad4bbf89de487a5adcbbf0bae17d48d58b5b197631441f883f3091e14542e34c51881a10442e34b5b8ca20ef42fa85d5000610241f883f3243e123c28a84ef16b51c662cf8718977f027c5df9044989f2b242eb9064977f027c2fa8cc719920ef42fd84270bae419491984091796000c1f883db091e2efc23a4c4b85be364a621c55909fa3002618c4050f3e1f32613c3b30752072c0e7825d0119306600a83da982f13bc26a4c018ca2136204fc5d9013d2fd606a808296c3086c0fc409f8bb6027c5b04bf384360ba40fd424781de03d474a409f813e176c2eb81d30bea091a5f8c5f515912f7613a8217842e07e25e8c16f0396171a5e2c0fb16af03bc77e47118e221d723bdc6f104651ab620483f08d571ab42e486aa88d7004490f4247959203ec81d409f813e176c2ec8b60847b1d041cc409f978a2d5c07a8249013e2f742ed8bd10bae18245ca824701f639ac7ac8df10092005407c8fb1035e08f411b87570eba45d43d583e907d610b41fb847b0ab20f6c05b807702dd08f607c8cb9196e2e547358321047a1d2c3bd841b245908f63d5842d01f2156411e4247972a099c07d8e6b1eb232dc65c903b1be20054123917507d20fdc90f83db09e211ac2e342478f4a) (q (ReplayFast.packedGroup 6 0x2b424e806d0b7e0ed41d883ab0746288c66b89e30fee004c02481d1044e4922511c06d03a649d450b875f180502b603686eb0b8616fc1da83b107560e8c2f385e5015a335c3fb81d1044e109451189e30ebe29da511c0ad07460ed451180ad049e01b46758b1308a6301c37585e70fee089c2e185e50b7e109458ac1d10ebd2c4e05686eb0bce0e8c1d883ab076a335c3fb82270b8617942df8425002e074453b8b1304ce18b2589c24f04661d743d5842d234217d467885670ada33a43048c9694ef0e8c1da8a23850248523fbc6eb0bca179c1da83b1196208b420f8a76815b1bac2f283f70bce01b43b89275142e18b48d085f504ce09f40fb85c90d02466c2e183b501ca0eac036825d03a6093c5118c0319a602b400a8b13048634fc620847f23b233dc22487f69627093c6608c3515a633dc6648b871925288e1d583b500da09741278c3d00da1bac374877b16262c5c58a8601144530f6127806d186a176c9104c35998211fc61a4b2f8bb6330254fc50b05ca158a3ccc3f707cd1d2e9208084815b01b4056424f849e49d4662806d0bb635123a3c64d2361093e3a38c3d04ce2cbc67386eb1a7a179c2f291a703fe0fdc23d81f123421d2c2e485cd0bea1e641f491c309fa093c54f8c8909b22cc42c08adf809e2b7a61ecce70dd61d1c69e85e70bca07fc1fb86290c5a172423d83e70f3646bc0f982d50d02351c16f8d10849f13f4282850b1a86093c6a34b318b8616fc01d927f0ebe10923a3c06d1a8a0b0c3a34b2f99ce01b46a286eb0dd20ed41d583a3187a33f4140826d22c2352419d8d1106562cbc2fe8b30a2c317d48d591608a4f149c17a51619a2203ec6a14d5b80da170c03e84749a632e340a78a868a47148c26c4cf78ada0cbc8d94b9b80da45846af4b0799ee0ec41d583b50746314c0368d030dd61ba42df8d0109ea137c5838b9f0c062e6a5d1c60315e1279637481a317461a4c4f249b38dd61ba44d94c1b84921dea607c3b507620eac1d18c1b08a6303c2268c1b80da34c42278c1a95b7003456d4a239446357a586c6e9175a180c5864cd1a40a1f2a056cd5b04863342018c0ad0c0200c28fac0530aea1112653c06d19a60cbc653824319252df6026846508851816302860316f9479e1fb91d988fe45f25fccbfd01d22fe28e1c67f09fa0fa28d8c3bd0bea470c8cfc6eb0bea467c313478188921e048b0519f8dd60ed41d1849b0bea0a043144cd380da0ed41d883ab0746357c66982431a0d32a6326852c980732a48cf8cb50492300a8cfc2430496302a8c7c00f042201121e8c00f07a145c60cb816ca2c71ba41d5857d23b21aaa8b0cd49089a34e289ec1c306aa017c9014d2b80220f6a395c6e90e5534a68d8842a8e571a9c3548559064246ca1e8c21103cd01b603683f71a5501b68b186eb0dd216fc1da83ab074601b42f2841f0e5617bc30c861708de0f4412d9275050244f4058924880db458c13386eb0b8616fc2f385e500da285c2128227227a11ec58285e11962469c6604b05942e34a48d38ce080db479c93a919f00da17848c08d3480db479c93a919f24b61bac8b1806d04ce1ba41da83b107560e8c65a91f5199e2c143ae8233047217bc30c4b058892458c8b083bd0f1e0f3426d918f251101b6582806d22e249d48f351fb9aa634d4637cc6f1a5e138463151ed899a15ea89ec6eb227947a62f785d48ef71dec21551e7a2c61bac1da83a3050217bc8f351618dd617348b091e78936189a54fca9f1a79478e37583b507460a0424c8626960b2c142f991de8ffb19443fe51df8dd6125431351cb877a470e0e985d48eab07443aa43b7877a170c1da80e3076e495a8dfc03b01c946e601780e6a34b2d7c3e4519d9646064c02a4071809e05b403880b4a31346243ae5199886215ea6a9cc6f1aa6137c63b4c6f89ba138c63751958d221d9a8c8ca250865463e03f9280a3030ec41d592aea2ff048c0dc517da2fe10aa8b8c6eb0bce17942e185bf084a089c0364b3b83a61d7a395c6eb0dd217343958b3a90272dcc4094b3b8dd61ba41da83ab03a2173459d516f842207e2036c6eb0dd2170c1da83ab00d945ae2f9804d08ce110a3dcc7b910252c1658285f30dd61ba42e185bf076a0eac2f286190c2e179c2128467044e096a8b1c6eb0bde18a289ec5ef0c4d40562f98442872f071c3e687cb0dee1c940678397026d3a3e00b83da9b270da41304ac7958e053c53a4d51871e06ea693c03d063a0522692c6510aee135a67ac3f70bd133361c58cc7862e0bd2628c1d118a132960778eb299470a74073470b8e161eb2648cb5f244d1f9e3f3842a98fb0e2419c40d581aa19441e0809f03a247325e5c57718012f160e885d497570b947294ba184722eaa5cbc47b07d52e1e1e092568c130f0492842ad86c60a641dc40d5970e03545cb82ad0bb2331c5d0874b0e921eac3ac8233046e18241908cf508592e860fa82df21cd0ab604f85f503a20eec00b8ac917960ab42eb910905be03dc0fa90070e961e643d583e524a23a3a5cbc5f5170e027c2fd842717422e5c5ee8c9d04f640546634ba18bea2e1c04f81d10bae2b248538d511aa6084c5b6801703ce07a40fc81fb06c609ec18983b8970f035404f81d10bea32445e28ca50bb2175c5c380052466328a5c3c09f0bae176428183e118fa07fc0f8874b0e92) (ReplayFast.packedGroup 6 0x2e6c50a819718f204bc0068bf68adf0eac00a8196832b00d4161819483c717342e886a702d61aa20f0c0d3008106560ca807b02160e8c0dc81bd009e01b42e1847103c2078a159c5d91a71078e01a83bd00da1ba400589e303a223ac0458c0283c316fc1d8810b028a170c036847100f61bac37481e1142a078c159860b16990ace37485bf0566040c0d38c7709f6197c5cf41e38dd20ed41d883ab0746078c6268979034e2d3462e82bb18ed078e37483b10756040c1648b4c83c316fc1d8810b028a1bd412786e9075611346078c630026003465e8bed025e460468582cd0572281a0cac07b02160e8c0dc81bd009e1bd401a83bd049e01b437485c30b7e0ec4448808908e229d42268c0f00160514631800d13da04bc5f64089858600d203dc10b074606e40de804f0dea01b4375808906a60d5c1ac819502ee01ec0018a0f03c246dc522860114910786219824f03c22e6c5228a5703c646020f0c6e907620eac324866b0592004c1938c0f1489022608583a3037206f402787f7006a093c37485bf07620eac04481770006283c0ca807b0ade19243358669058613d41ef82f70592004c0f08c0f03f6289452e456f8ca600d44f282c3029610cc2df8b9b1a7229c42ce85890d7a1ffc3e1856f099231e427a84df14d9279621980350dd215ec1ef92b10c9635945cd86690cea47b4537407b82160e8c0de81b9009e05dc0018a0f0dea10cc37586e90756297c0ae815f032e1aac3af800d00f631e45cd8bf7025e284c30189fa832b042c1d181b90dd227940ca815d02be1aaa0cac9e502160e8c0de81b9009e05dc0018a0f00da0ec41d589ef09b6195c6928d531a6a46dc00a8017183a0b4c0ca49ef849e27bc9308a04941f01b42e184750ebe11c2502c6f5049e1bac1d883ab13de0b4c52d860114ad27be00980172326303c53649e588661bd43b0c5d71ac505de37a8035077a1bac1d883a30016278c0e985d105e61a0451288d90c0624da044c10b0b7e0ec40a2859702160e8c0dc814b0dea10cc127806d0dd6170c1da83ab011211d40bb86570d7a202437d818903160414084845314262814301926d13f505de08583a3037206f4044806d0b8611d412785bf02ee27bc4f28017034e303c27d8b490ec228424f2c1d113c927fe32c8b4893df05dc375860b03a2042c1d181b9037a279602792170069182e0f085e682ef042c1d181b9011201b42e184750b2e052c37a8433076a0ec41d5826502ee1af440486fb03160b240cac6f508661ba4305866b0c920652305c24f0dea114c667824b19da2bb20bbc6eb07620eac329865905a605dc57b860b169505de300860315d902262cb817702160e8c0dc814b0fee10cc02b818b0e5a1bec8e088090d7a194c32b865902160e8c0dc81bd009e1bd401a83e100da1bac2e183b1075627940448471002a020c05483f1079e27bc58a82d293df2e8c5a94089811e1bac2df83b10756022c0448015002602a427d82d316a22d4c2d384a5090d279608583a3037206f402786f50dd616fc1d883ab13ca278c00a801309f60b4c5a4860116a5278e01a83bd00da278c00549e58b8601b4238875f13c7074457f49db8316276602a89b38dee1cca3fbca810de9068e01881a28e571bac374872b16122c843008b1e8e5708e437586e9178e26ca219c03508661bd4161872b0bb632f2219c6f50866176401a82c30ee3175c69a472b8bb21bd221ac3110a921a2c31b8b730fe110ce37a803524ea34dc90c85c300da0b0c23886eb0bca10541da83b10bce4874347824f0dd216fc1d583a30866192c0d38669029207740f0833b086a16048f6812b170e289433ecc0f16ce2da43018afc886b34dc90c8435232110ce01a92751a6e48642e1806d058611c4347824f0dd215ec21985670c5a35540d18a0f0d222da2219c03524ea34dc90c85c300da0b0c238824f0cfa2794219844d17a6338416f8d0a8cfb1a3c33e46f580da31cc0768d1c8de7005c0f3462d80da35342268d2e815f00345c340ad865e08da01ac0ad015e00d2056c0ad03da1bac2e183b507461274140862c806b0eac1da806d04ba02b40f6824f0dd6170c1d8808f006a179c2f286f3045a006c20f847115b6303c6018ae513922c2c14584b30c6e064c0674035815a099c01a81ed0dd60ed41d885e70bca469c1168cc1083e17845824035815a07b41da86eb076211ec31385cb0b9a2d0c027800b0bce179401a822c8de71bac1da83b10bce179401d822c815f2d0c02781d10dd6170c2df85e70bca089c21283bb002e002a056c24f0dd6170c1da83b107560e8c056847b093a02bc2fa928d0c52335c13387f70e5607442e78a22815f02bc0368cf11abe49d40cac5db19a902be4f186eb0bca179c2e180ad093a11ec127806d0dd216fc1da83b107560e8c34780af03a61dc493a8a1704fa2cc412e83bb0ebe0654027800b016a0a440d78149032e1bcc6298d051902340c5f486b5025e27fa379c3ab0d1e0e8c19d868f02e6156421787ad0de208d419592670bbe32e20cac06d0b8611d4347824f0dd20eac1d1833f0b02065437989ef13b62762057c6eb0bca179c2e180ad093a093c03685bf076a0ec41d583a319ae1fdc0e88227166210941dd875f002e002c13080af0162013c37a4a23849e01b467585f50baa193406a8cee93c71bac2f285e70b86))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff4036916c806b068c4df8161034600d432591848347093c1d583b500da00c40b085c90dd618a48f1927504ba468424c85e50bce068c8ef8a170522329c601805308ca0054043424f82c21bac2f283f70062172431491e324ea099c8d0847b23be08cc3ab9175049e0f9c660424f8bb600d601a829100da093a148c03102c21724375862923c60acc2ed82c124ea0a42160c03102c21724375862923c649d465a4291856605842e4803123be2cbc0b085c90dd618a413391a108f60a42159c1610b921bac31482670062468423d91df00da340c69f8291846e1e4c3ab424fa4aa340a0d3cd3115a1068e2e183b5237d06560a88a6882c300c41df86eb0bee18a42ea81d323c502264098636806b01b46af876100da357c2ec8d3925622aa2018c089006205842b7803482c301b42e1807b88ea00542384035806200d400a85bf09ea004c37a824f0dd61ba44bc81a723f601ec2268c631a6a342c15e8b530c022d5203dc6e9173e2e749308b48806b00c403686eb076a0eac01a826503be179a01ac03100f61bd401a8161049201b46018017160d058637a86eb0dd2279458740358dea00d4302824e80f700d412782c3181d00c637a8035049e01b41da83ab006201ec0b081d1000e1744502825d199627bc0458c0311be114c0d14161806a1bd403d824f00da1bac37483b50756468c2fa91b10c5206543a3919f0ca21924505826102c2068c2298ba90c0e2c2a0d1c24f0dea302c06a8c1e82c301ec01a816107da283c1da83ab00da098437a807b03461bac58689e30bce07dc1938aba82ef092411941618dea0f6c0b0407b806a170c03689ec80630a440bb81950062320437a8035049e01b42e183b507560e8c025804f08ea2ff413081bd076e30ac22987fe806301ec15986e9006a042c1d8803105822f02159c03502160ec403d80310dd60acc37a8601177a0b0616091b0886716ac1c1923a87630acc03d810b0dea10cc01a85bf07621e048e98bf7089604bc63c444b8dd61ba42254031856601ec08586f5086600d437586e90b7e0ec4018878123a62fdc63c812f089728743008a2080630acc0188507006a093c2b782c30c590f7e1c186da806313f415986f5086600d401884ff08960f7c1618bd28897355c9078d54806310cc27e85fd0dea0acc01885a3049e114422586df0fa2205436a45fd97ae483c5ea42b3806a01b42e189ed056515be5098034858316fc3288ca8856701ec3758ba70dea1ba42fe8bac81131bd4219808905650a46003817682c317643b8407b82c21fdc085843300da170c2df83b107460b0403d829108e215bc32386490a5a0bdc6b28b9b064d15be37485bf14990a4601a86e90b7e0ec41d5801705220b241f9866b0c8e14b203dc0350cfa0584160872b0006000403d8035077a193434085d522c6274c2b7816f0d4a05b24e9c2c10dea093c4e9844d0c5a03ec68549d385821bd44e985d91a69274e2df84f30b8601b423886e907620eac1668c6f13fe2e7a395c43300da1ba42e185bf07620eac6b18d57011211c42798d39173613745cf8659059a2d2233ec2c307460ec408582f7058201ec3fb824f0dea01b42e184710cfa11343b8467d8b7e13cc085852d064e35546b08ac11732046c5b143278cea19dc5b242c18dea10cc16086510c961d82160c3a30762042c01a83df05ee058437a824f00da1bac37485c30e5628944e992b1058211c400983270cf9274e085803507be1cac51283a307620bdc0b086f5049e01b42e183ab059a274c0098017232611d40cb8c0f16c62cfc52e865f021231da4e9c72b22ee1bd2395c035058610cc93a8a7f236200d20b0c10b02c205de01a83bd0dd20ec41d181770016074c2e882f312761a0451245998aee05ba0b0c16100f61fdc08592a313a61664395855902e20c845084a138ca246c2508c24f0dd60ed41d883ab0746283c8d185f50c5211ec133842b0f5a1bc411b80f323b51cae01a810b0fee01ec0b092a313a616641da83ab00da09842e184750dea1cac2bb874701ea278a507c6f5006a093c2298605981603543a38c1e8b330ed41d5806d04c2170c23a86f50dd245ec355857d0b32283c37586e91422284c3028b7a94271bac3748ac70c062b140a78a7294232c04522814f1531166601a83df076a0eac03682610b8611d437a83b107463264655859917fe19dc12482f715f9283e37a824f08a62fe2503c249230d278e12786f51aaa035468049d393c610cc611806d049e274c2c08cad0b8611d437a83b507560e8c1308d07067e1cac12489fb02b62c024fdca29153a055c54b4195806a1ba41d583a32362194419c857d0d55058e266857c82c30eac0ca89fb02c2058c92041618dd20eac3558161248127ee0ca8035077a27ec0058a058dd217342e886a693f700d41de800b13df1ba41d583a30b9a17443548165067106561d592410216065403d89e302ed27b6161847093cb17f458549e38dea10cc127806d0b860ed41d5804b009e341c130847501c6274c6118c450fff092454c89c90c17024c048877a832b1bd4219824f00da1ba42e183b5075606540258d0704c211d44e98c2304922c3a0cac433006a0ef437487fe80f7042c2198035077a1ba41d181bd0372013c03d819502ba057c355860b0fff002c4f181d119a623aa305c4330dd20eac6ad8a5f0ade) (ReplayFast.packedGroup 6 0x72c0ac8a2f0b16073c4e08ab9037e059c2ce87d10b7620543b1926301861b6c1c98a5103022aac00e85e31521060693187631499030e0ac8a6703922ad40bc89e913e6152418881cb145e162c44f81cf1382228455c819d0c6e06543f187db06b2030c5af819f0d7e194c32b86590c02180c5588aa5155a27ec0e481cf13820ebc1d4818100ae034400e82d303ba2a420c0c3a90b8a0ecc132847903ba0f3c2f4417f8bb231c2044c0890db505660ac81798392072c0bc8ab30302072c0bc8a6303922acc4a7894d02fe2e240ce8d3106b2165c0e68a0d1716152418886b3039e275c55c81bf02ce16ac36d8815102e1f4457084a705122e043118b2c834316ac1ef419f96de1a320cec3a9076105fe0e68179141a2e2c2a483110d66072c53181cf13ae072455981bf07520ecc14b84b3033a05f41a8835502f605fc5a38b03253e007456e81dd04b906760e48ab3039606061c1816682fb067425982970f120e640be818101864a4c02a819b0265067614b81a1033e06741cc80c325262c82359c1c903961b840b34179839227dc359814f02f21524567417983921acc0a78ab903962234549816713ee0c340e781c9029e2714149801d069606fc37083770d6e2b841cc8179102e030c06885b10db522360e486b3029e27dc4468311159d26fe5b98636911b07240e5888d06ee059a446c6b3029e22340e781c9138a2ae40df81cb075229e4144829715462b3431085e30c462af45658167137e12c42d386cf0db62c5c59c4a798d66053c0e48acf0d66053c0e489f7039e27140df888d06964aac39283990186294455e85e3159a2b8440587f5075229e43688a858ca61a3253cc6b30696053c55c81c903962c5c56886bf0d7a19643018653154e2c444fd4a51803e12c4526c13702f20342446c1c90dca2b3a35bc01d0526293409b46b383961acc54381cb07521b3c368888d11161142359c1c9039628dc1ba89f70d660d3454283110a921aac0e581c9157235740b381c9039628dc2d586e3039e26f40df8a5115060a5c2598ae10f121fd435b868c94a307240e58a370b561b8c0e789bd037e1b6c4088815102e4814570868d05121adc52887d10c46129c53c4a67839e07244e08297156927ce0e481cb156e054453341958392072c0ca49e98392072c0e689e902a227ca590c05502f204ca58fca85029e2b3a58bc14f0b2e2b424fbc1c9039607344fb814f13d52ae60e481cb1572059a58ac6f70f092ae61d4868f0d9e2c4c55c81c91566072c0a68a62962707240e586970d26069a55cc1c903961a440cac19515712c3e5878ed309be4122587c4dd09c23b22586c55302912c2e29c85a10b752c260718b5b01c902060408196960f0a8c0734b0589e2093a580c46308892bfe17887dc95fb0fcc25b83f495cb0d8c1644ac786d60a6412d4ac5888a12d42234ac18be2192436186ae87b300441ec4abb80024962554c5c909b111062328440953f12d43288c010c0a135a269c51909a52a762fb844687bb0eec1ee4a97801a45e2540c2130bd129fe0e781cb075217141d98471011a097453bc1cf0396004c0424527875e07241d081cd024a149c0934a7383920734178812494df073c0e480b694d3073c0e48497016d297e2f08cc294bb178465946f98392073437c4a5b8bb2352a52bc189035235643964a4d8e4a4aaa524c5ab070606aa522c373073128a60e781cd03fe00740238bd8944b149417a49d38976274a511c319062607ea510c01304b207aa50ec3fd153d285e02781af22e1285620a83f084c700fc02284c5100d097e12f83a704c5284e022803f0a9a13141274637852e12cc31b47398622152409a8739019d28461e083bd077e12742de8528941f0f041de854d0a51282e1de83bf096e1272502c4ad0b1a1f2a4ffc3110d1109562a8854b07e5094e12b825303450946128825503451eee1b387ba93df014424b844293c717dc24c844287a30bb40fe421196da037a018c00f04220f448b78b6d03d209ec4f1803093db08440078c9d03d20f444f2c1fb07160c4c01849e3801e278c18d81e893c700fc3e2918e93a70a7405580e2937f1aac35886490da125e600b921b1d1e154425b824e8fff0fc43a183f48ffb07ac18c81e68fef003c11181e68fbb09f40fe479383ce0d8c0f44781842607ea3b8c03702911d862b98c008e8f08740fc47438a9a0b0a395c35f02ca4902383c38d024606f2380c47b017a02e237ac2a106ba068a375c2130bd51ba60e781cd001e084401f46df867605b236acd090cfb178465b462d8c32181e1b386cc8c0b152c12745fd8e021c1a2e3c5730889170e1c4816b037116fe02480d3001a2b6c042856f86d2490227fc627015618a2228c5f52465112e081853d0265101e1b882ff244d0fb6231901487730dac30a86ce876f0aac07343b58a9a155409543b18d9e17d491986d0875709246218b5904650e8e20d85ea868715cc32884d6868311bc60c43378c761792193c63b0c4d0bae045808505460392156c63b0c35086e10d82eb03f500c601882ac85a300c45e842cf80620cda161c0310fb90b060188742856700c42034291806248d2127c0310b8d068e01883b882c30cac1978eb080db0d041cd8342806b0b441d282ce806300c401a81610c9201b407d8d2080db175c37a4031806a058432480310bf2)) (q (ReplayFast.packedGroup 6 0x39441948e4e93d702141b4808693d313ec26a49e7871e06f24f0c51513af10441f947f58cca1fd24e2c16d0b0127060778e3c8fff12543ff8442937b104428e83f2937301342458461088526d628c84d4936715cc2e38a9f088d269620a83f292f315fc06143ef8a9e0fba446c29f0501059e0e281668b63071c2d84159838a0562437c38505ed10ce0e084329007165489e42d180960b422dcc1c50b711ba62ce8802834f0dc40d3421189462c2a018c2110dd200c2203c347080d21b64bc84428ff3151c3fc443b8dca10ea3f0c1c50fc113a625a84e89013192c60b47f186ba05ea3f7c5f523c9112e184844a83c300340f0472f8dc61cba284c4a10a1105c62a481708fb717cc580479d8bea189a3c5c54913fd11060268440864f17bc19345c78bf2171a3c2c3c10f151afe2cb86be8f070e348bf408186d202023bac05114d11d9637489ec876f131c1db46c18aaa349a35cc55909fa1362352c31d02891a7625d80e28cbb18ec2f341e5858e0792274c4b707b511661cf83ad05e50f2e2a2868a86470a6414042e786360b32126c3610d3a1b320fbc1c50612489a0dfc01304b2079a0d3c34705fe1e120cac29b071607dc1404183875a0e9c164417d826a0b9c3ba872082f71a9419d417186221a2a0b3c54906221e0a061c1710186073c0e481bf0396073432e8653032a1e743728323049a2acc50689d70a92059c2d5817d06aa0d440c1817b06b22c0c5a38b8d0cce18545c28b79079628143de84e882fb06540e4824d1566072c0b8865d02ce0e0c3ce81cd141a0c442a481cf13ae1b9432981bf02fa2c0c1478b7e82fb065412681bf02e2072455981cf13ae0c8c0e68a0d0f3a1b9418881cb018619740b383830a9205f45c485ab0ca617ec3088613034e2de42cb86c1095a4692126c323032a1e74061865d0ca605c42fd89f70a920c4412687ef034d09360b88195037e030c2fd879d06460d2c4fb8311039e07240a789c503961974560816706ee11643ed86e50c1e184456189fb011a016c1478c210f0a0cbc3b2824c88b31b9414b84b313c10c8e0ca879d0dca030c32e865302e2073c0e481bf0396073453189bd13d628dc2a4831102ce16ac1918349069a0d1c5238a8714b218543338a7114f633745024323864607240e58195146e05c4061865d02ce16ac53183750f3a07344f583110a92073c4de86e50ca617ec0df86b9051e0a5c22c8a470fb6069c30986bb14e22d7c25685930f911ae637281bf16fd0c8e0e481cb02e219740ca816714c628dc1ba879d039a27ac18885490dca194c0df832316262dfc22cc1cb039e26f4531817101860a3c14b8a470c221f6a0cac171032a055c0e481cd0396056c4f38a3b062215240e789b50186197432985fb0d1a1fc45b98b230c7628e20cac0c30cba194c0b885fb039e072c4f489f30a920c4422c89b9101221b4530868d0fd61fc45af8b731646299430781950b121ae2436c1c9039628bc2cf81cf137227a418885490dca06fc2568587174920260e481cb08b228bc2cf81cf137205c44f489f306221524372865d0ca606fc2ae880914c212b45d2480982e215740e481cb08b228bc2cf81cf137227a44f985490dca197432980c30bf606fc40487eb0fe62d7c3e884b314ca183c309819514861b02404c17113d227cc1888549150a197222cc17113d227cc18885490dca030c2fd81cf039206fc0a8858b138220240ca886d0ada159422c8aad0c1e16c455a4459895a016c3e487af08b121b60e481cf1382030c32e8ac10ca605c42fd81cb0d1a1fc45b98b23156a183c308808d155a27ec02e8c20901305c44f489f306221524061865d0ca617ec3f747db8392072c541814f15991f0e2f784548f3b05c43ed8b8a834f05c40e481cb034d19760b8879d075e0ea416681710392072c3e1880902ae056c516865d147520260e481cb0fb61974553814f14b11f6e0e481cb163d1f0e0b887c3171619745a347c38392072c4f9865d154a054452a479d81ee347a3a9c1c9039a049a35bc5e30c351ace2f7863b0c511486327852109b1195624c8a9c8c0719dc50d45718dfa062a0b8c1c9039605c42b88c9a8b630a5c25989a48ae307240e5817107bd10162f9804d08ce11121efc0ed18910ec627782d38c96135a132c7c30e59082e113803e83bb26cc06840c38392072c0b880c3189203b464d419d8b121a542b84181844e079a0bcc26d0ef505661888549240d030e0e781c903962ae40bc80c302b6055c4da815914720a5c259818102ce0ddc044418182f207240e5818082b305e40e481cb02b206062ce816682b305e4061815b02ae06040ac81c9039621bc436819d147a0d342c486e3039e26d40e689e7157206fc3e887cb10121d4c3ce86bd03ba28c400f8405078628ec32981c90396170432b84fb1469077632981c9039621bc436819d147a073c4da81cd13ce0ebc1d485e31476289c32c801d0526082c32a8a2c830307240e681cb13ce152451d4159818607240bc815b02ae072c437886d033a28f41a686e3039e26d40e689e7157206fc2d884a71466188c0b38a2b14760ddc14483111915030e0bc8ab9039e07240df81cb075227a40ac88a1145e270444f86b313e60c4406185b10966129c55a8aaf0c460ec40b38aa1032a0e0414483591915030e0bc89e913e6152418886b30392) (q (ReplayFast.packedGroup 6 0x296c077817e80ff01fc1d483b304ba119c52f407f878608e422485c5084e11c423982590c1a184c03f806f14ba32bc2f08cb3197e3374619849d08fe1dec133862a99bb073c0e4827d016927160e481cb07520e8416886a30ca20cec4e246a38392072c2be857b0d4605b2168c5c103920ea42e283a101860b4419c4cd585a20cfa657c1d3242d29762e283c3084e11cc23886130c1a096411c844907422974191862b08f617846578cb302f230ca52ec5c50786109c239806f039e072405b84490b8a0f0c213847108e60964037823908f63354133877b14b933560e781c90169334e19c80c294e71a8c2e081c903960ea41d081cd23960ce42cc8a731f89333e18e806a9997085413981f89993153c2a984d4998b0a9c0734cc3865e33061958fb0997b012c026858099730e741cd82c8996b0e3409581b6901b04ac0dc46bd8b461a4c36c880d0d7932c61ed84f496f732c47fd8b7b226932c665891410ada3ff2658c5690ace40023a7c3bf0e9d121e1f184869027204c36d4cad871a04740de484d90aa2126424884d001532ae30c861d097e11ca654c1d305e52136423822f10952126424822f1099215642988550015329e00781e698eb0da412d4a5587162952454c8a9114e002a450c89f1142002a635c35f0671201e03a8806900b33744024c49898e312262fcc5f1a5a31ac2718d4e98bf31d462f84e11a6531d626e84df18e932661b282c8992f130423942a386d2068c15082a299270a846c94c8988d20f6a151c2a3007d0f461b2819684f709ec1e84b2584a62c92640ce631d1615b47484c7798ee31e663c85690ad6448a63cd12b0ada447a63bcff91fe2159c7f74c7398e63f047dc85671f6d31ce834856d0ad64162638d1fd1ec531be00b81e896272c4c8558fc90ada427a589cb130ad6159c7e34b1396263f3a631c4310b0116ce2d9908d2122138476e45b398c616cc7714c6389c6137c853452d8a6614b42a683f098bb06e405a4c53868e0c1c3bf4c4d815206da3b6c76d102d312615580e2988b0e2c14f81a2988318ec30d8617187b0dac3664c358a9627fa60bcc170cd1300e601921e985712dc611c4b90bc930860e9907701da3b6260fc4bf097a179209ec13b027a30762f58c198bca0aa490e4c1786ce0b22607c38d05e9302e036833b071205ba603c35b0591300e3a1921a98030c541164bff863217aa5fec911122a0f8c48d4bf98c0a487a5fbc24b11b92fb623283da97d3074c0054abd89ba2af25ecc32b1b35158e1fe82030ac50bbe00982ee8b631b9c2d844338dc210ca5ebc1d323c926ce2fc89b2815f074c057440b8022102a558c053156129c60298a70937317dc4dc43ef8aaa0fba5eac32b21392f4e2ec905297a319242f891ca978f0d7419c4bc1892a0fd25dec4c30a9a10925d6c3bf03a617e49194ba98ad245525d3c1d123c11dd6113800f03d1125e24b8774974b074c5d1c3bf251d2e7636191f09737177c85f4b63a2ea45941f38b6303e12ac62fc8ab094e317e453847778eee0cca5ccc5f321792e3e2a5868285df07a40f5820f04a109e6177827903f91a6637086e30d312e360ff85e8971717dc22a4b898be611525c2c6470cd12e0611381be96ff15a486b4b7b8ad644e25bcc6c30c2d2dde2f085dd1f792d9e2ec8b6696e717745b7c5e120752da62ee8f0696cf17748874b65889218725b1c1ff19e92d6e18a82f496b3177480c4b538bba41c25a8c5dd1da52d362f8923296971764794461f8bc6187a5a4c57d01852d1e10981e6968b17747394b438bba41ca59fc5dd1e652ce619690de96630c748e94b2f8912093a596c44f164309044e64b1f865646ca58bc5dd1e8125e62ee8f38867b0e841d4833d12f12c4e2b490a2962318b40f54a39854628e2585d24d0d112b3e1708ace951f17d45474b0385aa04a23bac3f10eea0fd2580c6470cd92b760d689ef8cca205a3bac7750e8627ba511c21314452b461958fce93cb327410981e913ca079a511c1e903ce1e4c0fd81f914460a64130838b14fe09423ffc5f70ffd2b3e7aa82dd1f992b36194832d205d2b2e15e905495870d6c1664ac185ca3c2249fc68b127e100a236c46d049d2af62718ef4957312441274ab78af2101255ac39f04b92ace11c8b44956315e42224aaf87160a02240cbcd09012ab619690d2955716f423885be954f15f4358406588a60194385842c954b0e240dc4aa388fe460a550c6d10d511da63b48270953f0cac11b4a9d82e24a5409a4a93a40a05c2548c24904692a1e15f910e94f70a9c34e480b89be29ea3f2d263101518ce15c8de08413082431987e4950b0aec15c8ef8950741e41258e0094f7137477c4a798aa2154c0f04a718af2111a534d0cd1ff20ca48774a6781a600fa532c0d3010516de1a585b694c7147c9074a6187fa0f9a0a1c54f02851a96352804294b3293401f4a55853a068a528c38f037129360a081450aaa010a523c54b09e9290e9208082947b0a9415580869477020c5bb808a94730d8c12e4a378396073c0414a2f86ca0d8c51783a706ca0d8c0728082946b0d6c16546b58d6a1a6a518c361067128be04584c1010528b6230824e944f0ff41f44a0d83fa2e3c0fc456f8ade021a4fbc9f705a127ee1c289fa940b0d7c92049ff958a093a4fdc38703f927de2de84fa93e70e3c31749ed9ca6) (ReplayFast.packedGroup 6 0x7340e4833f039605bc09389b7099e0f0406183a907420cec00391cc93870ea41d08053067126ee5518c6887bf15dc1ef417b87520e840bd49b787520e8406184d70ca20cea4d8c3a1067126be23183da8fe30cfc1d781c9074207343a98a2502490f561ea84d68ddf1bbc04e420b801e082a3ccc20303e10cfe07d80ed18d90cf619e81c903960ea41d08cbf0676014c0b641df84820ae446a417f800207240e580c302da15f2094c45304da306a086c1df021a05fc19f8cdd0f3204a219fc33f0b8a1274086817f03be07443cc812902aa1fbc3ce8005077618ec511433f82fe077c0e883a907660e841de8799067e0ce43f8833a867f26bc0bf8799077a077c0e883a9076629fc1308013170e0cfc2fa8b27154126be0bf81df03a22d241de8799197e2e9c4e283a907662d0413047f1974e09845a089c48f33193c3268cbe82ff05fc3cc833f009e05523ccc7990ca20f040bf81df07520ecc4d7810d19ba05fa3ccc10d02fe077c1d783a11692013c3f88798935f012465747c7809e05ba0bfc1df021a07441d483b302fe05543e38a5f0fe219440058013195d1fc608681550392072c1d08b4902da05bc3f88a728f8f077c08683af07421e620bfc1df021a32740bf81530002077c3e3819503d2077c1d783a9059a04a4324864b197d04a600481d102511f1e0e481cd024a03b4623479985ee1e020bfc153047207240e68cf31a1e320c61c8125024e13f40bf8267032a08cc3ab91750f3226b4686479987520ecc37c8c610d471974130417f83be3274086415381e603a462c410d83be043400486a303a20ea42e283b30742054c191849d0e520984025833f196647320a9c10d0012077c1d483b3009e012419f8b4904c219445d34129825217520a6d16717c104a600483a9076629fc2fa8261197a2972086c1cf039204340a680b514de189423d826702521a8c1d781cb07520ecc1d081cd02aa054c5a48125024e05b40b782d509fa0c842ac91b319ae286c67c4155867e1b7c65f414d821a04a40e781c9039602d405b826708f618940a6816f02fd05360a6833f0afa054e1e08651186505362ac81c9039605b419091b30dbe33fc07d8cf2825304343518d3b19ca054c67d8239039e072405a8a6f04ce11ec8de81c9039a45d48b283eb03ea13f4581410d821a30ec5018ce504da08e4119810d1876280c672826d0d4634ec1d0832303be073c0e481cd0eae45d48b28be103e20b540ff814d17de054c09484fd07d2008c01089ae82a72f14643414d839e0734007803e821b1a8c2e2849d07420c8c0ef83a9076605540ef86a307420c8c2e2849d1406043411c81530ab22734190814d0392072c0b641538392072c0b7814d985a03ac612410d8472073c0e5810d08fe338c5d8826d0eba1eac0a989b70f320534216479987520ecc0aac44914ee28a20a9cbb10eba1eac136847f0392072c0498a2b029a10b4224805b14ee30520a6c5590392072c0aa816f1941043611c81c9039604340a68799230e1dec190826d02a62afa3ccc14d039a07243e38239089229dc02d8c05182a2ec4136875722ea45943cc414d8392072c52780911465043611c81cf0392072c0e689cf138626c44dd826d04de338c59a84490b2a29dc602844f19be005c1ed83f707ce1e543ac87a7046a10bc07e810d029a0d2c2cf8a56966b07240e591870642053c55fc16d1929280e35185c5093a0e8419181df075e073c0e481cb07520ecc0e68cfb19ae33e461b847f1406270c4d88abf0026021422491d9172a10ac1fb84fd02221e9463f916502520b540f981ff0046011c5f34abf87520ecc514c72904c1280e501847f0392072c1d483b3039a1f1c0488a33166a098460485ef00b628a455f4b35839e072c0e68c28940711fc0e781cb039a280c4e78b351853004c042844923b20fdc00f804117cd2cd60e789cf0396293c1d483b304c230242f7805b166a28a6309862a8f3307c43cc8a288d471a8c19f83bd169219442fa8c32867f0ea41d0833e978b03a46344a7f8bde2f124e2c3a9076609840258a7e8d470e84614808f06460ea41d986a30dbe012c4e246a3874230a4047832307520ecc3518c61138b1acc13046a3997e17d41de8c33138a0ef40ef83a907661a8c1304c29985230fa65fc3a907420cec2bd80c2987f32fc61f81cf0392126c05b4cd3809e02d25a4c3a907422d22614c6f90dbe013c6144cbf809e30fe61c80fb187d1a8e0e481cb02de15ec3518ba68dbf07240e583a90742166436f433f867e16040614c29985203a46124caf974e0982630c04b195d30ce5e281df87660ea412d81df039e072c6308085001209740258c330be2001c2ea8cb398661944657c57d05a1326e8c4823298c3000c00283b30752096c00089c504ba07240e583a123c21b7c619c58114b9077e0ef83b30752096c12e846f1a1203b46304b4986722d2252fc5c1039207341de83c1024a049c178852894b72a8c6864439845a17aa0efc43907660ea4037825b03be098430985e6887317141e1806f08e60efc1d983a904b607441d0800b0e9e10e4669417f87be320c0788c9a80ff09b40f8406f80fe01bc12c81c903960ea41d0817f14b6030c52e85990671297606185c103920ea42e283a119a9296e12c83c314fe18362ba846788ce0f7e07b83de88cf31640758c9a82ff)))) (q (q (ReplayFast.packedGroup 6 0x24a262cc29b0501311e2a8854d09a931161f88c3f891e093a61dc1d3024e33340964c3781f63e92619cc33186e093a61cc5df1f5530de0e88f630bc2105c7cb4c3383a230cc7b14c358bc23e5a619c5e108363e5a616c4b5010d30a6084810710812f9e5f388d4931f269c4c7865f1245305e2e881d1006a0c6c60b4c258006001c4a681511141306e0e88e9501ea3b3a60ac555063a3062606c2a12439302e65a81ba98130d8419d4b0583a22c12602c5dd20612fbe0e88bee98070af481c4bf99da209246e84bef99862faa587cb0f208a41942718ece97d7074481f8acd1f812f162b68bc497cf238c0848872978b0cbc4a64bb98bb23bf25cac5e121692dfe85f82bf1dd92af655e90c709c23bba405c80b21952d960768f3296933af415c8fe8966b07441508b34968f074459ac35d04b52cbe18e8003000e022c04282a1006e4872593c61304bd2c960838136900b0c2c3be8659100918461b581d10c222c16152825c950f2c1415c8a86960b3c1415d8f389607001c6054485894210a42424abf86ba05ca55cc2411c0d2a862f0907a95372abc4804a998bc23b7252aca55205129de5dc901694e72dfc86d4a6f9fae159c7ec4a5f8006001c5324a5d800e0d6c6054a5ba1d2113c87f4a57948a389c1948dec948b0cbc1958dea9473074451c82431c1e11347094a399be611346fb4a1383a2250c4bb8693142629141258249205d284e0e88a39142641ba52ac5d92041293e0e88c98948b07446ff82431c2d28e671a8e2106563852436c86d1fb128de4aa89530cae251a519c5e118e528b602c805b11bd28ae2f08c789453000c00381d1010a28e40454a258bc24482511d047089e416a509c24121bd060e0e881829407074c7538ee705ba3c1a145c28b1489033e14b80ce93ff0e9c1d682cc93cb0c6c0a041cf824e04b42a981ce93c706bc09349cf9dca03b484149cb82de0d7c19d421995fa093a10ac2150432068a4e4c36d2481270e4e18d9f1b420af46bc49c3938636ec15f8d7e93870aec15c8d8a9377105c1ed49b987b612d436a49b78b0213624d9c64b09de1d9a4d8c3c10ca24782033c3bd001a07440a9822700ce105620a804292b71fc47d749598bc2431a436d00906563f92424c84910aa1cd44a948498ffe2124117873511d11ffe4258735120d1fc62f08fd28f8f17e424b476780de13523a9d21b243e11248f34751a35a07c23a1c4b709861e7237cc95912b6175237ac9b9049d01be0378c028dbf01bc52a46d580de2fe235bc06f188919f60378c348cab01bc4ff460580de181230fc06f16490a8e03782a285df01bc177446d80de11b230ec06f13c918360378b2e8b8b01bc55c45c180de26ca293c06f1459119e03787fe881701bc582425180de0942129c06f04a50f7e0378a12876701bc3a143af80de1bd21d4c06f10d90b3e03782ce858701bc16142c180de0b02159c06f0565093e037824e834701bc0d143a188ba0f6a19fc0510ca90b463dd861e839f0c5c0a441cd8d261d9a0e5c46307da00041ed41c980222e8a0d2c47f085506061dd87ee82ff118c2f9861682ab159c2164153801e0602086c05113c501be0a9806f188e01bc0768c8281871d440d2406f867e01bc06182d11819030e03780c307520e8408683390392072c3e3410d867e30e40e683af02aa05fc086806f01860c8419f81cf19e632dc5f58241017e08d44e587570eba46a43848b6b0852114c04e8d1b067b099c35941cd867a07321d7c155067e343a19ec011083e1832105c241230d07360bf833f0da905fe0aa810d00de030c0e481cb07520e840bf833902de00045a3417f839e073410581c9039601bc0bf816f067905fe0e88001001205fa19ec3a900de26c4061417f82aa01bc061833f039e0ea42e283b3074233cc19c8d0f05a2336c2938beb24a2303424e8d0d18720a0423f826d017e273a0bdc6c30cd5055603780c30392072c1d483a10672270c0b7414d829a46d2037c559067e07240e6846702aa343c03783df187219f4093406f867e119c0aa806f1a120eec687810d19e6073c0e585c5197e05ec0e8801724a207ac9088c0d081605fc23a85f107760ebc1d49233059905fe00b81e7039e3a3c0bf8d1b04920cf44e4440b802e079c22484531d1e346c0bfc5f10d6d05ee2338155197e0cfc0378d091a1e04346798559196e102c00a817f181a0c84350817b048227544e68b651a35102e19f8cb70b82073c0e59211181a0904205844908a6346c2f8921b0c3a1b0c27b440b8ab20cfc0e781c9085a1e8c3d687050de2018c119826719a60cf62ac842d0f5a1bc411987a30e0a073c0e481cd18722dac3058beb012a2a6420587df153505562ba8579067901be19f84670ab207240e68d0f00de013c0938c3902aa19f627e833f0df2296a0aacd1501de3162037c5c500de0f0c2398d0f021a303467985590392072c0b6815506421a840bd89d50c3a346a037c04b00de004c33e406f839e072c51b806f01090f7e02786de867f0cfc37c83df01da3192306c1cf039a01021efc33f136e0f7c3f8875309fa18340008cdd0ab226ea1efc9b70ab20cfc1e083af03920ea41d081cd07be049c09284fd0a4a0bd40e9800b197a0cec501860d137703b44dd4a038752285c5d28580937726ec61243df867e0f7c4dbc9b708cd27161e091cc936f) (ReplayFast.packedGroup 6 0x2be457989f906220314047803b248a04dc02b805b0e4e2bb437b80cf15ee183c20d8478818b01540c487310e4a04cc338810b037a2a5202ac14b08d500ee1b3836b0aaa27e457c83110dca1534579836d148212bc29a81c306c22ba41a2839b011e00ec06280c700aa06240a5814f152a06e4085843b0b462bea02ac7310df6471439283990f9219c41b985a1152a2b8c0598aee807715544fc801d15b212bc0c687330dee01542f18af680730db41b583671482070c1b08ae9068a0e9c1cd803913f2093c29a854d095e2be457986e5062200ec00d80e701ca015c0c687310df61c943388a95014e2b8c1b9828b07322bdc14385e315b100ee18886e509ce49140a5814f00ae11ac54a80e7014e06e401d8ae302162b641b9828702cd00e61d28555007112960c5818900b627f44e38039807205220a0c4a506d60d9c241836115d20db4520814f068a1cec8e2818902822bac12784af8aa215544fe4141868a12941b5836106ce2ba41b68a41029e1cec8e2818b00ae1994241814115de1b940e183a70a8a16ec25884a9095e271c5768af701c6183c289c49908e912961b5836709060d84574837506da29040a788d511ae0e9c2da85910b2a2bc45768605049e2bcc2a9855113f22bac088831103521cf43928d070036007c4e380e700e601a4005448386d60d841b38ae906ea0db4520814f0906165457684c1097e12d44e38af715de024c0d589bf0e7d120e24f836b06c20d9c574836d1482053c37281c3074a120c6ac87870a8a14ec2a48aeb15e627e425e806b193e2bb2241c49f15d20dd40a786e5038606ac24191c50f92151429d8aeb15e60b042628aef0126271a241cae906ea053c0d4834501d20622201cae9029e1b940e1834515e215043e485bb238a19940c480c113f905061b5836106ce2ba41ba836d1482053c37281c3068a0e9c2018af30906050439691c51ab206ac0478093138e039400d860515e215043e987c913f2128c01c8aea89070d9c1b5840315e60db45208591049e152c578414186ce0dac2018af306c22ba41ba836d1482053c37281c3074a0d140c4848315e227f42a0806b0182042c0a0871d138d120e1b3836b08061814579440386d60d841b38ae906ea0db4520814f0dca070c1d28345074e14ec201873b1ab219948e28513031608443c3805715d6129c25284a1138e2bdc57680e713a6183c2414513874e0e941b3836b06da29041b08ae9029e0dd4201873d0f8214ec2c88af1049e154c2a889f915d604441f187890a25100e29d86e5038606ac0d4808f0126042c08889c713f2039400d803915d6128c1f184030f3e1f342c88cbb15e1347633a86d8993f042c1b5836106ce2ba41ba81a90e7647146ac849f06da29040e183450b2a062c02d89c7098e131457b8aeb0dce1e1c5f3c54515f111ae0a781bb152905061a2873b238a062c02b86651ab20dac1b3810911ae136c4fe836d17ce0e941d38141029200e40158aeb0a7e34742dd86e715ee131c6249251193e183c23584789a3b0dac1b3849f095212bc5768af713a7183c17d8478828316f42aa854f01ce2be45758af3006e1b9456c8211061e2bbc3bf89d3050e2b8a060cae906ea053c1d28345074e06a40d5810b011e05140a0806b0b7a14d42aa8af915e62bac08d8ae70182271c01b80e315b2015c187818b0e62481434587898cea2bea060c6e515d20dd40a781c1068a02442588ae30f9247140c580c10f120c3c3ea8ad8993f27f40848aed0e7635648e2818b00ae039c01c83d915d612a41e2853f193e1e1a4fec9fd13f2041457849fd8212040c4fe4d1b821e0c0c09a4c998a82326238ec1c1094e024c2d4871c9a2b0e240de40338066051a55dcabb24a12b6e006804915b60da40424d118cf61b62243c5a1090d343e0e285490fa1033e25980ce9a1b343c68690cf04963842687d0531bea09248114d0d848609047174b2586122c92235c4db07ee11aa685c54f049d342625a92229a0f044409a4d0586b60e1c0d14d0381f603e47f149e1881a27841274d0187da1f6c15989ae99ff13ac1274cc58976331267ec0f719f703ac7634cd7896e093a509ccd71426206267cc2e1242533de4e1890c989733dc6258d94909b000c003884c99ef074c67082e51b7932d665a885096a72d4c8254c05980a40ea67ac63f0bd133ce2e6863f0c5533c60d7812499df173431f862699db12dc675c4b90bd133a616f8ce79f02140c7c24ce59f163d8c15d8faa99c7007c4604ce185c20b746d34cdf899a19ba509c02110ad25d646f8a1312e9337649a891f055e253266dc32d065236ba66bc01d004620b24aec5430a8e25722dbc8bb122221e448b80230b6d33560e98c21065636a2669c2dd05be3aa2666c8e107c6239265fccbf1262043c4554cbf8222044c44e488390fe22241f18882997b041c0818884996f3dac7b885031ed932d642281ef109516de42785b7121d32be19285ab195d32ce2a7863f049d2d6e0e98b5a995f0ca419589ef835227bc36c4ca18b4a16ac4cd4c998cbe0c2c3444c9583a20b22643c385198d320e7c580ed1d5131fe003806d070e272a63ccc351ec52236446862698db27bc8e34c478ba2311a634c3f30a3a17124f2cdad03a240b48608efb057230840e982f91ef60b74097890d13ca2142632d0c101da3bea630c93107c6)) (q (ReplayFast.packedGroup 6 0xd840d140a199823eba046c3c1077e15ea044c4b10a8e007c1848103253d01ae31b8193019d015629f83c5240100ee20d921e80730c2c346403386d60d9c1b0836d074a0d145748a41038600e424f85bd00662bc42c8806b0076271c26384c50976130457b8aeb15de2bb437383c500aa27f40a281490282006c618405586d60d9c01c803b138e1314575803315e2130457683c5098e2bdc37384bb07360d141d2836115d20db4520806b0b22127c0e180890b761f2c39b87bd03121c6c272814b029e015457a84c9152a02842be857f0d3e110a044c36b06ce00e401d89c70976031201dc03300720d9c1b5836d06c22ba41d283450736030401d808915d612dc062408987360d141d2836d06ce0dac1b08ae9007200cc060803b14822bc42c8808900aa062439987b1018e2bdc0468aef096a2bb402d85ff0e3d02361b3836b0119031e1a2836d06d60d9c0198361007203041cd8ae9074a00ec25c80c481130e6c1a283a506da0d9c1b5836115d200e401980c1007629040478089018b2bbc046c5a715f5022625a84b915da2bdc02d89d90cb500ee520806b15e216442de8089029227e401d86e717be2bdc00f84c315d500ee2de849f0386203c2dd805b0e6e2bb40c484bd00aa2bac047803b072d02265208af10b22127c0e1801b011a2bdc37387cd0b761bdc39b80cf01120622046c0bd15e2290426184bf15d60f64576808d078a016c6ec40c1817a0e6c1a283a515d229040358af10b2216f424f81c313fa05140a4801b01822bdc26184b9097e2bac1ec8aef15da02341e2814100b6304406285ba818327f41d285bd0292006c0a2810b07360d14574806b15e2164424f81c30dce031c02d8aed097a12d45758aef02821e1c3e68d590f7e1e7c0608a95023e2bcc1f1840109be143a0a0c5a10b522bcc08f8a94818f0a5c3738af10b22127c0e188d7018a03442dd8717238a062c0a5814f02ae015454a8af5023e2bcc91285a1091a2bba035caf10b2216f429f85430a6e2bac4fc8af3097a13142618aed138e2bdc06384a5029e01ac54a40c7937e1cca019c03906d60d9c0198af709862bac5f3836d06d60d9c520803900662bdc25f8aed0b2a131c4e3805b09722bbc04684c315d616f424f81c306c22ba41d28345073600ec06287b5018e1e841e184010a12115c1f18af508fa2bcc2dd84cd17b6004465840c787360d141b3836b06c22ba41b68a410072127c0198af7098e271c25f8aed00b616541d285bd09862bac01d80c509722bbc0e184f515f21b942dd82110b362bcc2668af4818b1cdc3b1818b01960226047805480670d9c1b58afb06d60d9c0198af515f216741b5836106ce2ba434b837706da29042c586e70072127c0e183a509062a5436d88150fa2343c29d89f900d62bca019c0390b7a0db41b5836714820d845748af900661a3c36386c515f60ddc0448aed0b2a031457984cd09ed022624f84c1096a271c57782970b4e0222019c36b06ce2be401c849f0066130425e84b5138e2bac57782970a8a031c36585fb08be18d42bd87d9099213343df8af307c616843c4850c818f0dac1b38039006612d457784bd09822be42de836106da0e9436481410af6160427784cd08ee2bcc908800d0b4205244fc80c715f505061b583670066235446b84370cc500ce1b5836715f200e446a836d1482235c1d28aed0b2a05040b384cd0af615fc0298afb031a16bc2a2854909062bac4fc8a95023e00cc005418d884e13341b6836b06ce290457685950dce00e42de849f0386063429483e109122bbc2d38480831b0dac1b0836715d20ddc1b68a4115da16543738039093e070c339818d087a2bbc2d3923c831b0dac1b388d711aa11520b3c6c906d60d9c57c8af315f6031629d86e70072127c1b6836b06ce29040e1836115d20ddc062414186d618c436585ef0c3500e61b3836b15f20dac1b0836715f60db452080390b222bc430285ad049e15442a989f9018f0c445758af30cea2ba41bb83cb0fd247e48e340c58b4619d43e888150fe61b64343868f0ca61b2a01cc0390bca0dac1b380c515f501ae08f806a818b0dac1b38af906c22ba41bb824f018a18142a98af313f2168c33a91c705b205c2062c3a706d60d9c0b38aed049e031c1b08ae906ee00e45758af90a8a03141b68a410386235446b814115e6155c2d18675247a471c25184b110222bbc4e392050d160c3c56c8037198a03940248073001505061b5836715e2183c1b08ae906ee0db452083a5068a0e6c2a789f913fa063433b8ae705162a540a785ab02821f4c0d5801b003e023c40089c68517048c17b418d86ee05c43f487eb23f247148e4871b031a2bbc57a80571a11059e12780c706d60d9c57c803915d60db452083450892059c2d585a70b462a545778af30c0a153c57889f913fa0f141458ae70cee0f5c78b428b8e0e1e0c054814b138e007c3e9416786d60d9c01c8aeb0952093c1b08ae906ee2be42a280c506da29040e183450b761e1c39b91f9238e19d433b8af315ce18142a7840313fa2a540c4814b0f05031e127803906ce031c58086470c0a19fa063c67306d60d841b38ae906ee2be419b86cb0d1e483c36b854f10222a4c4fc40c586ce0dac3728af88077006c00f814913f100e6127836706d600e44e3836d14820d845748345073614d42a68555095e) (q (ReplayFast.packedGroup 6 0x74c0e8868f0db2204490283771ee23dec7b1829705ae32bc4a485df12a60e5e29d868886ef074c0e8810f02360b74430901b1cde0e5c48d429799421b6440a874106f6074c0e88f711ef63d8c4f781ad0296023c136820104d20e5c477426983a60e1c2da8338840307441ad8339073a0b2208cd20f03a6074434788ab116a11ac17c889d06fa19ec22a88110e4a0a5c08c8201108632fc29e83030b7604d47b88f6304060ae444a889b0632301a100d20f116a0ddc453846b052e0464455868f03a60be444e837d08aa205c33d86e11cde226c45781d305f2227417f81d1191a3dc47b182b515c23dec134823b0402226444b8895063a13a2457c8ab03a60be444e867b03a20b7480d83978572063208cc8ab03a60be444e867b02323e2a14bc8ab0d1e22d490781d308d60be444e837d08aa205c33d8377114e1b842e88003000e17340e886a911422d5465f88431cde226c1a382ff055e348c84390c1207a2b84141823b0402225c44a8611072e00dc457829710392d5600380031142074c17c889d03a23e2c157889b0a23199c01a446b916a22ac2d1920f0ba2000c00385cd0d1e042c61d812d024e226418b838115d61aa445088b10cea14ec23588110f82144407d90c1045e225c29bc6110c510dde45a88ab241e17440e985cd09b6135429b83770d6222b42658b5505f22dd65d98aea96ab22ac0e9812d113a19ec88590a905ba3e9229bc8b5241e17442e685370d512bae0e98aea8a6f22cc26d88ab0ba2074c33488b10cae19d429b8b55190e04b25aad11303a642bc17c8fab05ba227229bc1d3024e210c17c8cbf1f550dde2e884db09aa22ac29b88b5241e000c0e980070d1e1a844508377116219d42358811240a1c9464c889b16aa049c42182f9197e1e2c1888fa509c204ca5aac4db182d14fe29b853f12bd2c962c8858d11012c664e48892852b23bc45c8b19052a0a34481861111a52c664798c5311712bee07d851095f3059463549ef99420e0c4f74a8783a22a1c7688c0320d52bde31f8af6946b074451a453f8a7e14e44c04af783a60f643ce828115eb124c1274af3984a055c0a788ac95e30e1c3544aef871205ac0dd4aed8d8619243344aeb870a0bd256ec19909fa32fc08d88508daf16ac56e86d680ab16ac02a4ae987760ef425e842495cf0a7c63d4ae38a0e0b9449843dd87ba0b2256cc5e11f192b1e7af85e11f2115ce0b88549252a04ca21fc5f90ae610fa4d7cdc7049239c23a6c463135e154490d46338c660af415d8dd0883f193c26c4047958e3da43a682fb083e054c3ba822700f239bc0234755809a1d52563c5d917023dba55ec3c11eda03ec7b34a9593ea114c05f87a30e0a310a53ec04901a63172376c26d0dda2ec253ac2df03e529b636184748e5b10243964a519c3a17cc2ec8e20948b03ac6f54a41816e294405c4a198782193c8f449fd800226ca4fcd065057a40da3e5ce9f0f963aa226ec4dd1d4e3e5426f8fa289bb137475184e31f2127667b08f59057a3a5226ec4e109ba3a7236ec67b0db91f9605481bc86a70d4c58c834f16a90d4e1ab835315e11dce184835102061dcc0c447cb8a063a8a2b0c7cb0fca15824e9c9c506a2042450c830909cd271633081090e5d26fe4df89c50b1e164453a49c5937e29b42cb8b9e937f16342c9859514f9269619a86a893470ef41df80a90939235e0538d5090170ae415f8f888fd718c44e147e98c1e11c23ecc103020a245a3e6ccd31d351f2e2a18b2480ab12a42c680548f631b84645471f8b1a14fc3e687b10e3d1f2655e880b21b11efe7818f0709ba3bf23dececf1e660aec78146dd86fa1b72319cdfb0c66388a3dac6e10b4619ec91e47a18d421b3a36cc3830db11e7e2a683368f1316f4295476d897e093a22ec45d049d1d8e2f285eb055208b239bc051081612341f641dd851e07722b7c56f01091cce25b84c5016d1cb61f989b907e11c9e00a8bec87ab13bc32583d707aa487a38ec519027604aa286cabb0a1a2b5a38dc0170c391c5e2a9824e8df7145412746e78ab22a8a34fc80101ca130430d468d80922fd2343c651138919c62b5856d21a9199607580f11d45198e2de849c80d30874034465b853209748b5825a8c6f2bf412a824e8c6b0ae488484df21d5101e1a382af080e1de419846318b66080c5874399851a0d3c1cc45ff8aaa154c2de921f08e516ee1818113026513a61c383ae8897040c1a8844b16ea06220c9c4b5049d028e00889a505f628542a584e9049d01a60fc83bb083e00443a6804309822fa40518069032516d61cd83a7050116be32784d50a2e093a2d6c45d19fd166e0ba854182de14361af81968a1312ec12744e58aa2093a257c29b045a0e7414042cb86260bd41cd82ca894b02fc22983aa890f05bc68a817289070e9c1d682ca890311348ec44138a3a104c1f9447d8cfa135a235c5a31a3911562d18d10887b35640d4440385520c540d141dd8bda01640ee440184c22e9c12d43d98bea18a21e9c4a3090d08260e28591020a0f4a01cc65f007100864d1802104110f2e8e3876d04e10e5e18e822c861f16741be867705b31b6416c868a8517165c1ac818a842304142c8818683270a74071418d99a633e474b41679bd229146f641498c2e2b1c30d414181da3f9a067cebd0bae3aea063c5df21ed03162a6824e8183) (ReplayFast.packedGroup 6 0x4560e9920f022e08044cd8269029e0464100899b07060454650920f0d1e042c0968127062e2bac14b8948829f0464100899b0706045c08a8ca1241e074c3478c2105be24c417c810b024e0c5c57582f512920e6c143891b068e0ccc0a5814f24822222143c1d3062e0bd41cd8c948403045c08c920f03a61a3c14382cb05f2049c18b8aeb05ea0dbc1cd830b024e08040858ca10a22143c64a8779068e0ccc0a59240866706a45f283328a1f1444003816d0a1e053c4498675111d14464ab867512a5143e7ea85031fb10c2e0e9920f05960be4093831705ea0e7c1cd836f0b9a174457586a918760a1c08b8119038207443478bcb09aa143c372867512ae242c28886670d861de412e9241068e0c2c4768893050a053c3bb877e8a23483c0e982cb0db20be2287d20f0ba20b2c0e982f9024e0c5c2e68aeb0d52332412782f507360a1c08c89530a1e16ec368450f979607444049241111e053c4ad45098bc23eba165c509022d0a1e08b920f03a6143c08b920f0ba2074c2e681d1187604b4093831715d60bd4354839b073e0a1c361825d05950a5e1948297035110f64ab890b045e23b2165c53b059619d44ab822f12150b2e4a9822f120d0a1e0e9920f025a049c18b82f5073e0dbc5758c3b0216045408b8119194207040e882cb0ef21444116843d0dc219d44a98907119a0ca4143443d8382255c48589a911a20ca43728287850e10f46294511822e483c093812d03a607441658779062e0bd41cd85cd0ba22bac35486d10402045428883970a0614f629e82b905763c8229ecacb1d951446093813b0dad0e5e0e887bd13f2074415c87bc822b045c90781d303a204541cb85030a2204b429e82cb0ec240dc8848f03057e1de6492867512411d869078117022a0e5c288812d03a614f436cc127062e0bd41cd85cd0ba22bac35486d119921b5e2dd824e8d43234433a88cc8b7717440938cc909aa000c4f481cf0832322229ed20f022e04541cb8511024e04b418b8aeb03a60bd41cd839f0b9a1744354850303a21b0c12e853b0a7a407c2ed90bc8a7b049c2e88003000e07442dd9039220e09045e584d51992093c29e8e208b77049c2e88003000e07441218249206e37c45e584d51992093c29eca4301ba073a29dc8ed0cea23a2288c5030a163e145e58f4b01d63a6a1cbc115022e483c0e983970a1f0be4284c46b0a0319d433c893c88d726a433d8938872f045408b81191942483c0e98c3b025a049c18b82f506de08041cb8433921619d4483439783a641f485b810b0b9a09b40d68e7f0c5e1cf4249824f0f8214d4287837781de3bfa08ac117241e17442e6811506ee30ec096812711fe0c5c57586a91292080485b822f0865045608b920f0ba2173408a876106ee30ec096812711fe0c5c57586a90d6225242bc8397086714dc4724397845e42ec07c8fd086ef0ddc4cd41159336045c90785d10006074c0e8811506ee049c66485530aaa04ec60b8981243e305448d866d0fd623221bbc1d304d30be44988677132d06867bf85e11eb1045608b920f03a60e5c08a8c3b05f224c40d081d3175639d20d0c68f0232266c1cb8115034220543a0920f18760e0c65085d10b9a0ddc7c181a91546052c2ac82690d610dde90781d3022a30ec17c8931072e457c08c810f028a218208ad20f023223fc08a8097012225ec2848836822b266c1c18ca10d1e04540858376872f04649078007011e045461d80bb0a1202d208ac99b070632840e9868f05f224c408a8377835a0a5e3a088150db50a5618c8a34822f04649078117052a04b47c58115052d0d5e2638626852f045c9078295025a3e2c08c893115ba0a5c7f58bcb2216141410090f8852f483c08c8117052a04b47c582970d1e24f44988add0ba2052c502887b02a224d43508201127643e42cb85050a0210cc885849f06633324127429792622b742e885cd0d52249c10090f90a0a442c5e58feb029e272443d4295a41e045c86081d3210e04642e885cd0d1e0be40858c3b024e0c5c57582f50d520dbc14a814b052e053c61d810b2182074c8438ca116321b6440a8741035a09b44e48874852b074c17c8127062e0bd41cd836f15d6042c65089ef0352255c39d8c950ef224941a38330822f174408b84d5241e086607680fb1e6908061f98555043107be2f09128822f0464650920f0ba2173434781ef022e1aa4100812d127a24c436c8815102e47e43a08c65124e0d5c56e8e6f121a0d1c1c186e103820ca4524808f19760bf418e915f15c209ac14a4357995e3dea100c119241e074c34782f90216049c18b82f506de03dc100429792ae23cc13686d6840332844f781a9133626a439e853b0f822bea08bd20f022e2dd4096411783de046490781d30d1e0be449881171942074c17c893d0db220543a083831ee23dec4f781ad0296023c136826911e107be08c81c1241e074c0e882d506f604b414b899b02363dc416b8377072e052c0f788ed06ae3394100892486af3dec0e88f63048608ec647868f0ca611ac4d5835719221aea0f7cf7b03a63dc400381d106ba2f1c1ce839f070e096c48581ef04da234472b8ad5243911ae0e88f631ef60d8436183391f520e7c1218bb6872f266c65081a90e7a48142358653072e26a2235c1d118723d8a1bbc5d10b9a07443548957055e144449242979942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0458be513a6208405381c311d2223c02f89728387000c003808b07ea074c33a89d30a6a1b94182853b11c221cc46988df11da169c0e183790942165491e453b87ea074468687b11106155429d88408f63070c1aa805f12ce23dc4bb85a706f20a143d84be5927224b449e887b11b224ac5d5c6e50b4e12844014ba78cce274e6f282dd1c49261616e89ee8cf315542f2450f8ba21a0c2ab850f0cf22e9a462c0070b9a09dc64248bba41e22ea3ecc9d90fb2213a45dc11516ea093c01d877d0f8a06f41c789f8906719b45d947c582560ed409e477d83a6303a34fc6730a0211aa01dcb75007616ec01d831d0bd50c7e509881f19c6211201dc31f022a0e74406803b062a1972318c1d3184216cc4a388e3045e23ea18fc03b16ea2f9418f84e515d90c7e0e88035022a2e0418f458b8c1e179a225c85d118a0074419431f88962dd401d8bab17ca045418f824f0efa000c0e980070106162c0d78be88b170eb42e684230d3d112e5ba8bab17ca045418f824f0efa0e8c2a88bcb02960e941d685d103a607440cb863113b2112c239867f05f206bc3e288210c66375a225cbcb03a215444ec87bd029615e422588c9118a132c465444b8aa227644e9898110ba238c442898503ae162c60d810b089518c60e981d11242213c45d88d5122e21e431883550fa51df65d5831f03a61df45f4d20f05f1274e0e981d10c62108c4e1477d9756179c08a81af021617442e983a5075a100402b8be516ea093c2a88535029600ec2fd8003000e18443098acb137e0bac00d8be70efa260448d89d311112f9e427885d10822714434477d85fa04d43918b5f238a1df443c8211122d1df6225888f0efa22425f2cbab0bd505ee2e8817a97572f2c01d811500060c5418c8bab170211ac3618bb3237613e41ed8bdf8c1e17925d9c12b0ba21a0c5d38bb310ce213c42e88510cbe27645014bb3976624e4486892f0cbe041c79f4bb383a607440898f710f9a33943ec8878974f04ac4cb89311302246c32f8c29140519e629d8939121a24bc32f81071e423a9c2858f3e8a1f04ac2e8868303a62184433884f10ba214433a865f0cf245248ac85050a1d144e7cc8ce517f900ee289803a96ab0fd40e9867503a2199c0898f991ec63e2c5aa87cc8a2704545d38baa80770e945ba81150ba200ec2898313049e2eac5d986d0976f02a45844bb38fca19b2543c7e5049d27666148cbd10b9144e095839d022a06f44ec80a70a2627e62e6862e93b304541ce880d0a2629c45e5812b16ea07441d283ad04ba000c003808308ea20842e8868308d6379407a8e308fcb15442f5451383a200ec001812b073a04540de80a9007e001c1d283ad04ba020c0598b75049e174434181d308d60e8c23c88211c1237946f18d6f025e32d201dc39d022a0c5409585130fca0fd400181d1074a0eb412e8007022a2dd418c85131766022c18a812b0ba21a0c1ce824f101a06f45e58a7101a611c401d841b08162edc5e68a870bb60e5e0e981d113b20e5c8078ae3206d0e5e0e889d903a60e5c4fc8ae31d852f360e9891b121a199c33a49f983a607444fc89d9057a2b8c80c4bb783a227945db903d01f6419a5dbcbb70bb62a1a5dbc3f511aa2ff4121914497670eb411580e68a27000c18a812b0ba21a0c0e883a5075a09741ce8b75022a001c0418bb3037a144c410846b1c66176c6fe4bb3800e000c0e883a5075a0974041839d16ea04545d9847514e206e25d9c007000607441d283ad04ba020c2e88683104211ac71280f31bc92dd65ba84b919dd2eae1d2839d0ba2173435486a702d60ce25bacb7502292e9e5c089c8956b17442e683af05421aa41b581a2910307441cd8ab49043220441088de973f074458a8dd4970317442e6815f02ba1ac25bac1d30b9a18a43138493071e12dc140829b0bd114060e9838d198d11ae280846b132d2d5615c8bfc8a0314044cd867712612c661c68b5a8ae70c442b948498006001c4244739803a1ce2516c87311aa040c4234821910220844394881910201645164881903601744404b1597f209041218dde95f720a4157882a959717442e6815f159528b64178821945a017c41049db945a276a56ec821003e211a56ac1d303a20a9c01b822c959705743574aa383a220dc4108831105a0f8c686453b822614ea521c299054233b467944218c7e17342f285e7084212dc14d862a880f0dc42034a3585b62c52242c4850b0e2f32502c493000e173405c84c70c5527be87c85052215108631f81d303a2179c2f28421045927a62e6862a903b27a444c8095103927a604b8093104526a60e98f7b1ee209b472b495b800e02d425d80ba91a3112469448af8b16161c44048978b1e164c4b448958b9a12d425c86168fd70a7414047cba0a21f062f091168eef17446648ce701da1f2a3b0c5d10d0633241f980030aa6487c0e887611f163d8c7d28f970f96305c26f82b9122d1d862e88cc90ec203d489f47618006154c90f85d11992074428286d983de419a36bcc170cd919d665b86752136141485446758a0e142c84c466785be0b9467345bb8aaa093a29dc1d3196e33a4619450f9f120b7c7d543339f4a0b7c7c2430b8ba21a0a165cadd197e210a14bc24f050f155409e4269982a17aa100c5eb0986179a0a7cc2105be3dea08ccf4705be3d5208bccbb1301) (ReplayFast.packedGroup 6 0x5ec066c0cd0bd505ee0e88a2d1b12176c6bc40d182f6074401a80d082f700ec2e686c315da2e7430c854b0ed903460bd830e8113070c00180410ba617440e981d1080201661d284388043016c0e1800300820b6408a85d30ba2074c0e8868f10a2215c40c884100b2211c12f85fb0112213c17f8351004210045a383a50d8e214c116886906e2211437186bf05263242010c28305420a641528845196a0084432408983a20d8c0c1825a80b3215c40c84b11082000c02082d900b20224066884514260c0406840cd83a6074418c81830459022640c884100b20a3c11c88570962000c02082d9109e0224509884506aa48741ce83a5037631f4433808f10a61b9406686f7034d0d561d3829b18fa213442982af1c190c3e001804103a2237446a8add138503465ed80d0811307442c98d690572359a02dc14b0386000c02081150ba617440e9868f0bda1a3402d8c1905520e9418c840106aa02244b18857125221fc416891100b2040c3bb85731ba5022608a81c30d1e052c2f6868d00b6000c0208c19063217442e982a9074a10041aa830f10ce20f444785ff12420a3c044430f822a070c00180410d1e052c2f6868d00b6306417e83190ba2174c15483a508020d543a182d90dca151439a87b11032213c147840710a605ac431830f10d51ec60e981d1003e206c41381030eee15cc6108dd304823b0a3bbc1d11bae3b1c1208eec8ae70b7416f85728e872144414887b121a040c3fc47358e6a164c2a286e505b215c440c88410962034239ac1d303a230846ce82411ad5164e0e88d9f1b5609046b6457185ba0b7c54e4355800601040e981d111b223a446e8a2d11aa211c56e8d791af635fc15d82dd0e69016e001804105b2074446688bd1182211440f88710dca0c4400f84b101a222dc02d825e81a3074c1aa828f00b203446b58a351ad9016e2fd86110c26233c461859306b21afc02d85708d1b070c5f145ff83a220f4447805b00b225cc59388e88bdb070c2f2455f98fa1ac229ec4cd2375143e191862a8943173431344838986189a0efc9d90fb221e20e1c1c30075045601d8115038715343a1824e822b00ec09181d3071a0bcc084c3150bd500ee08a803b241e1df424181c316ea093c0e884a1006a04242aa8551076a20340ef839b2482143a250c1150076483c3be848303862dd412785d10b9a0744250853d0d8a31f4164866d0aa6302c24c8aa68a7b17440e886690cd6154c164839b1019042608a803b241e1df40e18b75049e0424250c7c50b9a27cc0dc41098ba2173408486a9022a00ec907877d03862dd41278389154a04f44064109838604544e48109071228c2084c3f3241e120c5ba824f0942155c09e81088943120c0e185d10006173427c83db23ee1ac2241c1c316ea093c01d81150ba2000c00385cd03a2135466484ed241e1df4095880d154a0e6c1c7862908d61aa492086d10c5e1844307808b189a20846fe85df1c6d0e8e29e90f70abe40ca19ac1d1006a2184433884f10ae21a442d865907c614f487b430b9316223c41e88e90b2217b2143d03d0bc243b20efc5cd0ba204540e18aa50d6206dc5ba824f0ba609543e39224838704545c081df16ea093c01d81150ba2074414381c30aa22b94336920f0efa11ac5d941c3822a070c1f9828706160cd4054803b03be000c0208397981a17aa185c03b022a074c0d8830a850f2dd4127855507e62f2c143839683bf2dd412781df050e04540ef81b10076074c185c12b241e0bd20efcb75049e275c2508b75049e00ec2e881d103be15542a8830b006a0b2436286688617074c01d8115066a06cc1798bcb16ea093c2e8866d0a1d077e0e9803b022a128419a81b305e60c2c25081c3022a0cd405481de83bb21ec46c8929125e20a425881050b22007c0ee433583862dd4003849d0af2121a0efc11503c600ec3be846b0bfe2dd412785570942070c5e58003000e0744041804113ca0cd416483a30eee120c7b18f8b03be3aa2241c4830d191dde420884700b22062346cdc301f636f2241c12f1e6a03ec78443a3890637946b7812f1bc50cd60018007066a0e8c363817309f234241ed45ff89422f2c1cbd20f02132dd412785530ba2305c3368003243e00ec08a81d30efa042433a8761072e1dda084c5d10cda265c49888891302246c084853b8cbe280a250cb8102290e5e0e88bcd072e0b9457187bd057e18d4497448383a621844288305974e19d216cc1c7038a20620e1c1d3022a22ec0d9803b035e0bcc5388bcb02962dd4127853500061a3c16c830517020e8c0d1868d03c61b0c53681c3132e22244cd897b11ca2eac4b643a38ba2173436289a4860b0b642e88115117606cc01d88c503460dac1b1866a85b300ec2e682d90c4e17442e68611054a0b3c35442d983a6045445d81b3007606bc179846b16ea093c29a868f0746265c498899b12f60c141be85a705b10e8e08a88bb036600ec00385cd074612842418ae70c35120e45d8003022a2e0401d81b30746128434681d10906074c0d782f308d617445388b75049e17342ff8bb30aa214ec2e18bdf0d4d14ee2e885cd17be1aa2250c5d10b9a0b3c0d186c70d510e8e08a8b8103a622ec0d9803b035e0bcc5388bcb02962dd412780030d1e070c23884750d1a297c90e83a283870fd40e985d10d0619d423585350006)) (q (ReplayFast.packedGroup 6 0x18a4400862f0ba208ac0d183610f3e1006353830f886211c202fc54d0a9616f42e88003000e020c020830f18320c543cf81250d0211e402f82a512d10d5e00385cd049e0d5c20084fb83a613ea1abc49306ae061227fc05b0842008401d81d3000e17342a7831d0ee20614659862909f70e1c62c405b80760f7c2a6854f0b9a174435886a9000e00840b68421022a000c02d84e109fe14dc092851b0a7613ec2be453b804200ec2e880070b8210c4098453796b60e6c14144ff807615342a785bd0842045400180070b9a298c28b83a10faa15f418a862f093210c490e808b01c201021efc24f07be0e6c1d38af689f7000c2e88767000e17342de85150a2e146427d851b030e1fa427f80828a37074c17c81d1006a000c003808b054a146c4a342a58006001c04581d305f2074401a82a500be2364474853b11a9017e0e982f903a200d43bb818d121a21ec02f86328a37238c48b892f055e1dda287c003000e022c471888512d2017c5cf44fb8b7a074c2e6849d0c5e16d414144f383a200d40e18eec89c7135c29644e1875a0a9c068446d8dc61b944d34421807617ac2a6824f0b9a001c16084c300421ccc315915f0841101e330898e880318a425c862e87bf04542e885cd0d521b4431e8627096a186a1d0c5d10d010e5e1b681e286e3074c622851b0a3a0be21aac54d0bd5016e29e805b0c0906b62d581ac86a30afc31a42ff91c623ec453892f10ba262c4c8834f050a0dec33b86e502b10bae092889b121a245c427810f09b90a960e88035122624ac29d89728263153c34081250a59045601d8131022a1534262824e822b045409882a50076037412785eb04561e7c4408ab4854b17ac60685e5074a0cdc5824131807604c42a680030a9e01042f582998a9a30343cf85e5074a2c12098c1150472008401d84fd0ba2074c00385cd03a204c4308836b030a0a9413382990646097419383870d8611ec16086b1188a17a42ac86f503fe0bac17f875106a2326c2ef90d086a3177c89b42ff83a6308464d85df21410bae0e981d105d61d446108c9b20250bae0e8904f1936408a152c03b0b9a18ac108c2c10bc9061657a80b682630454001800703a2093c09884bf147a02141b4864304b904c612781150042074c00385cd026222040c284b5016e143a0f1c5d10b9a1a9c57c86a8830b001c0e881150262000c042836904ba290c12741318b9a11b430b4115804217440e980070b9a074412f81150c2618540c28131049e225405b862b15e20c8a0c2c1310309069e28d824e830f1b542394185822a05ee260824e8263074412f81150c2604c401d411583a2097c31d811482c720744528831012223e208ac03b022a093c098c54d0bc904560e8825f0ba2174c2e6861706d6290c2004059913e20ac04888f2804300840bd8059022a31243ce411582c601640d3817b022a00ec2e88003000e16f42a781e30aee057c0c281b10262022c175821107bd00e63919293238a1fcc0c38879111e00e4442421184562ad2098c5d10076045402c81a703c615dc0c28057004201e409841858d0214b2098c1a703c6057c01d854f0a960744001854d243e016453885bd08e22bb401a81df0bf615dc0a5853502f60084347810b042220043f4801b17ce04c43918b5f238a0612108c02102f6078c0d882a900b227a20f1c0590042173446b862e80b305ec0d38aef004200ec2e88003000e173425d824f01c201640db88d7037614641cd86a9248247dc29b808a80b3000c01d802102f612ec07082c10daa093c0d380070b9a15e40af86630a3a01644f386290c221fa404541a782f6008401d82ff0582078c0d388010bc9078e5c082a4834f000c01d802102f60bfc25d80e101b6069c127854f07be152c15285d1000e121c0b9851d06c20b3c24e8319080a19b436841a783c60a92070c24f0a9e03820c2c08917ce077c2e88669034e08441a98185110908460e88b0f0f92084411f88791122223c32f86ba86171efc27084e321cd0c065b790ea85ff00840bd85cd0ba21ac41c482a913f1038607180e1054e0f7a154c1d30fd50a960bd85d10b9a06ec1c486b085071e7c36841dd84560f7a0e1c1d11d8a1f245428916834f235442388eb0ac2238a0bdc02101521734053862e82c7008412784c5098e1792010c03b0042153c099c24f038618fc2f2405983c617442e68aa50d5100860e180030082033401081c30076174402c836d026619b436881630f3e093a0b1c6430bc904ce01d802100b218141b681c3032e000c0038133183e021a099c6110bc9016601081c31596016202dc54b00b50166001804103a6074492083a700b100860e180030082001c0e88021010a020c2f282a50c2609741d28396811317440e886690069016e2668163074213ca010c0210386000c02080cc804317b4001805b038600ec2e880070b9a00842a5824f097212fc22183db02c613ec33586c50abd00862e8866d0042022411c811503860774181800303be1ddc0bd80410ba2074c2e681d102660e6c1ce8389045a1aa4368860f104218cc2db413380b606e408580890472008408a81c303ba077c181895d02661c8c8e282390616000c3bb921f03a607442b9818395323b0a0bdc1c30bda0aa42f540d18006010460e40898386034404482a1054a17a2068c1c30006010446e8add01a2) (q (ReplayFast.packedGroup 6 0x843dd8865933e1a4c4d0485b903a00842e8800303a21d9c277803510b220f426c841d10d2219448f89150d2a10a449189130d9611a4302416190fe20745bf832f10b6058243fc02103a22fbc80f480b83a200d40018007121e22844a4885502223a6c4058f5890f32074010806d1b3236ac6da88438b022f1220cc84310b2211c20c841c90e7159c2b68fe48833210c42c884701d610640778fe490e3107440e802103a200d44348865123e159c2b6886c8833207401085d1000607443b383b1083a00d44328869123e1a5449186cb083233fa434c41d103a008403682bf217e2f145a44865903a0084036894d121e15b442dc2bf1fd1211e40e802100da07447f190b9065e25342db83b11e0200d4423910090b300842c04847857e243a422c1d1006a008403682650746243a421c1d119fa3ec2420c5df1e0d20f640e802100da07447d8901f178a40d220ec81d004201b47588bc51dd90ace00180070b9a1c9c2328b7d088a0acc20e848c906317446648519103f302c093481d80423fb401080eb1e15206e32784d70cfa107a409c1d30f8d2036406881316723f6a409c32b0652402a406d0bd22220cbc7f347fd84821bb23fcc4c3049d1fce55491f4839712e426181ca8c3713bc40482c107ad05fe2f9817f187a186a343c41707ad1236246824e898f131c05c4589802a013468043638bee110c245824e80e70084343402d854e1304039802d01cd099613290b7155a3f52132c2650fd60cbc87d42659fc20cac800426193fe0d8c130419d815201020c5cb2b0ffa2b0a0abc3590b12055c0ce826503151fbe23280530b351fae196832921a51fa61508b3c88bb0b04393443f88ba10fc66b83da8fcf0084919460d8be6014c30684428fb300844d8441988d2106469547c78c9647a214ed251009e287c05b829d23711ef628e824e8f6b11a44dd441195fa10441f947b18bb23eea3d0c0fb1f611e762ec90388f13176485e47778bb242923b8c5d9220d1256140862e890712543b883f1092a17dc2414771882212541f8476d88be093a3aaca690e8b1d14197832b1fbd1d168f98fd28e8703cc77e47358bb2175c2ed90488e6303bc7824723a16a39f4136907a855336ac6b9826d1b450a0e1548dc9050639a2208c411049d083e2248b6a841b083410781a285df083410782ef0dfb0b1c0d144098812146a35fc0d315b50a2e35f86fd05151c4618881348313062454987308def0cfc24c8a1f0afd1bd684a856721191b9e5b881728dc711fc56946d185be0cac0a646c389fa2f222e0c0530b811af640483b109fa1b9a35dc0210fdd03061c380c08d6314e43da46a9877a48e201bc02d006e213c005468d80f2319a332c5a90351131602780ba805f00bc26280e68cc33a4c8a3847f22a5195e2a6852a855b17bc1564215842a07e231ec57b02e918d62ec8ed08c67412c2ec906c8c3f17e4564461388ca04322ffc711013917b62a781e08b6f16dc886856d21f916de2b4856b220916661c480b48ae700841de8b4c82cf295c0b38e0d065a385a2a1c813164513ce2f385eb098610921e5c381079508262a1820882fb0c0c0be434d869a1af21ccc4f909e50c2e329830a823315cc08c4307860e0e622c9c5ef188115ce0858ace80bf136c02f4561877e2e2a2afc3870c3d06b61c181ac8a7f136c29f453d877e1d5229dc4bf0fd114de07c866488ab0df422a451b89360fc2287c3610f4113fe2a882c28683191c334836716010b461a0846f04b206fc51085e323de0b42270c25f05422ca223cc26d08fe1f9c0f842d18de6005c90d82d11d1d10863a281f0880f1e2430244018bb63ca21efc38f071604921cbc6230bc9045618c82c880ab0454421885710ba4834435805510b108fe1818311127104ce11f8ae080773f7c2f08fb0804300ec09980210ba2152c33686690d8a15340e8833997fe0b22154c9af0482090c6e542a5859219b214ac5cd0c56131c0b142838482092c73c41e387fa01aa02dccef049d0086210805b00420a920e2c8d5108e041c471411583820714421405b83a2016c01a803b0a96153c0ef8295022a0e7414181e2822b174401d80210a96074402d80350a9e077c14a92411a4a045409881970a9a10840018c190082036c2f281a3059e188c1c84115822a108401d85d10b9a0c5457585370d5104560e8805b006a00ec2a5854f03be0a5421085d103a6173453183a108b20c5414882830d51016e02d82950842008408a82a586ae0f7a14ac39b072d045601d828300b617442e686a70e561aa202fc407131e195c490405b80b61084010835708020e1c02f831508f22d6a02fc4010076008408a842100b60a5427f83570a9a000c2de86d500be0e1c15480ab09c2152c2e88007026217042cc8339074a48740f0879f192e0a94287440180760084210805b09fe174400385cd0c5e100424d851b073a0e9418a8339024a1a042cc85328a3717343178401093200ec01081150842016c14a84ff06ae153400185bd0daa017c270854b243a07843cf8c970a1e0a94575838508f3298c65442a58ba2049434082a488031734317803b00420454210805b052a13fc1ab854d000616f436a805f09c2174400380e3011611e41cd879f0da2100223cc003022a001c210803b0042016c1ab854d09fe13842de82950daa017c071808b0b9a) (ReplayFast.packedGroup 6 0xec21880fb201110c621880f31ea510c62b38d02879f00841e78a6f1fb90f3e338802114e50f26010858300760d8c1e4832d21ae436c7be8e7b0ad2066c45643c986c6064401085830076074c4368fdd1e923f5c72d856705ba25fc4568935012e116454d43638076008419482c381f621b20c8c0210b0600ec03681d3162630844a6832915a102b601080070b9a111c056857e82cf32fc16e82cb141102b62e68007088602b412782c3097e13042f480030082074c0e884af19e502b62e68007188e110c01085d103a202b4276866d0cd20d9c36782c90c1e03c618c85e8815b311c1f88021106202b4132803b0ba2074c0e8803501e22ff4157810302c319fc17c410398c224b2078c1d1006a17340038447106202b462385bd0042000c0e984cd0a2e1b543aa80f103be49041cd83a7092903c60e982f90076063449483c9125d02b662383f10b9a001c223803b004201b400181d303a2250442a8945015a00d4422890f07c625242668517128e0be4083818d124d02b62de803b004201b42e881d309da16bc4a382f90cd2249c4e4818d020a21f201dc5cd015a099c31780ad02ce03c401d8103004201b42e881d3000e0744631857f06c6135466484ed1062302c01a880b02c2246c427889b02223d9c7ba826d1ca5059e081849901e2174401d8021015a099c2bf84d50206173424b806d000e110c05c816709fe13044a089451292093c1f184ed108903c6081803b01e210c4056826713f103c6081810d007600842bf85d1015a0ee41278cc9000e173422182c1099a000c2f285eb0c8203c4066829901ca021c0c881df079d03c6010806d020600ec2bf84cd015a0ee42d781d3049e146417c8267021a06dc00385cd08860b042f283910c820cdc2f585d10006332411580410346038421d880706ca0f3c23e8fd101e23dd223ec1c504ce08bc426846f928e041c48743cf83a60f3a21dc1d31452077c1e7ceed1db609b471e43b9800e17342458442815b0ee4010806d000e040c2e683cf0886254c0568c1f049d02b601d80ad004215fc03683b903a6145c28c82f912ae249c33b8feb01e23e2a1e7c02100da0ee401d80ad0afe13344a385d100061d9c27e810303a611ec63182c10916250c4ab8941049e16bc1e2851520f6438c876860312a507c612f88da815b008403683b9129223cc01d8103103a174433f85111fd64304056875722ca07c4245857f049e311c1cb41f183a6421c0e8903d1292001c2e6844307ea251487c83e303e225042f0820321da36f41e782fa8773040c00385cd077210ec0b3844288770ee421d83b911fe20742e8867f08663fac19790c08877008401d85d10afe13540ec8396883b19dc84343b9807621fc40e85d1004215fc00184cd0ece1d12125c8f711f60f1447a41d9896e13920b3c021007615fc2e884d50c6e099443f810303a210c427f83b90eda149c0ec880d02ce097c1258ccc877300842e884d50c6e09940e884ed006a05845fe41d9804207443b68527101a059c12f8bf68077040c40e802100da106401d8bc1083a07644a6899507720cbc85d850321820fe62e8867e8773008403681d9129a21fc08185cd000e111440e8fd10876239c1dc886483b30084036881d020610642e68007088a07441fc847d0a46099c4ab869112aa0ee446d81d91f62090412185e11bd63f9c2378fde83b3074c0e8856b015a40dc840875722ca07640f8452388fa040c20c83f90b9a001c223881d004201b40e988f30a4615ac840826d09323a02291c47d004201b4479803b1292040c20c83f9178210740e98fe51f8614141368f4b0dee397223ec10308320fe42e68007088a207443f86970d2a10ec01089ab077223b221dc0210482090c0b3840510190fe640e8fd10ad642ea01dc103000e00ec233841c8077173400381030caa153c22382c1158a000c36a8419103a008403681d100760fe44a6832f0b6d0fe600180070ad615742b290e721760cbc4a0895310aa0fe407880eb087510760818419103a00840368fe104ca43cc2b5894c8833174400385cd08fa1362081c81d004201b42e881030a46106442c841d136e20f47f08bc5216d20f62e884d70a9630fa20ec10310b21064291881d004201b4439894d04ca123c40e841910e6040c42c841d05820084036894d107a000c36a87458bc21d1220ec523004201b442c894d0822099220cc523004210642c0841c8a47040c01085d10006148c4db82c10b0220f426b854b049e12d41ed88430bc24392421c1030ba2008429189b70582000c2c084d70a96093c25a83db107a13f423d881d07d61e543d38a6b0bc23f7a2dbc0f92175148e010806d0b06207420c8873129a20f4081847b085e1e942ed9175101a0f9c1fb8336883300842c1806d1fc610642db894c883b008403685d103a641fc87884190a4614847c182f922060b944934419903a3f8c19790b88207216441e85e102062074010806d1fbe439442190b4820700840e88103206a16044234103883221e440e802100da216c2c18873107a25344bf8103132a0fd413283e312c2105c20d824e8287000c0374103903a21cc438841d10d2247c4408103111649041d383a506d2487447381d71195040e010806d03a6040c4318143023e2c34579831d1f86080c46548818ba219b2434c02100da253440e800300de)))) (q (q (ReplayFast.packedGroup 6 0x188c10880950322024c03580590076074c24e809718160fcc61d82f902ce11ac619406b80b2024c03580950322024440f87bd0939025604980210ba226dc37d849c812301ac049885900760084036809505ba053c08882c1093a093c28a837101210446010806d012601ac04a803b05ba053c42c85d103a626dc1b183cf022224d20a7c1d3124e044604b82f8815b252408888a0812f174424e81a70cfd025642c802100da10c4479894d012e09b472a8e4f0ada3962048c151126901ae615809280b3024c2e680591aa201ac0cd84b90c5101ae02c85d1012606dc08f8cad0d0a02b400181d10916093c2a985550d3e487c7fb85e11f7d016605680930006074403580591f5e024425b84b507b61fc2048c24f03a23ebc00185530aaa487c3f8406b80d6024c24586230cf2093a02cc06b015a024c01085d10006025402c8bef03e2332420c824f18c612dc1ed814680b3008403681d311e6016413684bb029e10644a6824f1f92153c2a98090812b02b4049803b004201b4733832b0916053c1278419129a153c2a98e6301232524265894680d702b4049802100da1744001800710b2025404888a1129a23cc0e0859f06fe078c7308e67035630bc2b3855b1ab232044db825f03360b0472f849f097612e44a08787105625441ff806a83c70254010806d0122024c14180588123024c0568021000607440cd84b7096a0f6c3aa8509012600840568095033612ec25b84b501221324161885900760cac19281e31202226447b858701e61c62048c02100060f6c3aa823b10b2396c1e788ad1202024441d423b8bc22fba0f1c32b04da399a04ac0ad012608ec12f819b0586008413280930c4621642e880030b9a12ec25b84b5052a20bc1ed896f114625dc37c89710eaa02541ba859f03c62fac7ee90050a86090c30542c3807600840e98ad118410a5601084490006024c25b83db0eaa127c132826708f600ec14a82c305ba10c409684fd0ea207fc67a42c3913a24f449a8a8903820dd42cf86e10d2e161c1fd8bae852b024c25b819519e9097e247819a812b00ec01085d103a20cac34b86951f5e0f3c4d584d70f760254492423b83a6024c31180210b6a21640368003000e17340e888a1129a255c4a8859f070608ec14a84490b0e12ac12f82831056150c59186910fc625543d986cf08b6015c0a44295804201b414a8092847700840368093000e000c450823b052b250c25a819a847700840368093050608ec41542838976066a11dc02100da074c2da80930c46254412f8859129a161c2cf85d1047626dc16089410b6215144a9425f804217ec30086cf12a908ee010806d10b225340e88a328337093c24e854f0aaa0fca0a3c5e10ea904ce01080070b9a15fc56240ad81ee00ea04ac2b91d5d024e0568095012600ec0108133028e0ca419690d71cf611fc3f583ef0335051e0998021015a160404a80930076174411d8cc90852093c12f832b1cce051c802425f815a025404980211cb63f5c0a3c47f04ca0fc4929840f052a457c0a3423b812a07c601d80210585066e206824e826700840568581012a25fc099815186c60f3a099c0930ba2332402d40ad8b9a001c2238093029e17340038443097e189a04ac093004201b400385cd03a225140a88443088e02b44798133029e118422f809503e1053e01085d1066215fa04ac23907ea001c2e6844303a21184260845f097a0254551413383a2342c2a7876d08c2130412f882b11b6025604a8282815b173400381510886024c31380ad097e342a056c02100da2524003800302a2354445081c103a2074c2da865b11b600ec2e88957015a1b841c189270d0a04b408d867b0dba053c7b88f63102e08ec16b813282a300842c080930336153c010806d129a25140038003092a22842d4895713f20e0c8af80ad124e12bc40a874102a20512257c02100da471c0adc67712a5054608581d30b6a0e0c010806d0cca05440ad419b8ba2136424a819b025a074c2578aaf032a379a257c093004201b44a289490ba213644a683f516f60f8c4a085550b9a1fe43154495836e00840368859129a024c21483cf12ae25142e8811f023a0fd44a48685124e2dec33d84af092a2ea48ad44af9cca11fc8014495978a15ac8a844298ba206dc08f84d88127173404983c98c5e05ee0e985cd07be2232056c1d30b9a16d48af86b70c4d024e056802100da000c00383c9012621540bd8581129905ee010806d128a27e42ac8007004201b40db80031142074c2da843b124e043c0bd803b03a63d4408c8e4f08fe14847a7417b95e6056e920887c812f00847bc8f490ada3df2049c3c9036e02b401d8021012e10c44fc843b0126308416e889d02b63f7434b893c812717442ac84d909ae152c01d802103a60ca419590051cce3f3c16e892d113a10a4049892b02f620a221dc1d3087510c601d802108620ca41968f7c886300ec0108f4906563d5a04bc1b7015a10c44f6885912fe22b424a8097120112562e6862722be074c2da803b004201b40e8829f0d6e0a0465c8cdc886302b40108581086110ee22c8aae886306dc0e985cd10c622b4087893508b22abc31743c9815a06dc0cdc0210b0600ec0368003000e0f244a688a10862066c2b6856b01e63e720cdc43b0ad23a440cd8fa688773a340cd8fa0886300840368583129a) (ReplayFast.packedGroup 6 0x842e883f304ca286c2828111136e13542468553003a1f540844133824200ec03580a108620b74053805900b611ec133802107ee2a2424d82648143029c02c805b016611ec133812100d6008405083f7058204b409382d50aaa2a242e2826481430164053805b015611ec0508267024201ac010800318d2099409984fd0ea207fc1018043023104ce02c80a700b602cc2e8867f18750286035803b0042074456680a117d50076001803f02320c7c03580210aa2311c22581110afe132c4658863003a20ea08cc06b0076008466d8bd91b2d016e02d8119014e016413f812100d600ec010815107e209942f2863b02ae2d6c09a8103055e0b745fe8431026604aa09ac02100d620342de80030daa04d20abc5d10cfe1a0428f87d482a317342f18626823301ac01082010cba17ac0a8824e814f173408c862b007601ac0538059004217440ab8859136e135c2a58af482af126402c41198b9a046431741518836203409ac5d90ea9047e1b38088823301ac08c843100b202b4127803b093204d403580210ba226dc08f414f963217aa09ac519014d0486035803b18420ca4161411f814e00ea056c0070972131a053c0fb022101ae05383a100d5029e035867300b2023c010806d0006074c00380ad0726254c08f878312ae228405385ab11e6471c13f8811102a1d040d6810b05e60c5c5498854823f0fe403540ad804201b44ab806b0ce60164047803b004201b42e8800303a6001c37080a711e609fc4a9867f0f0622840e085ab0706471c408881523f248143a081ad02160bcc17e831706261dfc42a890f056e1e2a053c06b0ce60164010806d0b9a099c1c08a050c5e126442c894d0b3a471c4089205004201b4127806b0ce61744001800712a619fc2a7817110a901ae02c803b004201b42e885cd03a204844ab806b11e628143178381049e1264054853510b220ac4a681c70512029c49387830efa25244db82fd062631cc4a98511015a243a053c02100da255c2e6806b0c5e016424c8859129a16744798a05049e14d41c0803b014e0b7c16b91c7102248143458952814f0084036812112ae1734035862f00b2126442c894d0b3a23cc054882b0512023c0ad83ca80d704841c7806b021606e2035c02100da048402c80b3128a029c41584a7011e000c003806b0a022c6442a88bf12a60a4c39c406b804201b40908059016625140538957011e001c4938a41026a093c1da894100d6252436e87b907a501ae010806d0242255c1be8003000e047c0358854826b0084036812112ae0df402c80b3128a029c41584a7038e169c2e686270dc2023c00384c3097e2504221894310b225342c384850d62151c4a4811f10a50486010806d12ae001c010806d0006228402c808f03a617342d58383029e054449382f9021606b439e873f0e821c943b588150db6055c47980bb12b618a424c8859129a1a444aa861111b60a1413881210a222522090c059049e14d4010806d093221644a6849b0216249c001800703a213f409082c10a32215436a895318e62dec18881350ac631da0abc007004201b400188a100b2023c0e9814f02a2249c17c810b035a1cf4392874107061b840e081d1071630ec13b82f516b604841d28313117e21544a9890f0a921c4418389df003a236c43e882b00ea096a0a8c02100da056a0a7c007004201b400188a1070616ac02c808f0076471c40a874101e606b2099c553182d02b637282bb056a2c2a04ac1d3176a0be2049cb5b0bd502464ad824e80d7042c01d802100da074c29a851d0a3e14642a5854d0afe050c4a98941129a19dc035809301223fdc899856b2251024e7ff914b0ad644fa048c30307fa15c2035c17d21260ff484d4059804201b4099809501260b0402c839711e50166010806d02660254049806b0916093c2a589470582000c36a800708ce016442a8091036e22840568927021e250401d81d3074214cc4d4841905be318c7b483c5128502b602c802100da000c003813310aa024c04a82c11282151c04881b7114201ac0e9843b05f2255c479867312a60e042d583110916471c12788110a9648144a386891932194c51b8607121d0256048806b00b2024c01d802100da17440018c0b012a106426a8c6303b20f6c0998943015a25041e380f71e9904ce0488431023303cc01d4111807600844368329065a436a056c003000e02b442a409587f200842bf809500b2302c048803b00da074c17c8109086225344938949023219d419982df0ad63eb2084ccbf0596218204acbc100d5024602c881f012602441608ceb0122024c02c8109024a06ec1cf839d05822edc04a409181260164084812503760e7c1ce839b05820244085806b084e00ec010806d0ba2000c0e88a4b008226e425d869d049e0b2492080571062152c33681df0afe179419b86cd03863374582843d109216744c7805f146e055c442410981260b0403580590006042425d84b90266010429285e9062a48741cf8b5a8213024c1608091049e20c428e851f021201ac2e68007012600842bf8445049e152c16080030daa0b5427e805908f601b42e881d303a20bd41cd839f012a1a3458481ff059219b44228631012f46b40f9409580b2000c0e981d1008210e2048c06b00b2024c0e9915f09160f7c0dd824f024e049428f82f480d7024c615806b0126)) (q (ReplayFast.packedGroup 6 0x38402b80551a2a06f41b7839b059219b4366810f090e077c061808b137e2c1401c85fb02322f9a087c46d0ba219b400e815f100e01dc26b85330c620f8408781c5020e1f2447d8991131621744978353050a19dc0ac410788fa213447d810711dd043e1cc80cd109a24a4495823f095216e202ac021015a306400180230b7a0104070805704520e5c00d854b006e26e42e881d100b2043c1cd82c90cda1b3402a872b100e135c17582ff09ba2c3c1a880f30f7d01562a58535003a052c010800702de077c06189bf00aa00e408cc23f026d043e00e80210006001c0d183af06be05bc04580c38fbe14548cc4059803a001c0b6839100b102b62de8023000626e400e8007073a0eb41d28111037a05d40b68197045603942f2863b05320c3c04340a791ea212c00f882280770e8401bc1ff0046000c4dc84fd08f6007401085d30ba2074c00381d105aa10ec38382f908b2024418a817502da19cc116801b0bca12e412781a70c0a14d42a785170fbe010419b88070fda19a45278631012e0e8c48880371242244c2548311127d008e00e800303a6001c0e8802308b2024405385eb062a08b4654819d03c200ea011c3a1004500ee1cd9170804700ec0118c1c80b7074c62580ad1b4501660c781a28047030c127854f0076000c0ce80230736093c2a781e100360744164824f0a96153c29a808f003a052c01085d10006001c33681970d9a05bc0ef805b099215d40c38055047e04dc090872100b23564524893c8047030c127854f0006011401d822903c2067400d854b0a6a023c00e800703460d14011835b06c20d7c0b781df00b613242ba8187137e043c02ac85d00be0152087c01d029608fc09084e700b221ea011c03b0186093c2a78003008a08a40d1802103c2067400d854b0a6a008c133808f137200740a5800724ba05b4151836506da016c2648575030e1acc4ba810f047e048402c8939121a24bc08c893a8243000c00388b1113622a44598119820e1f3a087c003008201142e9800710a6215c428885d006e21341e282af2169016e01085cd0a66125c2bd403b8046099c00e8003000e0e94088803b00b6030c127854f01cf06740f0917080b700740108003140a1264127854f0a2e06742bd925c80771744340805b0076219c428811110a61744061886b049e19dc2a5885d0bd60c64427866d055e197c889403b807617aa061c5bd092214c2056c1d3189633846c8403b80b604441d2802304ce00842e883190bca02b412786810a6a152c33686cd0076030c62580cd015604bc7ba829908f903366698ac10f99030e1d280210ba219b4366811105fa24e4493890d127a24bc49d83470cbe1a4c2c7819e8157008423780ab121a249449182dd05be1a4c7d640ab855e041c497403b83a600ec0558927121e251c083818c815700ec610802103a633541958f73025e3baa01dc1d31ece368c0978eda804717440e9839711ea008c01d805b109602ac47885eb01860c64088890711de23cc157890b0d021072061c02103a60744525839f074e0a9c19d882311e6007c66a8da28157074c0e88459180217aa048c111070a32a201dc39711ea023c00e814b0006006c01d819d109622642a38059019a23c202cc37b021e030c68d403b8006153c12784bb0075008e27e847b00462f8c3a840238046016404884990ab2308423d802103a615ec055907d213a2c7c84b40ab8a2a1712048c0b3003a046492e4059804623d402c80e711e2016c425849b03a63dac6d2810f003e2264054882280b7153c57a40598046308401081d300b2153c05585c511e62f5483e40598046000c0e9819d03c2256c04886d500b241f40798f6a80b3152c010800303a6173424b8515030e15ec12589010dea422a011c49b0046016c00181d100b223cc055819d008a01040f08091054e2d1c469879f1a19044601081208157023c00e814b0042000c2a7824f012212e425a84bb036605ac0ae89030086208c19d890110ea22bc18e83af068a276a02cc0030156010401dcccf0085008e24980e700421734127854f0222016424b8515007615ec08c88f5109623c46258023003e22e441182a7243a04861ce83a50675046601080b318fd0166127854b0ba2074402c41118742039e0108c2b01ce0e1419d83a51951016e190805b1856039e06681d308b20be4053824f0a6a152c28b80e7072e074c17c867311ea241c4258823062212c400f893e81cf023c00e814b0042001c05580a901ce23d4485889911f649740b6805700ee29242bd88f704961cec21384a90b1a1ebc22b40cd83a60be40538673011e00740a58003033a011402087d509761814483884b121622644ae831114921fd434540a78a9e0286611824e80b70c8401d85d100b6153c340853080b7016c57a406b8bc2438a02dc321007601ac2a5805b072e23c202dc05b015602a4425810f113101ae0108f811eee0cac7cd405b8ba2000c0e8804100b303341cb88ef0cda0e8a01dc01d0042000c0e985cd092e17142488515034e15ec2a782f924ba02cc054819d11ea212c4788823003e312a00ec0210006074c01d805900d60484053826700b611ec05580a108620b74099801d09fa286c13285c50922069c2a782f9008220a44948851003e046200ec133024200ec03580a108620b7402c80a700b602ac059847b04ce) (q (ReplayFast.packedGroup 6 0x245c4778779124a248c02f83730b1e0d3200fc02303a60be42e8801f058219fa011c01f05821744341801f058211ac01c8023003e0b0401e805d188e0164211805a80bb335c00f403d803e12dc01e824f0846007a01ec0391272008c00f84b7058200740a58021007a21441278551188e24bc02d82cb127a0174493808b126a46640af8b2510f604141a5818881171a5c265915a80bb007401085d102d6057452e883280b7074c0e88f711ec6080c6ca403d803e12dc2dd4039803e12dc127801f0582016c45e846b007a008c49c85550072214416581bd015202cc41488f10512178c49b84b30869016e011801f096e0b04127846b007a311c02cc41100ab074c4c28674807b30cc00f403983a607441ce839f0071008e00f82c10046266a01cc4230459008e00f82c108d6007c16080391192008c2e88685096e00f42dd803a807b265400e8021000e07440b98a5d1606246c1ae836111ca26640eb869120e900e6011801f058200e4235803b0aaa00f4598403b932a174434289310042074c01d89490d2e445485982dd1f5900ee4ca859d12620df400e814b02ba04244558c6d035100e625b801d0042074c00381d102e62c0c08883a7045a108c12740238ba2007c1608685126212dc0e9824f08d615542a888611302008c44481051e12334c77440238ba21a1400e816502be252408488ab1ef632bc7c5401f803a052c0018023003e17ac18e8ad5007200ec02a8b3500b20f6c02d895f106e266c4b688e5095a1b8402e816b02ca22ac4448ca1100614d41ab405d863a2b5441b896d00ba1b8425681c7000e173422289951472167438f811680b72cd42e88685063a2b541f981d300b624f44bb8965107e23b4254853900ba022c26c8304811700740a5816b02ca22d444985a502362fec401405b966a1744342831d15aa0fcc00e81d300b619ec3b0808b02ca20844e98e08811719ec59a801d0ba2074c26c867513a620840ae835680b7168c370800307b600740a580070b9a24a4414892b11b214e425481c700ba200c43d805b02ca1c7c2228a3880b317ac00f831d00b1015600f85eb063a015402cc1450072007c2f5831d15aa008c01085d10a6a33242a9846b2332305c3b0895f106e266c4cb89811236265425881c70dc232642c2859d19a1015601d801f0bd60c7456a802307e6007400180070b9a2cbc921815d02ca13a405a84450cc6051201dc039003e17ac18e8ad50046007401085d10006001c0e88055007627ac9218c9509c2051465d866d0bf614d423586cd0ec226644cb891b112e201202ac039003e17ac18e8ad5004600842e88003096a093c29a8cc90aa611ac8cc921f182e1d844ca866d12be20dc4cd89491302317c25886e88077174401180390d0a007c2f5831d15aa0fcc00183db0076016426d84d50116030c02a882d10520f1433d80ac8187074c33a893d12ca199c1e290ed05ba3e5a02ac0550186250202ac1c70a7e12b42c686e10b461f4440a81d30ba21a141f984db09aa19d406189290cf6115402a832b05ba3dea061c5d10d0a0f1423580ada1da03cc7cb408b8ba2008c01c84db09aa14fc00f85eb063a2b5401085cd0df224ac417894312ee12c433d81c70dd21d844b7824f077215ea02cc01f0bd60c7402c8cbb1321016601c801f0bd60c7402c805b997624ba02cc03b004600e400f85eb063a19ec3b0814480ab19ec0e882868077174401180390d0a007c2f5831d15aa24c44cd8949022e20dc4af84b112da000c1ed801d0296001c0e8853f0b1a0f1401d88e5054213848f5825b18ea0dac2fd891b111227144cc403b8dc2071c01081d300ba0a3c1a48e2b1c0a38b436982e28073008c01bc5d103a6058200fc03b01221744011868503a6007c2f581d1006e0a9c11684bb07e6173401c8d15093a29ec27d81090c5218ec159846b1f5217647cb4039807602442e880230d0a074c00f85eb03a200dc153822d0072000c0ce810908d630dc7c5403b83a6007c2f581d1006e0a9c116803900460fe417c805500760a9c0e981bd14f60a0402c4055873600dc25d824f03a6007c2f581d1054e08b401c802307e6007401085d105f20e5c2f28557072206cc24e8c490c760acc367918d09f100de068801f8bd6008c01085d100060c5408883190d0611ac2f28623006e010402a801f00b636f46e28927065636b200fc0a7011624a4428801f1051022e16c808b10c220644338853051202b2045c5d10d06022c00f828912be258c4a080ad868e493a045c83715f6044c7c54055800601044868911109e209c00f805a806f17ac6118023062a008408885d10d0611ac18c83ad03a208ac07280a913ca04247548f8b1f5a3d8c15c8036807700740108003000e067424c863c8073308c2e880230bd600ec18a8683063200e426c801d0aea13541f981d1093a093c276805500b633da02ac111074a0074001800701cd00ee01185d109b200742ba85eb07e6000c0e981d1183201042f284bb093a067431d867f05f204242358f630bb63ea201cc5eb00360e5c01185d109aa074460c85e5074a0c5408884b90d06093c23584eb09da18ec4f28b05109a00e40978ed50bb63cea01ccf970bba3eaa01bc32b121d008e2f58ccf014200ec2a585350b7a00dc0118003137200740a580210ba2001c0e880ad1832006c02083970bca) (ReplayFast.packedGroup 6 0x1e01e801d0042174400381d1007600d4334824f0aa2011452e8172808b2ffc527403b806e00f42e8801f003a074412783a100be01dc1fa84d908d6057401d806f1866154402a89ef23fa011405340778a6a1744335801f00be0fd426c846b176646ec19a806f047e265c4cc899b1112246c4ca8659232901be00f83f50ba219ac19a8b55015100de00e8021000e00dc0ba8c7f00b3007c4fc4037807a007c00e80210ba2000c00385cd03a200dc302806f018a093c334803500ba028405581df02ca01dc28f85190af6110c04080590716024a02cc1d1006a0384083805880ef07442e8803d006e1814334803500060314127805d014202ac0ef801f0042074c00385cd05f211642f585170faa030c2bd80bb0082110c03b80e281570b5400f801d0042074c77c8ee71e823c1c19580fb029a3ccc2f58e490a321f5426240a1807a00dc30280c5049e04940e885d10cd200d402e8535000601bc236801f003a00840e985cd0d0204c43c280a1014e03040558c2121620cac84240c188de214a055c1d1007202ac18040ad8bc243aa055c2df01562142053c5d10d02074433480350042029c06689391276249c49e890d0cb21a4c7a040a78ba219a401081d318423b9c76d8eeb065628da050c1d1006a156400e81d3064205940ef80a100ae029c066818d1db5029e00f892d127624f4494887b06b2165c2d384a3101d02860e880a1014e03cc76340a78bc21d0a050c1d11d423a5474c8dcd165a3a7201bc5d1024e00dc084868308d6320a04ac39b032d022e00f83f503a2144a02fc01f0ba2152c271403d807a007c00e85cd012a029c056808b049e15342a7805f012f06bc1e4405f803e050c2e8868100be00740e8852d09ae057c04b80a10182007c1f885d10d0200740a5802103a219b40ef86cd019a0d141b5892d10a224e449e892f1252243443d88d9094608fc37285a70cbe0e8c2c882090ee61f4c0eb8a1d1e2902860e981d10bd602840ef81828143074408f8114812f0284072802103a240f48169075012e0cac49340e581ca178478b40e583a2077c060c11f0671022e06080a708d602b42e884d5003e0fd43408095007a017c00e8021049e03942ab80e70cda040c0af8c3300760154493893d125e022c49a403b8076266a081c021023e1b3c00f801d000e17340e881730af60b2422183190b15039e01086cd0c0e0db45d940e58042008c2aa83370d95030605387c5049d02b60538605015a1c5c09540ad814e1814235801f07ea00842e88681007a017c0568fad1ef63e2c7cc832b129225141f18c33128102b6053860508d6007c1fa80210f761744340803d00be074c0e8824f0182154405480ad17fa0394843901b057642ba072c1d1019a0b7488982bf2079034600f83f50042074c6108675210e42cc19589488183007c1fa81d1049e102c2a884ed0aa604ac05480ad17fa0a1c00f83f503a607440c682af057231c44a440ad83a63e6484d82dd21f102a600f83f503a224340818f2321f20ae482b40a7812a00f40548315150e029a054c5d103a60bd465481230cfd029e01085d1074a0c4c33686cc812b00f41278021000e007402f816d06da1b3404a854d0042001c00e805f02da0cdc3f640a183a63dc40799086812f074416e8c78812b194c00f801d029600842e8800303a6001c33f8095025a11ac01181091f5a3dec7c58f710656254c4298949124e22844a2878b0b420b6c3fa81a880bf0084604403d807a093a022c2b9121900f6022802107361b34367839f073a007c00e800700be13b401e916b0af605d406089f8807b00f4022801d00be152c093839b073e0e7400f85d1000e065c0b680c1070a02ec5c7810908d6038c0b18e5680bf00841cd86cd073a17440e882a4808b007c010839b0d9e0e3c394403d80420e6c366824f004717442a986d6803f02b4011800301520114115803d003e02a420980030046011405080a70556042c00e80210ba20e5c04b81b1035e068c3318a7b031e1c9c19b80d102561c742a5811f03be19b41cc86cb01ca017602f805d122d03960e987ff1c9209b477340d18ba21c1c33f8b18812f029c00f8003004602a402281d1072e07fc01e841308f600742e88007024e049427e89b90a96147c28c82d516b62bac1cd816d192a19b40cb80750c62038404b83a28153029c0508023003e200405481250bd6030e18a8c18814f00f4011801f021600842e8800303a2030c4dc854f0a96146402080d1072e30645ff83a5022219b4366829901c2270c02e80a700b211f442440e1922e243c47788d5045e1f22068c0230bd5030e011801f0ba202b4093812b0cfe053a056c03d004604f400f40a18046179202dc9cb02e900f60508023896e093c160801f003a17442aa83b5024e06c4011867f16b5008e00f83b50aa207440118313023e0b22011c2c1003e0ed400e855513c6049c0d8803d0ba2008c088867f15d500f62e881d322be19fc17a40238aa21744336801f003a0b042aa8127076a278c010867f0efa0e94366802300ba016c01e80390d42232202ec05f131e19644c5403d8ba219fc336805900b600e401e843311fd016e2e8867f0cda2524288885308de3cfa02cc1d11df242fc15c902a807b074c01e908504da3a1201ec02103a20cac0ed907280730084889915d06564382011c91b121e))))) (q (q (q (ReplayFast.packedGroup 6 0x17644bc43a78c76465a1d1c1e9192607aa1d0d0eb0bae43a21ccc64b01510e5e0748ec6833b067431943938c6a3b221c8c6f123690e0e12a8e6a870303ac04441c5815a30120b0c1610389072639a83810392411a1c0c5dd0bc241aa1bfcf8901d23c1a19ac3351ee90dde83d837581da3b721b9c9bd187d0dc600b872c80731d9401c436d89d610fa16dc3c305b505fe231817e86c715d43f7435981f202821abc5750fe50d561e0881286a70f0408d4351899a101a1a6c4bb13450d2e5ac9010860f0c4c183433186623dca1a4caa1201d0d1e83d85d921050d165a1904c8673177485f433581d23bb2199cf6501d23b62198c0e91dd50cb62f0908e865341342ec906e864b03dc044431f81e603b474a431381e603b474b43119efe03a477e430f815206a2185cc3f0d590c1e7b380e91db50c162bb811480071ccc0014303809e04ca180c4ef05f50bfe2ec90e482e303b40b842fd81f60642175c5db14490b8e5ab90e685b71efc18584df22110b5e07682d685b302ac08a42d78bbe3caa165c2c30bc203a47bf42c38bc23bf215bc073056d0b0607980ed1d310ade15b81b70776177c073803a857f03b46c342b7836e0eec15b85df01ce442215bc3bb0bbe176c0b1c0ef1e0e19240b142b5a17603bc7764003835e000a0dbc1b7056a06dc0cf42b58bc235020a2c14501110ace35c842e8557296c71041678bc2059a153c0150e590a8e3948ab305590a7607c80888533176c752429780e63c9a14ac0ed1de10a4e0768f0e841f1c24107428f8bc23bba142c5df1b750a0e139814084cb176c13242738bb61cc2138c37721e509a607a8f8684cb177c887425f81de3c22037c47f0c7609b45b187570f4a08cc037842a815b177c05642558bbe3a12099c3bb0265092e0778840847f176c2ef90dc83a7074c87e423b832a1972117c4b5093908b62ec8e828457073c26a42298bbe3be210bc5e11d3908462ed80a91f2508261e086ba840303ac77f41f18bae3a0a0f1c629024218ba0efc63915161a020ecc5d721e9075e2ed90fe83a703bc78041cd8bb607320e8c5df229d07362ef91568393177c896407d818601f4089417b8bc205ea0e3c5e1218907165a28e6c838703bc76341c18bb6433a0ddc0fb01de03d474d41b98bf20efc3f341b781f617845ab41ad8bae40ea0d5c5e10bb644920d4c5e1034f176c874419f8bc2439a0c8c5e1032106762f085db225d066e2ec8f04832f176c77b41918bbe449a0c6c0f701d638f20c4c5db1d05061e2ed8f04830703ac77e41818bbe43620bec2030ff905ee2ed90c882e3176c79841678bbe432a0b2c0a91b7104f607c813c82c702a478241618bc2177c744415b8bbe176c8a141598e6e2bb20a8c5e102a1055e2ed90f482a3176c88c414f8bc244720a6c5e10bbe446a0a2c0f70279050e2ef91088283176c883413d81d63c0a09ac0fb1f9104ce008800a8127024c7dd40c5882e0312097c273042d049e0768eb2824702a47f341218c7e127208fc0a7082e0314404400380060a7208dc00324c90466001861e822f000c50c411580061432089c003157504460018560821f000c0e4410b80060602084c0030e9d041e0018ba2820b000c3e1410380062a5a073c00308a103960018a8c81c7000c5c340e180061822068c00323a103360018b408187000c92840c18006495a055c0030ebd002e001800a814b149431c40898112028607780fb1d6102260488089014a02841dd864b015502ee0768d76815702a42ed81411d7502a600191e8814f16041ea40a58bbe3af40768fe881433f940768eb8812f000c1dd91e88127175c7de40919f6203b4755408b80060eec5474089811232940448ff11f66000c1e085df0bb63fd43e38ff2811317843d08b770bc2000c7dc83c10c9647a43d8406f889201ba040c62d165501de0018b4c80df08e415640678a06289a02fc00317e1017632387630bd60c54340405980060ef4007800b001e089c50a8067177e10540528c48807b000c2ea40398426179c5de86ea806f0d041648b0080473f8c0768eb68043000c1df8b88803f1a94020401d899a291a001c0030c7e007c250400788fe46ca001c003003a0084003803708d6093c00385d1006e000c341803d03a6154c2aa8023182e017404580a9215e0b748894037800e17440e98161052e000a010c13b049d007600185bb000609a412740079a16000e01e81d3006e001c1c6803901220be417983a5062a0c4c02c824f00061f9402e40038a6a17443358673003a1f94001401d8042074c0e88f071df23b9c7a08ed30656254c42988bf04061f82001c01d0ba2077c0af819709ae000c1aa805e8007000c533405f81da007c1fa8f8921ee44246dd8505025e218202cc1d305f2174402ac7070cfd01160779108807703ec5b24039803a00dc0d7801f02f60162003c037003e00742e68097006e00f400e85d1000e057c127803b0cd600e43418b8f0a2e01740ef8f0701f63cca01cc03b006e001c127801d02be170c01e80390c0a077c05340398ba219ac00f83f508d62ecc2a88335011602a40898949132e266448d8659007100ee01b8007049e14d400e815f0b8600f42e881d1006a0224329840b09da181412a8b8f08d600ec63c80d10042015416e89491332266c34991148077214449c893b127a249c43d823f0399) (ReplayFast.packedGroup 6 0x56e00a89b282a313dc90d40d58be2064204fc09f01f6108c0a887d90f81027e07d80d5084606040768f1b013e1f640e0409f877601cc35d809e81ab108c06a845901ee17047da40d58846035407d85f9077e108c07b815b08c611845588ffc842b118c5584181830242dc0c081d193c20ad20adc7e702b506060c0902313c211aa0e3c0fb00e641420c0c1d1038e0eec2ef818121a107464f080fb09c9070607681ab81f63c720c0c0770381047e07980ed1d3d01c6038811f014200b417881810595067e2ec80a92071047e050802d05e206043278097063e176c2ef811f221d060603880a1005a0bc407980ed022e0a620acc5df1d4d047e277821a80e300b457f831e805b0284039827d0d660604038827d0d6605640168427014206a408f8264830305640169039207e407c2ec903116760f646f88089198615b44ea4159864a01c613e86b307b201c40e4412f81da3be2089c5db0bbe03b479c4071814209f45b087470fba04bc02780e10682056403884c70a1e0e144378113034500b61a8802c822702841e081030092192c0d78113031e05b4115835b19bd05b60d7816c82370f0408d80ac82e317cc1a9416987822f2c6928577035e0c1428c82d913ed00b60b4802d0bb60bac1ec83811e5105a60168168829b03b47894145886e1a1c12740a1828a028416d84c902e22f441b9814282170dcc87340d5975a0532050c2db014240dc0a2819f00be050a050c2db0142409c4ac9027028a017c0c040a184f2051416d80a1021606ac10a8144814309e416d80a10bc205140e8849f225203541a8912483a3051488f805f03a109e60a2827d05b60284262810b0d6609e40e444c5a0b2051483380d506a2418a24fc3d90649100e2ef803a82e30b6c22d81710281027e89f809f227505c616d817108b50b6e1a882da87b32cec18184c486a309f435942798c9217d45a787dd04fa09e457f83d908060d4436286a6890b176487142db81f609cc22d421584fa18ec1ec41918d8e26920acc27d09d50286050845b02b205145d6819082b3028422d821500a205143ed815908b615e42ef8f3301d6401a10ac145175a073205cc4db15da0b6a050c0f908b6028405c8145077e139c55b80770bbe13a205cc1450142116c5d2801909f6332c02885f90af2121424f84f103662d8410a864d059e02e435744fb877e177c273807709d113c6242849f09d706bc5c844e98bc23fd2273cbad0391028607c81450bf20efc5eb8145014201440998b3b093e0d02272c3732175138e1958a5289930dcc81b44c584fa0d0626281af068113160fe8a0d071a0d021a8c21b06a218e21a0c04f098a02d466281f8843709e4097821b0682068a17bc53701110a7607c8eb0828b0a7417b8144853b0a7417bc2f715fe130e0dd84c885ef09f45b087dd005a130c17b44c986c23e140768ea2898706bc027802d0af62b5c261816f031e132226fc0d3001a296226ec0d3001a00fa17bc86f05ed00b65d28051093209f4016810c899713c41eb436181d203cc78142c7858e19ba05cc3610dcd00b605c802d03f113264fd833a898f05d4148816e898706bc027854115ad12fe4f084b99d9603b481942f78af60bda218c431143d12ce27783410d9e2e12258c5dd166d125628c8494895f15d440d44ad87fa3682255c13b0a3e278a246c19901350e7e10d803680fb01f424643978c960d7e27689b4863f0c7c1cb8f5882270f0456b811306be0cec1ce839f05da0e1c52581fa895303cc07b8f4489470f0408a430587820c12122ce6b01da38e211ec2450479128633e84d8891b0f042ba811482d311bc81a409199fa024203ec3c10aea01f41ab81690a32123224fca710166121224bc12d027614a2242c0530af2166a123c24709091256127873307ae1246260819315bd107e292841e891f202482e42f18c9e0bc4292868289131e6c3d683e4890b3d7c0748ece88fb473c04e4473a0c21b4482f446f81da3b32236c70f23521e543d283e488d703ec81344678396118623185c7068600041b641cb8866118c0bf81cb049e33fc20d83d688bf0cac548445b88b2070e0e1903688b303b407d8ece88af03b47614455a07611462eb9038889703b476b444581da0f2a221c053026510fe07680f71d5510f60768ec4887715d41d84439a0da175c83844358bae40aa219c46313fa186c1f6443199462b7a215c63b1e7110a605e8ade85ef013c56b82f6884703ec1b9441d81da3b8a20cc47305590dce4f0837316b9105e24d8e448823041479a437393c2104435680f301da0dcc751441581da3cc2209c0cd1bb910462f08410881f278415f405981460164209840f16ae17840e1440f93c2103c8734413814603ec02c841313c203b42f08ece882703ec208c9e11a81103e2f0903687df0fbc872440b8bba178482e418383063f7a203c79d20610af62ec907a857703dc01142b985760ae415e421f843e329a17bc2f7036605d219cc33921690ffe5ca901e87f717742f0902a84b7185c1b5825a87f305ec52a43f1849e122425e83f087eb44041cc90fe87e717747cf43ef8bba44021f1c5d721fd0f5615c8ee087a7410c2ec905a879f175c84742bd857a406215dcec305763b9a1e5ced30bae3b421e4d169153d0f1672483b98bae391a1dac5d71e250e865b383a0875f3c4c2eb8f14875b)) (q (ReplayFast.packedGroup 6 0x1af421c86d123ad005604f900d2026405c80e847f0656024c6f7801513662f0a04fc4570116027c060c4732049027e037843c812b00940358095013e4094057d0290d7a10d204fc095201e40d423f9039025237c40ad81ac812b403c81a806f203d024625b832680d701ac81080910c960fea048c3f9078217ec054902880d727840359041004a02445e9406b804a02440358095039204441e94095812201ac327847f14ee09b40ef81c88123045c035c07300d60244203819d0da20ca2048ca7700d70f040358651015101ae2f78353038a0d2c1a286d116a501a624e8326809b176c2ef8f38805308ec3594025804a00a4034804d16e60d543ce4069804a00a404a806b1cd640c403490351b3e11fc048901f019a37c405f8a9520721acc04f826708921c3204ac02500520134818815720761144233804d804a116a014c029004a0912014c025024e025406f804d00d603dc044844b0a5e10f401480df015e0cac04a804d00d600942ec80c10e8e0874133865d08fe34a45118df8805310f4076802908fe03062ec840b06aa416a014c32b018217741e383e70f221e543cb86ff0eb21fec3b78237046a1a64133826f04d607e40fe81ff05aa0ac41a78d7900520c2491b81f6818303041aa83928183177420584ad22f9027e2f7809f0d65025601285f701be0254026852f00a615d40e880ed16a10256012804d18aa17dc06f835309610136034804c8127114c503404d809a00541dd80c106490136026812700d6009404980ed1d9a3b1423f85ef1dae0cac31d86b304ce23440a44093809a01ac01280ed08de11fc7628ed11ba22a546bc404d8776024c00a804d0015024e2fb80df012a024c097c0530aea47d456285ad09a6093a049c0df004a049c0e5815701ee024a04ac0df025e17dc029857523ea0d8c2438095037904be01284a8824f01cc06fc459004b037c0c88024822703ec6a040df81be044c0d4411b88fe27d2089c0df0bc2176c0a640ff81ee049a06fc0690049026e5e78e1e80c706ec06f403380a63402012c03301360094031835504a9018e04d8025031100ce04d821b004b026c01280330bde046c2f0802501360b8a030c5f3023500ce012809b03510096035809b027a009403080330d7a0eec02f85ef020a03fc0898f0301d23e1413d80cd1c3e42ec05f82410c7606645f981a30d92185c22481a50e16018a089c3bb020a017c12f86e3030104060e38db6806701ac03080250d7a00ca07fcdb71b7e1b8c6de40df86c23e12030c025013604f4030843b0bb60d5487f4061827a026c0128033025e074a019c09b05050096089809b00d604f40a18167050a00d423f83e10bde025c0dc827b019a177c78390bf1c4618ec5f98199017e068c06f802500021d4c23684cf091a073a012c0bf048200cc0ed810101fe01842fe80248067271c4e8803318ea0d7430b87df02e506e62ef837e833309d435941438136050c04d824a82cf026c1324113813604f42ef826522020854085409b8bb6026c089816706aa03b47234167813603b407d8e448137044c035809b02ce1af42ed85e101da0d5478941678226026c325813d02ce09e41aa82ea82cf176c21d80ed06aa3ca204dc113027a01ac0b0816701f6178407980ed1e2211fc02f8f371b0e3a8c0668ddd09c602fc3ab875d22ea46a43d583e5013610bc13d80010332075a0b3c161022604f407680fb02ce176c2f08f1101f603b43298f2701f603b40a58053030e3cdc1958f310b121f6c2ac8ddd0482138c05f875d0eb61c243eb80610e5e1a6a0b3c0fb01da044c0dc8f2682c303b407d8ef4825f014c1f684630916093c20d84ca8227044c2ef80ed1c91044e09e840300d6044c2ef85db0bc204bc0b080ed1e2a11fc7a08f39065603346f0820b085611242f782ad17ba096a0b0c5db0bbe03b43ec8f38825f177c097411385ae04f4089829902c215d40b384050391059e0b385c10bbe17840e48dc11c5207342f982410eba083c8fa429982260bf20e6d13109c638a2089c13d039a17040858112839b04f407d82990216073214cc0530af21f6c0e6418781da03ec6c3413d8112063414c832500d604f40c382c301d61af47804187864a0a6409e80eb030e176c2f082ca830f10cc0c342cb86aa43a209ec32502790b0e07582c285330c94075884084f30efc139c5f70079055e2fb8352817703dc05d406b80d612e408c806b84e601ac13c80c706aa055a13ec5dd21ed09e6035827104e709cc03585df0bb603b479083551e3d09ce03581c083a3192c25082d282ff11942ba835708ba1102085c63b02fd01ae2118273084601ac15385e1015b2784171406b8bc2108c24181d100d62784056810b06c23e144de830a83af156402d40ad83ae060407a85db04f2439470c8f7f035202b42b3824117e62f7413d863b0bde068c3648617089210b43858b6a84f303bc3568f011bae3c1423d856704820cf464d427393c2086e4e08e8083a3108c0e841d780b2071e0778d7e830303bc785409f8c760522035c06b013e40cc08cc9e108b501ae04f811900d6027c08c85db21ea0eec03b80c68233027c0e3811917a2062208cc1c717a2027c0d481c717a2278404f8181014604640eb872d0d5a005423d82731b6e441c54a8e1e838f027c0e2809f074e099204fc423013e071a0c8c21d0cb9) (q (ReplayFast.packedGroup 6 0x3c3474e8f110aee0c142e08bcb083e38fc78784fd005e3c5a033c02100ce02ee0b080ed1dde027e00b89b280cf0284033406b81863912033c021038203ec0768f11039a0eec00b80c31c8a00cc03f8f268043019c010806b1b6601de6bf89e101de36da035c02100ce01ac07d840e80d703b46c140678042019c0358077077a17742ec816313c244242b9910680ef3bfc077807321e501ae033807700d5000e0d783bd0a36126c001407781f627841de80ed0bb23cc42ee8077007501ae033802100e60702033c02100ce01ac6eb8e1b13c203bc70f406b80d6278407d8d1880d703b46ed406780d600841e18067013e02ec4f081d3089e02f47818f0b02aa17643d18f050e0a10341938419093608e45b58e3c817b27840e9844f078603bc2ec910713c21034193841908f6126c11c81791d0102ee77f85dd21ee03bc2ec90f321ea02861e08398813f027c07d89e101da3cdc2ec8f31077a177401d8411064e1b4420b409f838203b407b811f1e4a3ad42ec8f1f0786045c79182df0da20f247208267143e013c0d78493016a2c1c20c4067813e02844f0806300ce03bc0e685d90176441a033c9e100c63c0c1ac89bd0bb2019c78240a19dfe03bc87985d921ea17cc1a9827c813f027c07689e1014203ec0e68ea30bb23cc405dc9bd00cd027e0e080ed1e4a03cc74f80f71d6a15d403e841f1c821b44791406b804206e44f08295216d019e1f8860c805f0b7c0cc4021805e01cc010402f804200bc1e080670bb217746dd864b02c9019e07683c10bba17646c583991b1100be010802f0782019c2ec85dd1c420e647114067878203b42ec8ddf0bba0e646f0402f80ce00841e085d9005e01ac04f85dd039d027e2ee81c680d703b42ec83fd01ee008c0de8eba805f176403583fd00ce00841e0809f0176177407481c3089e47648be847b03a2192c0548f871d06030c50f8adf04ce09dc05e83b7005e2e3421041d187860c9c1d041c387820fd205dcf01037a3c1204fc5d907fa0f0407680f30bba027c22791d922fa11ec05d864b0386072e0548f3c83870f040548ea51c8e06bc50f822b04ce14941e482df1e7502ee2ee83271e71027e1e08f2b07323ca2035c06700420f0403587890bba0e6485f406b87fa17640768ef3037a3bda033c06700d6008404f85dd0bb236ec0b88db8813f02ec2ba80ed01e6363c6ba807d083e35c43688d8c80d7019c010806b013e375c2ee8e23148a109c029857514a2074204fc0ed01ee03cc6e785dd0bb2027a035c06700420f042ec81c300d617740e581cf81d63fa4325812283973c1c0b88f04831b063472e406b8bb2014c2ba85dd039603a403585f703a101ae2ee8b671f1217cc03e87851d0a11ec03541cb9e0e3c142f981d0838f0f0478383991e09070e2ec83c10bba03b407b80f3013e3af41cc8eba813f027c2fb83531e823a9c368807d1c91027e2ba81c306a6027c79f41c38b9217cc26c8f3b0a4a3a920ddc0ed1af9019e0338020817303ac7e840af81da03dc75740678bb2019c5cc85dd06a642fa033c0ed0bba3bdc0b88ef88043008403382bf1b6d019e010802781f6071a010c02100ce0ff401380b901da17740758e1f00c6074c88487711fca113c8ec917d015e3a0205cc3fd1bba070c7934027837603b40758fe50bb2009c05c910683773c0c2ec80f71e623ae401384db15da2cfa033c3fd0042019c0dd80fb01de074c1ac8dd716d2113c2ec91d922fa3c1471e80af88f618ec56f8431098202ba033c0fb01de0d6401385d901723c12013c3fd14e22ac423d844914c21e341e640218372019c0108e1f1b6e0ff42ec9107004e43f40dec44f0379009e70f8db70bb2441c0e780a102960ff468b8d13064e11ec24c8a611d02009c3cd402180ce06e407681cb1e6e17742ec803b1e62008479a86d103b63912033c0fb037203bc6eb8f0b1afe0ff407a8e9b00ce0a74780844f0bb205548ec917d1e0a1eb471e847b0de20a8c0efc43109822b7a033cdd71afe03e40338e3d0bb23c140edc499064d075e1ac81cd839a073e78180eb1fc9073607680f71d71072e6ee8d871e4e0ff40e1c5d9089e3cc40ded17d08f60c9a033c3fd01ea315c62d80270f36019c2ee8f0902223c1a0dcc161056906b60f387930f6e00fa01ec3c1007901ae136806a835308e431d8b10833b09640ce8a20834b0cbc2b689cc833b17bc31d862c833309b4500419184a2079a0c5c27f036a02d2093c7290f6a127203fc489235e1bc4093807e8313453c2eb914c825304a487a418387c644020c0c5d71fcd059e3788488829b013c02d41499b6a05f470e4143a2ce138a09ec1eb18de0e8c3f48172825f17dc1d441298bae43da093cba11761037e0f58c6f047207fc37640d1802e062a066c0ff030503062de8490815f17c45bc403180620092050c0f506c1027e02984ae80e301c4012402d805a009204ec0a10049005600a8244813306c40d14027817e09b43818713235e1bc4013809d01322f845d8828d040a0dec11e8664812b09b454f4015802a116400a81c280d7298405f847c802b005425f403d8c9e00f200ac095002a01ac2fb843f025e0c7a04ac0150bee01ac06880730c9640ec0858450802b01ac0128095002a193c04b809f20b603cc7ae85d70a4a123a04fc64f012e1af422240158116027c00a80c1015e) (ReplayFast.packedGroup 6 0x3c0838775044e054c3c982e704c500be1e08c50804700bc01180df01da00bc0118338805f008c01782d123aa03b401782d100464772022cb3303ad008e0178013008a049c0578a21037e09644ff8319059a0d940a88161044e28ec07b804b004505860098f0103a603ac1e080230096039451d4151944206fc18c82cd06b60d9402483ef01e6054407b802302da0fca0a8cf8f02da0aea094c0ed01f63c9a093c02f05a202be02280af024e03ec0c44127815e0114017801301ee038c01140af83060116057802f008a049c168803b81da00ec07d85dd1e21049e0228129005e02bc022801302a205840b1872d024e05da0b1c0ed008905861dd807f00d105460178013015e01141dd808f00d303ec0344045815e00bc02281bf044e05420aac04914c9054651081bf06320b340098151145e012c0eb4151944206fc18c82cd06b60d94024806302da075a022c0af02a201142eb80ef220d04a607680b8815f01cc017819d005e04a407680b901da278400980ab015e01fc1e241519e0a175c78341298742278409489e1005e004c03f81510bae02ac0b1415181563a0a09ec059000900be0178004822303b40e9410d8026064201ec22709be00f206fcef9019f177477740b181623c3205ec10d0afe0cfa05cc3ad075d02c62ee8f20810308e42f7863b010101de0548f1280d7068c128821e80d303b400e403d801e089c0a987750f2606b43db831b149900ce02780b5035e2962010c021000900be11381530eea19741304021801e089c0a987931bce1a8a002c005005e01dc002802f0042009c0398db6804300140178db3004236c400b83bb1afe36ac0138db701d626cc6cc80c31ae601fc6da810b01a100be00281bb006600140108069005e005c4d980df002e278407680f701e6360c6c28d771aea01fc0b48d70805f27840174033800a06ec01080050066005c1dd806913c203b407b89b31b0635dc01e80c31b0a01fc6b84069800a061a019c0ed1b01007603581cc800b008400289e1017a00144f080210065001600e800500d202c400b80cf01be02e408881b8819f001406780b100d200140458109802e0eec0e9827100fe047a058c069000a00740108efd1c3202c487280ef21ce170406640b1a16a438c0f680b11cfa058408d40b1819a0b8c0b4831080d3001400e8021005e005c03480df017203ec07680b10075037e1b683428173118c3a6815080d30084002802f00d203ec07680b9019f01cc0dc40b9852e005c05c807f00e6391205cc0731e3901a60108005005e005c1dd80fb018601cc0e6402f81da00bc7774005803a0084002803d019e042c03481b91dda034405c406980d2005c08880d1031a037c13086f303fe1bb4609880d0492295a068c01700a60342067c1ed05c6386418880cd00fa1c8c73e80bf0742014c2ba85f3088e11ec37781ff0cb900f6010803d01ee03b408580cf004200f400b810881a315d409e826107a203440b940b18bae3cc2057c1271e4101a600b8106807b03cc07680fb01fe3bbc7888f1902aa3a72002c01d004200140dc83c1007a42d4776801701d63f44061806923b900f61e080ed015e3bbc77c80170186175c0348ef6800b0074010803d000a0594058816302f2060c0ec807f03e1060677f807f1c7905e600e803d01620084002816500d31ed40344163a20243dc03f8e848163008400281650776058c05880c3030203ac2eb8f0481630eec00586b301620c9a0b2d0e305c6033487590e50782030c2eb8e7d023701bc87440058042005c87182e30622033487590e50bae43a4002806f1cf9045e3278525045500f600e802101da03dc01e811b0776045c06780c302ee049c0b285d71e51059603f83b8824f175c78f411781da03ec0b28179022e393403f8f2e822f049c7938e43022e1b44796412780fe391408b8e4b05be0f24133812682f33c747208f250da2045c79141779e56392403f8f2082cb03dc07680fb02ca073476081171d7e0b7c19e83c882cb0eec061411b81da03ec07f8f0f1bb23c347888f190782030c71f826d012a02fc23f85fe807b03cc07680fb003a008400b80ff1e2a3c4474e83b51e3217bc01e811b000b001402f812f0151058e78380c301d63fa2086c49903be0432097c1af13c6049426886b30716053202fc3370d82197200ec01d13c2008402f80bd86e20b8a02fc9e1006703ec07683711e210076019801d002e26cc0dc811100be02f2088c017077609c408f826d00fe074c04d83bb002e047c05f812f01de0d640888f04825f0734883811180a60eac224812e817b005c4d983bb01f603b40e081cd1e6e030c72286d100fe3cd40888f26803b00cc01081ed017a03340b190e905c60c442e0801d21c9058e01780ba817b00cc01081ed019a02f487482e3062200740ab90e4803b0f0485a8e1902c200740614161a16a1c8c2528e7c803b000432584a3035e156411589d5003a0c840b68a1716e20b1a05ec0fb01da03cc05d8f131e3237647868e9d1e22117c3ae87090f5602f478781558aea01f420f811b9c7e1b4478b40bd88a627d408d8c4308f610a471f4067800205dc22989f504ce1c04621403380ce02f400b83bb136606e4138811f011e01fc0e9803303ad047e08f80ef06b2030c71e411f839a030c74040bd80ce008405082e2805f03cc07680fb01fe)))) (q (q (ReplayFast.packedGroup 6 0x30d206dc3bb077e11c435f406d8782022c2e7800901b601b4088801501a602d40d9811585e61a02088c2b700da0f040458009077e043c1798385071a18f2087c5cf0d0101b606d810f002a025c036410f8b9e034c53e80f10d0101b61df83c10b060224036810b8216043c4a7410b8776051a06dc3c1048e0adc17b810b01b5043e1e083bb077e28aa06dc3c101160034087828101b60a6c52c410f8b9e038a085c3c100120efc006827704fe15ec0d1818f157e0552083c10702130c5c18a84dc820f0e14006829103460d740aa410581a600241ad81031a0a16640d1410386360c6426e40f986ca0552078c00907160e3405a40e9861a491409b8395040d01a6034811e81bf01fc01240238bae0344011809f0c960f0406f80ed1c7e176453f8e4681bf0f0404f864b1cfa17640b040d19c9203b474240538aea014c04f87db02fe034206cce3b01da39d204bc005012d035e26d8aed0b65031e38d8024817b2db413d81a305d202f204ac2e9012902f613d820d03f502ee182805f02d102b60128aff005902ae18d831d03d1004e0098b8305de0432051cb1b0b25028615c8348813714cc2d986751305025e15b8014812b0bb4129408b8eca027203fc2130cb901260698049035e0612037c0050879019e368800280c7018c07b813480c73f0c07c908080c3138404340518bb60cb2013c00507f1000e02885e10005003e2088f308007000c05680208007008415380210146000c007805100422784077809b004e05f471e4003811e003c01089e1077a047c1ac80630002000a007c02113c2003c1538e1e801f00844f083e1001e014401089e104061ff42048e8080a3001408c8021804217840288021000a01841e0864b033d0186002845a80a300145b98020805728fc01584fd172e2b7a010c00500420054028806705c6176c03090e880cf00840288e7d000a005487190e50bb6046a028c06704e2019c037800500420054028815b0602386c0be8db280df019c0028021018e0052033c051000a008400a85db00ce01bc2f9858900fe0d4c0eb809b088605f4080407f800a019c01080150bb601bc15b810a80df3c1407780eb220e3f9c21d826480cf0014010801500a2019c03f808b00de074a045c6bd02b60c040a4407f804201440338005002a177c037910080cf001400a85db21fe3c1407780df04c901460108e3d00a203bc7404051877601447418399000a0e0a028c0050047176c00a40218042019c1718023021e014415b8613093202f41f681410bb609a2011c06301560eec15b802303ad019e002802108b5008e2bd8114804300841e080230c96019c002830f2061019e0ab806680f71b2430780f107b9019e002880909fa26cc0ad864b078201ec044807f056e029c05483f704020fa43c8879501d61c143ac87a71e02375c0338f0480ff001467d407b82b620244d9864b00b214c42de854d09960cdc03d405d809e192c02e405f8782040c024864b035e08ac28c824f01ae061202ec1af06be093c06c8184805f093c29880c10d0d008e00281c5005e008c15b800504ca177c78380e900be3e22017c3c1015200ba011c08b000a3b1c074805d1eb2008c02fc05f025e0e0202ec3c10152008a02cc303009e128c0d7822b099a1252010c20900410116180803d901200140f680c500b900861e0803d004204140d380052061008632783c10152008401ec64f012e12cc017c2650047001422a402183920016002853d00410016002804500410016010802304b2054c002803d05a20cdc1568327097a1094331827f0d65008e011802f00b23c3c011802f16950166011802f1e02001404f8128805f008c050802100b201fc78f8ef7021200143258073005e3cf472381070129016602c80a10046049c02c80230222016405080230246016401080a1004602ec2ec8eee817717641e0800501ce001432583c11e320cac6288e3f0722054203fc9e10211016601080130e5a0084050802300b206ac00983c307760014034807f0175049e4f081238bb203ec78841118bb23c32084c0fb1e6102860118f051772005c396802300b23c0c77680170776060407c80c31d61008e050813d00450286011804593c20112011c10900460284088410981da008c088802321fe016417f40e387161a0201ec013044a094408681eb04421bf2011c0ed0046008413880050782192c01e80a921e900f6002801313661212011c0210046038c0a9825902121e240a98259002600f407791071d021134093403d80260014112803c8213054c12c8789000a00bc32583c102a608e40848bb1020f1bc40a840e38046008407181b901de36dc1fe81071d0212040379106820f018c0eb8013011e047c2ec910704b2017c19b82ad13c6153457440e38046008400283c10c96038c6d583fd005e39dc24080a92179038e002864b0782008c01080eb005e02a4002864b0782004c08383fd045a12040718122820f07b46b98db905521134083416181523a0a084c0e50319008e0108023021100f60a9825104b2012401e80d303150426171801301c60332011c0210212004c011415188fe1e6c3d682b31359041e23f8106821304240dc412788fe09b4083c47917421dea050c0a10009037e88386bd1d0502be11182c480b3005c011c9b30009003e87980591b6d0016011853d000a) (q (ReplayFast.packedGroup 6 0x4074021800d0d7a036402c80a91f9e0194856404389de05141a9403d805e01cc198402f80e6278401790fb13c200bc0768f24805f00bc27782fb1b1e03b46df402f808a056c27780430f3600bc40486c307ad00be277864b005e00f4234824e807b106c1eb866900f619b2017c64b09de010c3cd804709aa13f41f483f707ae11d42de864b09de010c3cd8047003600f44f084d509fa0fa41f583f7014e00bc2ed8660808f192c1dd8272808b192c27780430f36135c2ac87ad000a0eec26a84fd07d20fdc13983d7184e4182021c005060201140218047089646bc1018a7501da3d0a023c0ed1b1d010e00190c2808317741e7403f8bae00ca01bc5df006500d62ee80339dce03b4842401f9506090c55c400980120392006d07f01da3b82004c00d00ae006c1dd83c10116007c0ea80050012088c05587f7015e00fc03a807909f216cc443885f12d6231c4c685950a9203f4074400987760f04045801f000a0024023815304b203d43bb908c8013007c02480090b9600d401981b1071e00dc3174033808200cc1e080090b9e0ef4021812d026214a2021c39b0b961b7c3174041806603740048035077a0efc24e4033801200d41de85cb077e0104096838b0066172c317404180120034021813b0a9a0102021c3c1077a14a201ac0d3036a03c4096811f0a9e0492004c009006a034c0c5801f001a094403580f903d500d601a80428093089c0864043877a172c1df81e2806b0f04045801f0b9e16d4071806a803f0f0404585cf0b96007c01a8043011e18bc313829f01c60a02021c0490782022c06c8043003e002406980b70b9600343138061023a0152030c10f0069010e00f918b04fe00d41e0808b0b9e046408a4035803e01241e0808b07760ef402b801b0086023c0698035157a14cc17c867512fa24cc41c84a701961c548fc899d06fa47241708348806b010c0468139027601241e0808b0069015602085e3007d010e02483c10116007c2e5862f0c4e16d414f8aaf05020e1c1ce83c10116036400a83bd077e0b2402185330cea25f4499894b123a0abc089847f20f9010e1c783c1077a125c1ef401f80920f04045801f00c500d61e083bb021601b42d9803500a900de1de8009077e003424e84bb096a15ba00fc3bd077e028400f803700920f0404585cf0012015c00d8043011e02d45c981b300c20bcc34083c1077a14cc33a883912660a2406483790ed21c52030c3c10776021453c84f4808700dc1de83bf0b9600ce0908628803f0ef400483bf001a02cc06a806102ea05cc0c780330cc6127450584b50086010400f8087063a0a8404c4033816600240308173031e00dc0ba80d5104a01241e0808b0776003402b808f09262e4c0d9824f14f223f42d98083010e02140d182a1006502161e0808b0206046404d40838776173c1df84710bf64674482853b0cd1018606a814b006e0f041dd8009077e003402b8061092602d42bd815f0d1e21dc041808508e217ec30a828b1211018606a803700920f0404583bb077a00241df800d0cc61f7c505804309ea15ec03080d711f903561de83bf014102ce1de83bf014200dc00680d50012172c059818f01b6021c3148009147a1acc12e40db877a0efc00480b5045d02ce00480b302dd035600485cb069a0e240b5815d010602141ae833b0c520eec2e785cb077e14ec35340b3877a002404280b50fbd00de1e0808b001a00dc1de8009077e0e3c1a680b3064630b424e4037877a0efc01b80a181ba034c24e40378c4601241e0808b07760ef400485cb077e00340508663141616d424e80430082007c25a831d0536065409684f500c2068c50885fb0c2e0dbc01b85b30d9a22a441a898913261a3c2d585428143028402483c100120efc249827704fe0614082857b01aa068c081810681ab173c06a80da820f29e41e0808b0b9e04fc0848126820b29e402483c10116173c0048175029a041408382cf027e049e09286810135028600683bf00120ef41e0808b00920eec093827f0c46172c0c2857d0b7e2aac53c80a10106272430c40a18782173c1df8615178e1aac3348b130141049e2da849d096a1d2a091cc4f02371074840411387aa41fa04dc3c10776173c1de866d013502861e083bb0b6613e44c3405581422462024c04900060eec1ff4049864a046c08980550956012208dc11301a601541e0808b011a04e409d811b023e0f040d781d6823f0f041de85290259023606983c1011613740f08a0f0256023408dc0f105e9044e1e08015077606da088c11305c501b62e7806d0549042e1e083bb09e9023609c8315025501b62e7866d06ce19a202ac00d00da0e741d281110232025c08d8055011a025c00a800900b60cec08580888237173c34186a9027e077202ac5cf00a904661e085cf077a0424341852b0cae17b2088c3c101160ef429982f90222046408883c101160be41dd8ac707820ef429983bb023d04461dd8c790782022c17c83bd0a66046c09390f920ae0b74088893282370f041dd86d880db0f041dd806d0236048c07a86d8824f0eec282893305ba0a1a091c3bb18f1046e1e0806d01160be41de85330776046408d811f823e2b647ad411f8776140c49982df0341046e1e083bb158d04661e083bb077a0b94499850b0a0e1f2a088c3c1077604440f783bb077a14140a741118776) (ReplayFast.packedGroup 6 0x40048013004201fc038402193c20084807907b0bba006e01980078c9609e40034019812a079403740138012004c00080031729004e0ea807100120004550400b8002000a004c013003e002c0008009006d004e00581d500e1002e005800d8e3601c2005c46713c2002c000802080170034000802d201d00260018b9a8003002c000800901e603b438d8e9d0bba00e4753400b8002002400283128003002400280ed13c2000476f800b002e3c341098013072e17641278f1f0c86179a009c9e101da0004004800b002e02c2005c009000a03b44f080010c3a3b7a000c0190012002c00080290026002c0278009000a03b400d80d901be008c723401b81da004c005804b0012001400d8dd308fe0064000804f0056278403980590656024c4e783270c76127404885e48057001430e8ed880531874030401b8016000430e80088017006400480ed000e006c77c800b019d006e00c8009003600ac00d83c301da004c00c8009000e02e41e089f100c6001c014401b81da004c00d8577003200240038559078200c403189f100163c542eb8f13005317bc53f8257195609345b88065005100c600280ed00c201640198edd0656005c06180d908fe10bc3d487ad0fae1bc435a82350102273a00dc0190026002400280ed13c20f0400d8061007a273c021802b1dba005c04f81330186036402387528057001400380348037002400c80070012002c00980ed00e609ec02d81af00510066009801900fa0024029800501da006c76e82790c9600a605c80290f01006e009800900a603b42ee801b02ae02e200dc00502e201fc01940198026002402980f301da3a742ee85d91d4e05c4752401381ee03b400480051d5a084c38d80ff0bb2197475d400981ee022407689e1001201d476540098012099c0768013063e006435980488027099c07683c10bc2176c009801f0c9601da009c5db0bbe1acc79c400981da006c0048d790bbe17846c5801f1b01002602e80ed0026007c015800900320a3c15b801f01da178478c8dd9048201ac018401980320052018c01f0bc2029478b402b81e603b410b8e94802703cc076801302b23a52009c0ed002608a4762401380120174076803101c20c14009832b046e1d5c8ba916503ea0b540158cf0806303b400a80970bc2177c0098f1501a20cac2218011236a059c795401b80ba03b400d8799056e1d243ac85e1009a00c411b404d8bbe0154777401b80e2013400a801b01da0c7c0d780bb022e00c476a82df22e5017603880ed1d8601c40768045153100c602e832b0062016403880ed162e187400b8f1880bb0cac07683c10c9601742ec81ca80bb007c78c4031865603b400280130c96007c78c83c10bc21764054906e802700147a085df1dad001e01c864b003e27841e080a906a6017c031801304261d9464e8477169e079413386250c4200c411c836b15020b1c1fb84db000e017407685d91e5236246ef8f1f1c8e02fc227847f13b901763c482330eba1e3c1e685d90555001e00f800705264392003c3c101ce007c01c805f00c6084c0f2836900262d3c5f98c9d0abe099c30e80010eca192c05489e100ba05cc2ac80791dde3bf47868f191c7e0cac0034079803e01e407690e880f3007c0768db11cfa42d42528e1880bf001400f83770782192c05485d9000a273a009c27b0025017600f80cc8033007c1e080c300be017400c403980f201ec18f800500720c1a03dc1d5003e01ec07980030bc201c483d407b8c96007c1e085e1042101e632583c1015201e400f83f880f3001419980398c96007c4f080790072135203cc2130eca007c4f084ed09e50136026900c80eb177c2f08f0d13c2007c790406f85d20bb40d1400b8776005c005406d81da4202035c23100050196027816c80c702f40564061800a003202cceeb01da422202ac01f1df10136002806f203d012602683ca808f164c58e8336808b007c01b4043808a010c0238c4e808b01fc02a404380e60114021804700fe4202022c04300fe011c0244043808e01540248055008a011c0218aa0808f00140234021800a008480f405781f6000a024c05701f600d4024841c80af010c1ba40558fb20272024c5f106a5010e0218047856e0116039845a80871f6438d8005024500f6002803d000a3b6a01ec5d91dba00f407d8ee2807b0014017c01f007d00b600f803319b241dc039802d0892007c8448017077617bc01780c31f8606a40d2402f80e600b423489e120fa005c06c8cff0ea500b600f8033002e109c90d83db0bae420c16880a2803f027c0228047005a007c021907e803f00f40238809005e1a3c00f83b3014d007e0168045007a1124404815b06020ec42ac842d0f461c140248519049e11a4060801500aa380c6d180d9003e2daa02ac04513c2000c85b86bd1ced012619a8003060d011627782fb013e056c02282c1008a00f40238809005e1a3c28c83b1049e064c2c0846903be00540768196808b00f42248047101200bc347832b008a14641d8824f032615642c0846903be00540768b15139a1002022c02f065600f42248047063e03b407983b11d4237342ac8b20805b13bc016403d807a2022021c003217100f627780c507ad00be277802f013e00b61cf802c805f01cc017864b09de27841dd909d1dd600f41d884d502b6027c2ac85191c16))) (q (ReplayFast.packedGroup 4 0x6da007c0050002178408880050006000400980ed0bb6177c33983bb001e3cca009c0fb0005003615b800480070024001800a8013002403881d5000b00540098005001a002200ac0010026005400b801f0046176400d8019004210540134019842600643229270804f00040109106804b00040c381008047000401d82130cba0e82010c0fb01de066a00fc0130f02005200dc0010985005e0008110802b004c00a8017000a313a00bc001000a3b8a00ac005000203bc03640138002116a005c0010371002662780010235001e10c80018002176c00080090026005400f817b0016001a00ac0070012002c86e40138bbe0002003c00700120092000c00700020054002801b000e000400a80050056007c0008015000e001401985d7000e001400940018042005c000800500461764810801f0869008e0008009000a008400590288043002400b8021003e08fa010c009002e009c0004017801600060008009000e005c80b80510012001c0008017008a405a00bc007005e00040038bba800300040048023002e007c00383c100523b9407580c3004100a6003803e804b000401440238046001e0038b4f042601c2003c0c7000200940038009074100ae00480408053420c01782bc804700241a3402180123f6c0018fca8027002400090828013) (q (ReplayFast.packedGroup 2 0x9400381d704060b7c209814303e5004600080150222000c00080ed01f6005c04783bb0022007200bc00f0006005c1dd8011000e000c00680010016002407d80ed00d2019c79b40178012002c00a8001001a000c00b80fb2256019c7434017802a000400780090016015c89440158bc20012009c0050002) (ReplayFast.packedGroup 0 0x34008800f00020024001800b000a03ec0768f370026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36822 : (runProg 6 (evenMask 217) (s36822,get4 s36822 0) p36822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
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
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h85 h89 h110 h111 h115 h116 h119 h124 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s36822 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7460,(R u65 Z20 65)⟩,⟨Z990,(R Z4965 u127 127),Z990,Z990⟩,⟨Z1840,Z6046,Z1840,Z1840⟩,⟨Z2748,(R Z6959 u85 85),Z2748,Z2748⟩⟩,⟨⟨Z293,Z4154,(R Z7581 u89 89),Z293⟩,⟨(R Z1195 u85 85),(R Z5182 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1998 u55 55),(R Z6248 u85 85),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R (R Z3047 u115 115) u124 124) u127 127),(R Z7121 u89 89),(R (R (R Z3047 u115 115) u124 124) u127 127),(R (R (R Z3047 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u9 Z465 9),Z4402,(R Z7709 u89 89),(R u9 Z465 9)⟩,⟨(R u32 Z1418 32),Z5455,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2198,(R Z6468 u85 85),Z2198,Z2198⟩,⟨Z3352,(R (R Z7240 u74 74) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z680,Z4650,Z680,Z680⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6754 u74 74),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3615,(R Z7344 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z3990,(R Z7502 u85 85),Z160⟩,⟨(R u116 Z1028 116),(R Z5054 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1863 116),Z6098,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 Z2817 119),(R Z6987 u89 89),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z328,Z4212,Z7609,Z328⟩,⟨(R u96 Z1238 96),Z5224,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z6314,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3141,(R Z7180 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z548,(R Z4458 u124 124),Z7743,Z548⟩,⟨Z1466,Z5501,Z1466,Z1466⟩,⟨Z2229,(R Z6524 u89 89),Z2229,Z2229⟩,⟨Z3432,(R Z7262 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z740,(R Z4706 u127 127),Z740,Z740⟩,⟨(R u96 Z1646 96),Z5807,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z6803,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3660,Z7376,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4050,Z7522,(R Z189 u67 67)⟩,⟨Z1101,Z5089,Z1101,Z1101⟩,⟨Z1919,Z6152,Z1919,Z1919⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7044 u74 74),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z356,Z4274,(R (R Z7641 u85 85) u89 89),Z356⟩,⟨Z1329,Z5278,Z1329,Z1329⟩,⟨(R u112 Z2071 112),Z6368,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3184,(R Z7201 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R Z612 u74 74),Z4514,Z7781,(R Z612 u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5594,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z6592,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3465,(R Z7291 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4773,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5860 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),Z6845,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3719,Z7410,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4098,Z7545,(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1145 u85 85),Z5139,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1954,(R Z6194 u74 74),Z1954,Z1954⟩,⟨Z2965,Z7074,Z2965,Z2965⟩⟩,⟨⟨Z401,Z4338,(R Z7685 u85 85),Z401⟩,⟨Z1376,(R Z5417 u127 127),Z1376,Z1376⟩,⟨Z2146,Z6412,Z2146,Z2146⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7219 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z652,Z4570,Z652,Z652⟩,⟨(R u96 Z1549 96),(R Z5671 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,Z6704,Z2308,Z2308⟩,⟨Z3527,Z7317,Z3527,Z3527⟩⟩,⟨⟨Z923,(R Z4900 u127 127),Z923,Z923⟩,⟨Z1765,(R Z5964 u74 74),Z1765,Z1765⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6914 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3830,(R Z7435 u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,Z7473,(R u65 Z30 65)⟩,⟨(R Z1014 u52 52),Z4996,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1847 116),(R Z6054 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u50 Z2753 50),Z6969,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z297,Z4166,(R Z7587 u89 89),Z297⟩,⟨(R u32 Z1209 32),(R Z5186 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6264,Z2004,Z2004⟩,⟨Z3075,Z7134,Z3075,Z3075⟩⟩,⟨⟨Z478,Z4416,(R Z7715 u89 89),Z478⟩,⟨(R u32 Z1425 32),Z5476,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2208,(R Z6494 u89 89),Z2208,Z2208⟩,⟨Z3378,(R (R Z7246 u74 74) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z694,Z4660,Z694,Z694⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R Z6759 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3619,(R Z7350 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4002,(R Z7507 u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨(R u116 Z1034 116),Z5058,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1873,Z6106,Z1873,Z1873⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z6998,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨Z335,Z4228,Z7616,Z335⟩,⟨(R u96 Z1245 96),(R Z5257 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z6340,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3153 u127 127),(R Z7186 u74 74),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z561 u73 73),Z4474,Z7752,(R Z561 u73 73)⟩,⟨Z1483,(R Z5508 u127 127),Z1483,Z1483⟩,⟨(R Z2236 u111 111),Z6536,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3437,(R Z7267 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z747,(R (R Z4726 u124 124) u127 127),Z747,Z747⟩,⟨(R u96 Z1650 96),Z5812,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6817,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3666,Z7390,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,Z7528,(R u65 Z221 65)⟩,⟨Z1105,Z5098,Z1105,Z1105⟩,⟨Z1924,(R Z6174 u74 74),Z1924,Z1924⟩,⟨(R u113 Z2924 113),(R Z7050 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z374,Z4290,(R Z7647 u85 85),Z374⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5284 u127 127),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨Z3202,(R Z7205 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R Z617 u74 74),Z4530,Z7794,(R Z617 u74 74)⟩,⟨(R u32 Z1521 32),Z5618,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z6628,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3501,(R Z7295 u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4804,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u50 Z1726 50),(R Z5865 u127 127),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2515 113),(R Z6889 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3758,Z7416,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z277,Z4114,Z7551,Z277⟩,⟨Z1149,Z5146,Z1149,Z1149⟩,⟨Z1962,(R Z6202 u74 74),Z1962,Z1962⟩,⟨(R (R Z2993 u114 114) u124 124),(R Z7083 u85 85),(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z4358 u124 124),(R Z7692 u89 89),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨Z2162,Z6424,Z2162,Z2162⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7225 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z659,Z4594,Z659,Z659⟩,⟨(R u96 Z1559 96),Z5678,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z6717,Z2313,Z2313⟩,⟨Z3536,Z7322,Z3536,Z3536⟩⟩,⟨⟨(R Z933 u114 114),Z4910,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5984 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6934 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3858,(R Z7441 u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3883,Z7491,(R u65 Z65 65)⟩,⟨Z1018,Z5022,Z1018,Z1018⟩,⟨(R u116 Z1852 116),Z6063,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2775,(R Z6973 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z308,Z4182,Z7594,Z308⟩,⟨(R u32 Z1216 32),Z5197,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6288,Z2010,Z2010⟩,⟨Z3108,Z7157,Z3108,Z3108⟩⟩,⟨⟨Z519,Z4430,(R Z7726 u89 89),Z519⟩,⟨(R u32 Z1432 32),(R Z5480 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,(R Z6504 u89 89),Z2212,Z2212⟩,⟨Z3388,(R Z7250 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4670 u127 127),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R Z1624 u127 127),(R Z5749 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2361 48),Z6766,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3642,Z7355,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z181,Z4018,(R Z7512 u89 89),Z181⟩,⟨(R (R Z1064 u17 17) u53 53),Z5063,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨Z2840,Z7020,Z2840,Z2840⟩⟩,⟨⟨Z342,(R Z4242 u124 124),Z7631,Z342⟩,⟨(R (R Z1276 u17 17) u57 57),Z5261,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6352,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3157 u127 127),(R (R Z7191 u74 74) u89 89),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z587,Z4490,Z7767,Z587⟩,⟨Z1489,Z5540,Z1489,Z1489⟩,⟨(R Z2240 u111 111),Z6552,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3454,(R Z7273 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z762,Z4743,Z762,Z762⟩,⟨(R u96 Z1654 96),(R Z5816 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z6829 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3675,(R Z7400 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4074,Z7532,(R u65 Z233 65)⟩,⟨Z1133,Z5110,Z1133,Z1133⟩,⟨Z1932,(R Z6184 u74 74),Z1932,Z1932⟩,⟨(R u113 Z2936 113),(R Z7056 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,(R Z4310 u127 127),(R Z7657 u85 85),Z379⟩,⟨(R (R Z1358 u74 74) u89 89),Z5305,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2121,Z6396,Z2121,Z2121⟩,⟨(R Z3210 u110 110),(R Z7210 u74 74),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z622,Z4538,Z7801,Z622⟩,⟨(R u32 Z1531 32),Z5625,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z6642,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3512,Z7299,Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4830,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R (R Z5872 u124 124) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z6903 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3762,(R (R Z7423 u85 85) u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z284,Z4126,Z7564,Z284⟩,⟨(R Z1173 u55 55),Z5160,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1971 u110 110),(R Z6214 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2998 u114 114) u124 124),Z7090,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4374,(R Z7697 u89 89),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1406,Z5436,Z1406,Z1406⟩,⟨Z2176,Z6448,Z2176,Z2176⟩,⟨Z3328,(R (R Z7229 u74 74) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z667 u73 73),Z4606,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1573 32),Z5700,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,(R Z6731 u74 74),Z2319,Z2319⟩,⟨Z3564,Z7330,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4923,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6004,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2712 113),(R Z6948 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3862,Z7446,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3974,Z7498,(R Z87 u74 74)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z1857,Z6076,Z1857,Z1857⟩,⟨(R Z2782 u114 114),(R Z6982 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4198,Z7598,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5213,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),(R Z6304 u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7176 u74 74) u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u9 Z528 9),Z4444,Z7736,(R u9 Z528 9)⟩,⟨(R u96 Z1450 96),Z5492,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2219,(R Z6508 u89 89),Z2219,Z2219⟩,⟨Z3394,(R Z7256 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z724,Z4686,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5796,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6782 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3649,Z7368,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z185,Z4028,(R Z7517 u89 89),Z185⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨Z1906,(R Z6126 u89 89),Z1906,Z1906⟩,⟨(R Z2866 u52 52),(R Z7039 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z349 u67 67),Z4258,(R (R Z7635 u85 85) u89 89),(R Z349 u67 67)⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨(R u112 Z2064 112),(R Z6360 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3179,(R Z7195 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z599,(R Z4502 u124 124),Z7775,Z599⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5580 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z6568,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3460,(R Z7284 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R Z773 u111 111),Z4757,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u96 Z1658 96),(R (R Z5851 u124 124) u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),(R Z6834 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3684,Z7404,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z261,Z4086,Z7539,Z261⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨Z1948,(R (R Z6190 u74 74) u89 89),Z1948,Z1948⟩,⟨Z2959,Z7067,Z2959,Z2959⟩⟩,⟨⟨Z386,Z4322,(R Z7670 u85 85),Z386⟩,⟨Z1369,Z5314,Z1369,Z1369⟩,⟨(R Z2135 u73 73),(R Z6404 u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3234,(R (R Z7215 u74 74) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u9 Z631 9),Z4554,Z7830,(R u9 Z631 9)⟩,⟨(R u32 Z1535 32),(R Z5652 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,Z6680,Z2295,Z2295⟩,⟨Z3521,(R Z7309 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R u50 Z896 50),(R Z4858 u127 127),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1760,Z5954,Z1760,Z1760⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6907 u74 74),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3826,(R Z7427 u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z289,Z4138,(R Z7573 u85 85),Z289⟩,⟨Z1191,Z5167,Z1191,Z1191⟩,⟨(R Z1976 u110 110),(R Z6232 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3009,(R Z7113 u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4390,(R Z7703 u89 89),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1410 u89 89),(R Z5440 u124 124),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6458 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3337,(R (R Z7235 u74 74) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z676,(R Z4620 u127 127),Z676,Z676⟩,⟨(R u32 Z1577 32),Z5720,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,(R Z6750 u74 74),Z2341,Z2341⟩,⟨Z3591,(R Z7335 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4953,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1819,(R Z6036 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2724 113),Z6954,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3868,Z7452,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7466,(R u65 Z22 65)⟩,⟨Z992,Z4971,Z992,Z992⟩,⟨(R Z1843 u52 52),Z6048,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2749,(R Z6960 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z294,Z4158,(R Z7583 u89 89),Z294⟩,⟨Z1201,Z5183,Z1201,Z1201⟩,⟨Z1999,(R Z6250 u89 89),Z1999,Z1999⟩,⟨(R (R Z3049 u115 115) u124 124),(R Z7123 u89 89),(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩⟩,⟨⟨Z471,Z4406,(R Z7710 u89 89),Z471⟩,⟨(R u32 Z1419 32),Z5459,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,(R Z6476 u85 85),Z2203,Z2203⟩,⟨Z3359,(R (R Z7241 u74 74) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z681,Z4652,Z681,Z681⟩,⟨(R u32 Z1582 32),(R Z5731 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2346 u110 110),(R Z6755 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3616,(R Z7345 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3994,(R Z7503 u85 85),Z161⟩,⟨Z1029,(R (R Z5055 u124 124) u127 127),Z1029,Z1029⟩,⟨(R u116 Z1864 116),Z6100,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u119 Z2823 119),(R Z6989 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z329,Z4218,Z7611,Z329⟩,⟨(R u96 Z1241 96),Z5230,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z6320,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3150,(R Z7181 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z557,Z4462,Z7747,Z557⟩,⟨Z1476,(R Z5502 u127 127),Z1476,Z1476⟩,⟨Z2230,(R Z6525 u89 89),Z2230,Z2230⟩,⟨Z3433,(R Z7263 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z741,(R Z4718 u127 127),Z741,Z741⟩,⟨(R u96 Z1647 96),Z5809,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z6807 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3661,Z7380,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4054,Z7523,(R Z190 u67 67)⟩,⟨Z1102,Z5091,Z1102,Z1102⟩,⟨Z1920,Z6160,Z1920,Z1920⟩,⟨(R u116 Z2878 116),(R Z7045 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z359,Z4278,(R (R Z7642 u85 85) u89 89),Z359⟩,⟨Z1333,Z5280,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z6370,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3189,(R Z7202 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R Z613 u74 74),Z4518,Z7788,(R Z613 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5596,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z6604,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3467,(R Z7292 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4776,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R (R Z5861 u124 124) u127 127),Z1712,Z1712⟩,⟨(R u112 Z2484 112),Z6867,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3733,(R Z7412 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4102,Z7547,(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1146 u85 85),Z5143,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1956,(R Z6196 u74 74),Z1956,Z1956⟩,⟨Z2978,Z7075,Z2978,Z2978⟩⟩,⟨⟨Z403,Z4342,(R Z7688 u89 89),Z403⟩,⟨Z1378,Z5418,Z1378,Z1378⟩,⟨Z2156,Z6414,Z2156,Z2156⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7220 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z653,(R Z4578 u124 124),Z653,Z653⟩,⟨(R u96 Z1556 96),Z5673,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,Z6708,Z2310,Z2310⟩,⟨Z3528,Z7318,Z3528,Z3528⟩⟩,⟨⟨Z926,(R (R Z4902 u124 124) u127 127),Z926,Z926⟩,⟨Z1770,Z5972,Z1770,Z1770⟩,⟨(R u116 Z2673 116),(R Z6915 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3831,(R Z7436 u89 89),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3879,Z7482,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R Z1015 u52 52),(R Z5001 u127 127),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1848,(R Z6056 u85 85),Z1848,Z1848⟩,⟨Z2754,Z6970,Z2754,Z2754⟩⟩,⟨⟨Z298,Z4170,Z7589,Z298⟩,⟨(R u32 Z1210 32),(R Z5189 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2006 119),Z6276,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z3077 u52 52),Z7145,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z512,(R Z4418 u127 127),(R Z7716 u89 89),Z512⟩,⟨(R u32 Z1426 32),Z5477,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,(R Z6496 u89 89),Z2209,Z2209⟩,⟨Z3380,(R (R Z7247 u74 74) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4662 u124 124),Z695,Z695⟩,⟨(R u96 Z1603 96),(R Z5744 u124 124),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R Z6761 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3620,(R Z7351 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z178,Z4006,(R Z7509 u85 85),Z178⟩,⟨(R u116 Z1035 116),Z5059,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6108,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6999,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z336,Z4230,Z7617,Z336⟩,⟨(R u96 Z1247 96),Z5258,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6344,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3154 u127 127),(R Z7188 u74 74),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4478,Z7753,(R (R Z562 u67 67) u73 73)⟩,⟨Z1484,(R Z5531 u127 127),Z1484,Z1484⟩,⟨(R Z2237 u111 111),Z6540,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3439,(R Z7269 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z748,(R Z4730 u127 127),Z748,Z748⟩,⟨(R u96 Z1651 96),(R Z5813 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R (R Z6818 u85 85) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3668,Z7395,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4066,Z7529,(R u65 Z225 65)⟩,⟨Z1114,Z5100,Z1114,Z1114⟩,⟨Z1927,(R Z6176 u74 74),Z1927,Z1927⟩,⟨(R u113 Z2927 113),(R Z7051 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z375,Z4294,(R Z7649 u85 85),Z375⟩,⟨(R Z1355 u89 89),Z5287,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2084,Z6384,Z2084,Z2084⟩,⟨(R Z3205 u110 110),(R Z7206 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z618,Z4532,Z7796,Z618⟩,⟨(R u32 Z1522 32),Z5621,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6634,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3505,(R Z7296 u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4808,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u50 Z1729 50),(R Z5868 u127 127),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u113 Z2516 113),Z6896,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3759,Z7418,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z281,(R Z4118 u127 127),Z7558,Z281⟩,⟨Z1151,(R Z5147 u127 127),Z1151,Z1151⟩,⟨Z1963,(R Z6205 u74 74),Z1963,Z1963⟩,⟨(R (R Z2994 u114 114) u124 124),(R Z7084 u89 89),(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4362,(R Z7694 u89 89),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1395,Z5433,Z1395,Z1395⟩,⟨Z2164,Z6432,Z2164,Z2164⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7226 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z660,Z4596,Z660,Z660⟩,⟨(R u96 Z1560 96),(R Z5679 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,Z6718,Z2314,Z2314⟩,⟨Z3540,Z7323,Z3540,Z3540⟩⟩,⟨⟨(R Z934 u114 114),Z4916,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5986 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z6935 u89 89),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124)⟩,⟨Z3859,(R Z7442 u89 89),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3884,Z7493,(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),Z5025,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1853,Z6064,Z1853,Z1853⟩,⟨Z2776,(R Z6974 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z309,(R Z4186 u127 127),Z7595,Z309⟩,⟨(R u32 Z1218 32),Z5203,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2013 119),Z6296,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3109,Z7166,Z3109,Z3109⟩⟩,⟨⟨Z522,Z4434,(R Z7730 u89 89),Z522⟩,⟨(R u96 Z1440 96),Z5484,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,(R Z6505 u89 89),Z2214,Z2214⟩,⟨Z3390,(R Z7252 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4672 u127 127),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1629 32),(R Z5752 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R Z6768 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3644,Z7357,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z182,Z4022,(R Z7513 u89 89),Z182⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5065,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1900,Z6114,Z1900,Z1900⟩,⟨(R (R Z2862 u52 52) u55 55),Z7029,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z346,Z4246,Z7632,Z346⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨(R u48 Z2050 48),(R Z6354 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3158,(R Z7192 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z588,Z4492,Z7768,Z588⟩,⟨Z1490,(R Z5541 u127 127),Z1490,Z1490⟩,⟨(R Z2241 u111 111),Z6557,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3455,(R Z7275 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z764,(R Z4750 u127 127),Z764,Z764⟩,⟨(R u96 Z1655 96),(R Z5834 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2459 48),(R Z6830 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3677,Z7401,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4078,Z7534,(R u65 Z238 65)⟩,⟨Z1134,(R Z5114 u127 127),Z1134,Z1134⟩,⟨Z1934,(R (R Z6186 u74 74) u85 85),Z1934,Z1934⟩,⟨Z2946,(R Z7057 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4314,(R Z7659 u85 85),Z380⟩,⟨(R Z1359 u74 74),(R Z5306 u127 127),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2131 u73 73),Z6398,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3223,(R Z7212 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R u9 Z624 9),(R Z4542 u124 124),Z7811,(R u9 Z624 9)⟩,⟨(R u32 Z1532 32),Z5634,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6644,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3514,Z7300,Z3514,Z3514⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4848 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z5934,Z1753,Z1753⟩,⟨(R u113 Z2520 113),(R Z6904 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3763,(R Z7424 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z286,Z4130,Z7565,Z286⟩,⟨Z1180,Z5161,Z1180,Z1180⟩,⟨(R Z1972 u110 110),(R Z6216 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2999,Z7092,Z2999,Z2999⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4378,(R Z7698 u89 89),(R u9 (R u1 Z420 1) 9)⟩,⟨(R Z1407 u89 89),Z5437,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2183 u110 110),(R (R Z6450 u85 85) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3331,(R (R Z7230 u74 74) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z669 u73 73),(R Z4610 u124 124),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1574 32),(R Z5704 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R Z6737 u89 89),Z2338,Z2338⟩,⟨Z3566,Z7331,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4926,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6012,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2713 113),Z6949,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3863,Z7448,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3978,Z7499,Z141⟩,⟨(R u116 Z1024 116),(R Z5046 u127 127),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1858 116),Z6084,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2783 u114 114),(R Z6983 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4202,Z7603,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5214,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2022 119),(R Z6306 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7177 u74 74) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z531,Z4446,Z7738,Z531⟩,⟨(R u96 Z1451 96),(R Z5493 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R Z6514 u89 89),Z2223,Z2223⟩,⟨Z3395,(R Z7257 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z735,(R Z4690 u127 127),Z735,Z735⟩,⟨(R u96 Z1643 96),Z5798,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z6792,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3651,Z7369,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z186,Z4030,(R Z7519 u89 89),Z186⟩,⟨Z1096,(R Z5070 u124 124),Z1096,Z1096⟩,⟨Z1907,Z6138,Z1907,Z1907⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7040 u74 74),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4262,(R (R Z7636 u85 85) u89 89),(R Z352 u67 67)⟩,⟨Z1316,(R Z5267 u127 127),Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z6362,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3180,(R Z7197 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z600,Z4506,Z7777,Z600⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5583 u127 127),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6570,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3462,(R Z7285 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R Z774 u111 111),Z4760,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5852 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6836 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3708,Z7406,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z262,Z4090,Z7541,Z262⟩,⟨(R Z1142 u85 85),Z5123,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1950,(R (R Z6191 u74 74) u89 89),Z1950,Z1950⟩,⟨(R u50 Z2960 50),(R Z7070 u85 85),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z391,Z4326,(R Z7672 u85 85),Z391⟩,⟨Z1371,(R Z5362 u127 127),Z1371,Z1371⟩,⟨Z2136,(R Z6406 u89 89),Z2136,Z2136⟩,⟨(R Z3235 u55 55),(R (R Z7216 u74 74) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z634,Z4556,Z7832,Z634⟩,⟨(R u96 Z1546 96),Z5658,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2303,Z6684,Z2303,Z2303⟩,⟨Z3522,Z7311,Z3522,Z3522⟩⟩,⟨⟨(R u50 Z898 50),(R Z4867 u127 127),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1761 u114 114),Z5955,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6908 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3827,(R Z7429 u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z290,Z4142,(R Z7578 u89 89),Z290⟩,⟨(R u119 Z1192 119),Z5173,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨Z3018,(R Z7117 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4394,(R Z7704 u89 89),(R u9 (R u1 Z426 1) 9)⟩,⟨(R Z1412 u89 89),(R Z5442 u127 127),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6462 u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3339,(R (R Z7236 u74 74) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z677,Z4626,Z677,Z677⟩,⟨(R u32 Z1578 32),Z5721,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6751 u74 74),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3595,(R Z7341 u85 85),Z3595,Z3595⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4957,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1820,Z6039,Z1820,Z1820⟩,⟨Z2734,Z6956,Z2734,Z2734⟩,⟨Z3869,Z7453,Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3876,Z7467,(R u65 Z23 65)⟩,⟨Z997,Z4982,Z997,Z997⟩,⟨(R Z1844 u52 52),Z6050,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2750,Z6961,Z2750,Z2750⟩⟩,⟨⟨Z295,Z4162,(R Z7585 u89 89),Z295⟩,⟨(R u32 Z1203 32),(R Z5184 u124 124),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2001 u55 55),(R Z6252 u89 89),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z7125 u89 89),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z472,Z4408,(R Z7711 u89 89),Z472⟩,⟨(R u32 Z1420 32),(R Z5463 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,(R Z6484 u85 85),Z2204,Z2204⟩,⟨Z3372,(R (R Z7243 u74 74) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z692,Z4654,Z692,Z692⟩,⟨(R u96 Z1599 96),Z5733,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),(R Z6756 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3617,(R Z7346 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3996,(R Z7504 u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨(R u116 Z1030 116),(R Z5056 u127 127),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1866,(R Z6102 u74 74),Z1866,Z1866⟩,⟨(R u119 Z2829 119),(R Z6990 u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z330,Z4222,Z7613,Z330⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z6324,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3151,(R Z7183 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4466 u127 127),Z7749,(R (R Z559 u67 67) u73 73)⟩,⟨Z1477,(R Z5505 u127 127),Z1477,Z1477⟩,⟨Z2231,(R Z6528 u89 89),Z2231,Z2231⟩,⟨Z3434,(R Z7264 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z745,(R Z4720 u127 127),Z745,Z745⟩,⟨(R u96 Z1648 96),(R Z5810 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z6809,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3663,Z7381,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4058,Z7524,(R Z191 u67 67)⟩,⟨Z1103,Z5093,Z1103,Z1103⟩,⟨Z1922,Z6168,Z1922,Z1922⟩,⟨(R u116 Z2879 116),(R Z7046 u74 74),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z365,Z4286,(R Z7643 u85 85),Z365⟩,⟨Z1348,Z5281,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z6372,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3191,(R (R Z7203 u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z614 u74 74),Z4522,Z7789,(R Z614 u74 74)⟩,⟨Z1519,(R Z5597 u127 127),Z1519,Z1519⟩,⟨(R u48 Z2259 48),Z6612,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,Z7293,Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4779,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R Z5862 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z6883,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3741,Z7413,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4106,Z7549,(R (R Z272 u2 2) u5 5)⟩,⟨Z1147,Z5144,Z1147,Z1147⟩,⟨Z1957,(R Z6198 u74 74),Z1957,Z1957⟩,⟨Z2982,Z7080,Z2982,Z2982⟩⟩,⟨⟨Z404,Z4346,(R Z7689 u89 89),Z404⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2158,Z6418,Z2158,Z2158⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7222 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z654,(R Z4586 u127 127),Z654,Z654⟩,⟨(R u96 Z1557 96),Z5674,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,Z6712,Z2311,Z2311⟩,⟨Z3531,(R Z7320 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R Z931 u114 114),(R Z4903 u127 127),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5976,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),Z6930,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124)⟩,⟨Z3832,(R Z7437 u89 89),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7489 u85 85),(R u65 Z62 65)⟩,⟨Z1016,Z5007,Z1016,Z1016⟩,⟨(R u116 Z1850 116),(R Z6058 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2770,(R (R Z6971 u85 85) u89 89),Z2770,Z2770⟩⟩,⟨⟨Z299,Z4172,Z7590,Z299⟩,⟨(R u32 Z1212 32),(R (R Z5191 u124 124) u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z6285,Z2007,Z2007⟩,⟨(R Z3078 u52 52),Z7151,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u9 Z513 9),Z4422,(R Z7717 u89 89),(R u9 Z513 9)⟩,⟨(R u32 Z1430 32),(R Z5478 u124 124),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2210,(R Z6498 u89 89),Z2210,Z2210⟩,⟨Z3384,(R Z7248 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z697,(R Z4664 u124 124),Z697,Z697⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R Z6762 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3632,Z7353,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z179,Z4010,(R Z7510 u85 85),Z179⟩,⟨Z1036,Z5060,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6110,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z7000,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z340,Z4234,Z7626,Z340⟩,⟨Z1250,Z5259,Z1250,Z1250⟩,⟨(R u48 Z2045 48),Z6348,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3155 u127 127),(R Z7189 u74 74),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4482,Z7760,(R (R Z564 u67 67) u73 73)⟩,⟨Z1485,Z5537,Z1485,Z1485⟩,⟨(R Z2238 u111 111),Z6541,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3451,(R Z7270 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z749,(R Z4732 u127 127),Z749,Z749⟩,⟨(R u96 Z1652 96),(R Z5814 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R Z6827 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3670,Z7397,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4068,Z7530,(R u65 Z227 65)⟩,⟨Z1119,(R Z5101 u127 127),Z1119,Z1119⟩,⟨Z1930,(R Z6178 u74 74),Z1930,Z1930⟩,⟨(R u113 Z2930 113),(R Z7052 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,(R Z4302 u124 124),(R Z7651 u85 85),Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z5303,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2110,Z6390,Z2110,Z2110⟩,⟨(R Z3207 u110 110),(R Z7207 u74 74),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u9 Z619 9),Z4534,Z7798,(R u9 Z619 9)⟩,⟨(R u32 Z1523 32),Z5623,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z6636,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3506,Z7297,Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4812 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z5870 u124 124) u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2517 113),(R Z6901 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3760,Z7421,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z282,Z4122,Z7559,Z282⟩,⟨Z1160,Z5158,Z1160,Z1160⟩,⟨Z1966,(R Z6206 u74 74),Z1966,Z1966⟩,⟨(R (R Z2996 u114 114) u124 124),Z7085,(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z4366 u127 127),(R Z7695 u89 89),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1403,Z5434,Z1403,Z1403⟩,⟨Z2165,Z6440,Z2165,Z2165⟩,⟨Z3320,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z665 u73 73),Z4598,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1561 96),(R Z5692 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z6720 u89 89),Z2315,Z2315⟩,⟨Z3543,Z7325,Z3543,Z3543⟩⟩,⟨⟨Z936,Z4919,Z936,Z936⟩,⟨Z1796,Z5992,Z1796,Z1796⟩,⟨(R (R u116 (R Z2680 u114 114) 116) u124 124),Z6945,(R (R u116 (R Z2680 u114 114) 116) u124 124),(R (R u116 (R Z2680 u114 114) 116) u124 124)⟩,⟨Z3860,(R Z7443 u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3885,Z7494,(R u65 Z68 65)⟩,⟨Z1021,Z5027,Z1021,Z1021⟩,⟨(R u116 Z1854 116),Z6066,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2780,(R Z6977 u85 85),Z2780,Z2780⟩⟩,⟨⟨Z310,Z4190,Z7596,Z310⟩,⟨(R u32 Z1219 32),Z5209,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2015 119),Z6298,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3115,(R Z7174 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u9 Z524 9),Z4438,(R Z7732 u89 89),(R u9 Z524 9)⟩,⟨(R u96 Z1444 96),Z5486,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,(R Z6506 u89 89),Z2217,Z2217⟩,⟨Z3392,(R Z7254 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R Z721 u110 110),Z4674,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1633 32),(R Z5785 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z6777,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3645,Z7359,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z183,Z4024,(R Z7514 u89 89),Z183⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5066,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1901,Z6116,Z1901,Z1901⟩,⟨(R Z2864 u55 55),Z7030,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z347 u67 67),(R Z4250 u127 127),(R (R Z7633 u85 85) u89 89),(R Z347 u67 67)⟩,⟨Z1312,Z5264,Z1312,Z1312⟩,⟨(R u112 Z2058 112),(R Z6356 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3163,(R Z7193 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z590,Z4494,Z7769,Z590⟩,⟨Z1502,Z5551,Z1502,Z1502⟩,⟨Z2242,Z6560,Z2242,Z2242⟩,⟨Z3456,(R Z7276 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z767,Z4751,Z767,Z767⟩,⟨(R u96 Z1656 96),(R Z5837 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z6831 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3679,Z7402,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4080,Z7536,(R Z244 u85 85)⟩,⟨Z1138,Z5116,Z1138,Z1138⟩,⟨Z1937,(R (R Z6188 u74 74) u85 85),Z1937,Z1937⟩,⟨(R u50 Z2957 50),Z7060,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z382,Z4318,(R Z7660 u85 85),Z382⟩,⟨Z1360,(R Z5309 u127 127),Z1360,Z1360⟩,⟨(R Z2133 u73 73),Z6400,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3232 u55 55),(R Z7213 u74 74),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u9 Z625 9),Z4546,Z7817,(R u9 Z625 9)⟩,⟨(R u32 Z1533 32),Z5636,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z6648,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3515,Z7305,Z3515,Z3515⟩⟩,⟨⟨Z883,Z4850,Z883,Z883⟩,⟨Z1756,Z5946,Z1756,Z1756⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6905 u74 74) u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3764,(R Z7425 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z287,Z4134,Z7566,Z287⟩,⟨(R u119 Z1181 119),Z5163,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1974 u110 110),(R Z6221 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3005,(R Z7096 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4382,(R Z7700 u89 89),(R u9 (R u1 Z421 1) 9)⟩,⟨(R Z1408 u89 89),Z5438,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6452 u85 85) u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3333,(R (R Z7231 u74 74) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z670 u73 73),Z4614,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1575 32),(R (R Z5706 u124 124) u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R Z6748 u74 74),Z2339,Z2339⟩,⟨Z3572,(R (R Z7332 u85 85) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4929,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6020,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6950,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3864,Z7450,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3982,Z7500,Z158⟩,⟨(R u116 Z1025 116),(R Z5051 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1859,Z6092,Z1859,Z1859⟩,⟨(R Z2785 u114 114),(R Z6984 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4206,Z7604,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z5217,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u111 111),(R Z6308 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3138,(R Z7178 u74 74),Z3138,Z3138⟩⟩,⟨⟨Z544,Z4448,Z7739,Z544⟩,⟨(R u96 Z1456 96),(R Z5498 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,(R Z6516 u89 89),Z2224,Z2224⟩,⟨Z3397,(R Z7258 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z737,(R Z4692 u127 127),Z737,Z737⟩,⟨(R u96 Z1644 96),(R Z5799 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6793,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3654,Z7370,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z187,(R Z4038 u124 124),(R Z7520 u89 89),Z187⟩,⟨Z1099,Z5071,Z1099,Z1099⟩,⟨Z1911,Z6140,Z1911,Z1911⟩,⟨(R u119 Z2869 119),(R (R Z7042 u74 74) u89 89),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z353,Z4266,(R (R Z7638 u85 85) u89 89),Z353⟩,⟨Z1317,Z5272,Z1317,Z1317⟩,⟨(R u112 Z2067 112),Z6364,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3181,(R Z7199 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z601,(R Z4510 u127 127),Z7779,Z601⟩,⟨(R Z1515 u89 89),(R Z5586 u127 127),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2249 48),Z6572,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3463,(R Z7286 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R Z775 u111 111),Z4763,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5857 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),(R Z6837 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3710,Z7408,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z263,Z4094,Z7543,Z263⟩,⟨(R Z1143 u85 85),Z5129,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1951,(R (R Z6192 u74 74) u89 89),Z1951,Z1951⟩,⟨(R u50 Z2961 50),(R Z7071 u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z392,Z4330,(R Z7679 u85 85),Z392⟩,⟨Z1374,Z5368,Z1374,Z1374⟩,⟨Z2144,(R Z6408 u89 89),Z2144,Z2144⟩,⟨(R Z3236 u55 55),(R Z7217 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z647,Z4562,Z7852,Z647⟩,⟨(R u96 Z1547 96),Z5661,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z6686,Z2305,Z2305⟩,⟨Z3524,Z7312,Z3524,Z3524⟩⟩,⟨⟨Z920,Z4868,Z920,Z920⟩,⟨(R Z1762 u114 114),Z5956,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6910 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3828,(R Z7433 u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z291,Z4146,(R Z7579 u89 89),Z291⟩,⟨(R u119 Z1193 119),Z5176,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1988,Z6244,Z1988,Z1988⟩,⟨Z3041,(R Z7118 u89 89),Z3041,Z3041⟩⟩,⟨⟨(R u9 Z460 9),Z4396,(R Z7705 u89 89),(R u9 Z460 9)⟩,⟨Z1413,Z5445,Z1413,Z1413⟩,⟨Z2189,(R Z6464 u85 85),Z2189,Z2189⟩,⟨Z3341,(R (R Z7238 u74 74) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z678,Z4628,Z678,Z678⟩,⟨(R u32 Z1579 32),Z5723,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z6752 u74 74) u85 85),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3613,(R Z7342 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4959,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨(R u50 Z2745 50),Z6957,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3870,Z7454,Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3877,Z7471,(R u65 Z29 65)⟩,⟨Z1010,Z4989,Z1010,Z1010⟩,⟨Z1846,Z6052,Z1846,Z1846⟩,⟨(R u50 Z2752 50),Z6966,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z296,Z4164,(R Z7586 u89 89),Z296⟩,⟨(R u32 Z1206 32),Z5185,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),Z6262,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3073 u52 52),Z7130,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z475,(R Z4410 u124 124),(R Z7713 u89 89),Z475⟩,⟨(R u32 Z1424 32),Z5474,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,(R Z6492 u85 85),Z2205,Z2205⟩,⟨Z3373,(R (R Z7245 u74 74) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z693,Z4656,Z693,Z693⟩,⟨(R u96 Z1600 96),(R Z5742 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),(R Z6757 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3618,(R Z7348 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3998,(R Z7505 u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨(R u116 Z1031 116),Z5057,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1871,(R Z6104 u74 74),Z1871,Z1871⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),(R Z6991 u89 89),(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨Z334,Z4226,Z7615,Z334⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z6332,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3152 u127 127),(R Z7185 u74 74),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4470,Z7751,(R (R Z560 u67 67) u73 73)⟩,⟨Z1479,(R (R Z5507 u124 124) u127 127),Z1479,Z1479⟩,⟨Z2235,(R Z6532 u89 89),Z2235,Z2235⟩,⟨Z3436,(R Z7265 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z746,(R Z4722 u124 124),Z746,Z746⟩,⟨(R u96 Z1649 96),(R Z5811 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6816,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3665,Z7382,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4062,Z7526,(R Z192 u67 67)⟩,⟨Z1104,Z5097,Z1104,Z1104⟩,⟨Z1923,(R Z6170 u74 74),Z1923,Z1923⟩,⟨(R u113 Z2921 113),(R Z7048 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4288,(R Z7645 u85 85),Z366⟩,⟨Z1351,Z5283,Z1351,Z1351⟩,⟨(R u112 Z2076 112),Z6374,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3193,(R (R Z7204 u74 74) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z616,Z4526,Z7790,Z616⟩,⟨(R u32 Z1520 32),Z5603,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z6624,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3500,Z7294,Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4800,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u50 Z1724 50),Z5864,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6887,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3756,Z7415,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z276,(R Z4110 u124 124),Z7550,Z276⟩,⟨Z1148,(R Z5145 u124 124),Z1148,Z1148⟩,⟨Z1960,(R Z6200 u74 74),Z1960,Z1960⟩,⟨Z2991,Z7081,Z2991,Z2991⟩⟩,⟨⟨Z405,Z4350,(R Z7690 u89 89),Z405⟩,⟨Z1385,Z5431,Z1385,Z1385⟩,⟨Z2159,Z6420,Z2159,Z2159⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7224 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z658,Z4590,Z658,Z658⟩,⟨(R u96 Z1558 96),Z5676,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z6714 u74 74),Z2312,Z2312⟩,⟨Z3533,(R Z7321 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z932 u114 114),Z4904,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5982 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),Z6932,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124)⟩,⟨Z3854,(R Z7439 u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3881,(R Z7490 u89 89),(R u65 Z64 65)⟩,⟨Z1017,(R Z5011 u127 127),Z1017,Z1017⟩,⟨Z1851,Z6062,Z1851,Z1851⟩,⟨Z2774,(R Z6972 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z300,(R Z4178 u124 124),Z7592,Z300⟩,⟨(R u32 Z1215 32),(R Z5192 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2009 119),Z6287,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3105,Z7155,Z3105,Z3105⟩⟩,⟨⟨Z518,Z4426,(R Z7724 u89 89),Z518⟩,⟨(R u32 Z1431 32),Z5479,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2211,(R Z6502 u89 89),Z2211,Z2211⟩,⟨Z3385,(R Z7249 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨(R u96 Z1606 96),(R Z5746 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R Z6763 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3639,Z7354,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z180,Z4014,(R Z7511 u85 85),Z180⟩,⟨Z1044,Z5062,Z1044,Z1044⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6111,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z7004,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z341,Z4238,Z7630,Z341⟩,⟨Z1255,Z5260,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z6350,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3156,(R (R Z7190 u74 74) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z567,Z4486,Z7761,Z567⟩,⟨Z1486,Z5538,Z1486,Z1486⟩,⟨Z2239,Z6544,Z2239,Z2239⟩,⟨Z3452,(R Z7271 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z761,Z4737,Z761,Z761⟩,⟨(R u96 Z1653 96),(R (R Z5815 u124 124) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R Z6828 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3672,(R Z7399 u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4070,Z7531,(R u65 Z231 65)⟩,⟨Z1121,Z5107,Z1121,Z1121⟩,⟨Z1931,(R Z6180 u74 74),Z1931,Z1931⟩,⟨(R u113 Z2933 113),Z7053,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,Z4306,(R Z7655 u85 85),Z378⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5304 u124 124),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2112,Z6392,Z2112,Z2112⟩,⟨(R Z3208 u110 110),(R Z7208 u74 74),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z621,Z4536,Z7800,Z621⟩,⟨(R u32 Z1530 32),(R Z5624 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2275 112),Z6641,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3510,Z7298,Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4818,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,(R Z5871 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R Z6902 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3761,Z7422,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z283,Z4124,Z7560,Z283⟩,⟨Z1162,Z5159,Z1162,Z1162⟩,⟨Z1969,(R Z6208 u74 74),Z1969,Z1969⟩,⟨(R Z2997 u114 114),Z7088,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4370,(R Z7696 u89 89),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1404,Z5435,Z1404,Z1404⟩,⟨Z2170,Z6444,Z2170,Z2170⟩,⟨Z3322,(R (R Z7228 u74 74) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R Z666 u73 73),Z4602,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1572,(R Z5697 u127 127),Z1572,Z1572⟩,⟨Z2318,Z6729,Z2318,Z2318⟩,⟨Z3559,Z7327,Z3559,Z3559⟩⟩,⟨⟨Z941,(R Z4920 u127 127),Z941,Z941⟩,⟨(R Z1812 u115 115),Z5998,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6946,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3861,Z7445,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3886,Z7496,(R u65 Z71 65)⟩,⟨(R u116 Z1022 116),(R Z5028 u127 127),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1856 116),Z6072,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2781 u114 114),(R Z6981 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z320,Z4194,Z7597,Z320⟩,⟨(R u32 Z1221 32),Z5211,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z6300,Z2016,Z2016⟩,⟨Z3121,(R Z7175 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R u9 Z525 9),Z4442,Z7734,(R u9 Z525 9)⟩,⟨(R u96 Z1445 96),(R Z5487 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,(R Z6507 u89 89),Z2218,Z2218⟩,⟨Z3393,(R Z7255 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4682 u124 124),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1636 32),(R Z5788 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z6781 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3647,Z7360,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z184,Z4026,(R Z7515 u89 89),Z184⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5068,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1905,(R Z6122 u85 85),Z1905,Z1905⟩,⟨(R (R Z2865 u52 52) u55 55),Z7034,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R Z348 u67 67),Z4254,(R (R Z7634 u85 85) u89 89),(R Z348 u67 67)⟩,⟨Z1314,(R Z5265 u124 124),Z1314,Z1314⟩,⟨(R u112 Z2061 112),(R Z6358 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3175,(R Z7194 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z591,Z4498,Z7773,Z591⟩,⟨Z1508,Z5557,Z1508,Z1508⟩,⟨(R u48 Z2243 48),Z6564,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3458,(R Z7277 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R Z772 u111 111),Z4754,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u96 Z1657 96),(R Z5849 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z6832 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3680,Z7403,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z247,Z4082,Z7537,Z247⟩,⟨Z1139,Z5118,Z1139,Z1139⟩,⟨Z1946,(R (R Z6189 u74 74) u89 89),Z1946,Z1946⟩,⟨Z2958,Z7066,Z2958,Z2958⟩⟩,⟨⟨Z383,Z4320,(R Z7666 u85 85),Z383⟩,⟨Z1362,(R Z5312 u127 127),Z1362,Z1362⟩,⟨(R Z2134 u73 73),(R Z6402 u85 85),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3233 u55 55),(R Z7214 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z628,(R Z4550 u127 127),Z7824,Z628⟩,⟨(R u32 Z1534 32),(R Z5649 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2292 u124 124),Z6652,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3519,Z7306,Z3519,Z3519⟩⟩,⟨⟨Z894,Z4854,Z894,Z894⟩,⟨(R Z1759 u114 114),Z5950,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z6906 u74 74) u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3823,(R Z7426 u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z288,Z4136,(R (R Z7567 u85 85) u89 89),Z288⟩,⟨(R u119 Z1184 119),(R Z5164 u127 127),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1975 u110 110),(R Z6224 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3006,(R (R Z7107 u85 85) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4386,(R Z7702 u89 89),(R u9 (R u1 Z423 1) 9)⟩,⟨(R Z1409 u89 89),Z5439,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6456 u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3335,(R (R Z7233 u74 74) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z671,(R Z4618 u127 127),Z671,Z671⟩,⟨(R u32 Z1576 32),(R Z5707 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R Z6749 u74 74),Z2340,Z2340⟩,⟨Z3589,(R Z7334 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z967,Z4932,Z967,Z967⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6951,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3866,Z7451,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3986,(R (R Z7501 u85 85) u89 89),Z159⟩,⟨Z1027,(R Z5053 u127 127),Z1027,Z1027⟩,⟨(R u116 Z1860 116),Z6096,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2786 u114 114),(R Z6985 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4210,Z7605,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),(R Z5221 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,Z6311,Z2030,Z2030⟩,⟨Z3139,(R Z7179 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z545,Z4450,Z7741,Z545⟩,⟨(R Z1463 u124 124),Z5499,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2225,(R Z6522 u89 89),Z2225,Z2225⟩,⟨Z3399,(R Z7260 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z739,Z4702,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5800,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z6795 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3656,Z7374,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z4046 u127 127),(R Z7521 u89 89),(R Z188 u67 67)⟩,⟨Z1100,(R Z5072 u127 127),Z1100,Z1100⟩,⟨Z1918,Z6142,Z1918,Z1918⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7043 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z354,Z4270,(R (R Z7640 u85 85) u89 89),Z354⟩,⟨Z1327,Z5277,Z1327,Z1327⟩,⟨(R u112 Z2070 112),Z6366,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3182,(R Z7200 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z611,(R Z4512 u127 127),Z7780,Z611⟩,⟨(R Z1516 u85 85),Z5589,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),Z6584,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3464,(R Z7290 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z777,(R Z4767 u127 127),Z777,Z777⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5859 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R Z6838 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3716,Z7409,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z267,Z4096,Z7544,Z267⟩,⟨(R Z1144 u85 85),(R Z5137 u127 127),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1953,(R Z6193 u74 74),Z1953,Z1953⟩,⟨Z2962,Z7073,Z2962,Z2962⟩⟩,⟨⟨Z400,Z4334,(R Z7681 u85 85),Z400⟩,⟨Z1375,(R Z5414 u127 127),Z1375,Z1375⟩,⟨Z2145,Z6410,Z2145,Z2145⟩,⟨Z3264,(R Z7218 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z648,Z4566,Z648,Z648⟩,⟨(R u96 Z1548 96),(R Z5662 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,Z6688,Z2306,Z2306⟩,⟨Z3525,Z7313,Z3525,Z3525⟩⟩,⟨⟨Z921,(R Z4875 u127 127),Z921,Z921⟩,⟨(R Z1763 u114 114),(R Z5963 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6912 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3829,(R Z7434 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z292,Z4150,(R Z7580 u89 89),Z292⟩,⟨(R u119 Z1194 119),(R Z5177 u127 127),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1990,(R Z6246 u85 85),Z1990,Z1990⟩,⟨(R (R (R Z3046 u115 115) u124 124) u127 127),(R Z7119 u89 89),(R (R (R Z3046 u115 115) u124 124) u127 127),(R (R (R Z3046 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u9 Z462 9),Z4398,(R Z7707 u89 89),(R u9 Z462 9)⟩,⟨(R u32 Z1414 32),(R Z5453 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2193,(R Z6466 u85 85),Z2193,Z2193⟩,⟨Z3351,(R (R Z7239 u74 74) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4630,Z679,Z679⟩,⟨(R u32 Z1580 32),(R Z5724 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6753 u74 74) u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3614,(R Z7343 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z989,Z4964,Z989,Z989⟩,⟨Z1827,Z6044,Z1827,Z1827⟩,⟨(R u50 Z2746 50),Z6958,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3873,Z7459,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36822 ok36822)
