import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s14089 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8781541999571487998020) (lf 2113540) (lf 2113540)) (lf 181425459003467) (lf 3440913) (lf 909815645750247450)) (node (lf 7600842263877932630150) (lf 14832804051) (lf 3342701) (lf 84670314397708)) (node (lf 160531650748420) (lf 1827033) (lf 8855148809891132719132) (lf 945840589646282772)) (node (lf 8523341855) (lf 111225898279995991998988336) (lf 88519813005320) (lf 8707755000186771390490))) (node (node (node (lf 4630683653) (lf 1071972167954841682) (lf 4630683653) (lf 4630683653)) (lf 1062963875027697860) (lf 3195173) (lf 945863684692525124)) (node (lf 14429642887) (lf 5973385241) (lf 3539325) (lf 945863679390810124)) (node (lf 127555161366694) (lf 15906676933) (lf 1116978477548388380) (lf 693636808403271702)) (node (lf 1613893) (lf 8523817079) (lf 17247272972) (lf 882796790993436708))) (node (node (lf 40133852274697) (lf 8781650092566125297862) (lf 3522881) (lf 7748308125674411048968)) (node (lf 119857237680266) (lf 14698504347) (lf 7379400270195359711248) (lf 693632415859687438)) (node (lf 97318524477583) (lf 128108608430249) (lf 7379481342685233922078) (lf 909809596020375574)) (node (lf 179226167328839) (lf 17114718431) (lf 891801246435426318) (lf 945866977925742628))) (node (node (lf 42333143965709) (lf 16174948497) (lf 3342667) (lf 107756703088652)) (node (lf 86441664369572614550765582) (lf 8523604059) (lf 8043483061248158040088) (lf 8781397854696597929998)) (node (lf 16174686377) (lf 1080994217999302828) (lf 8855419026968287068190) (lf 7305658335394219212826)) (node (lf 128106595147973) (lf 3293443) (lf 725164212468531222) (lf 7453376409769309945894)))) (node (node (node (node (lf 1138823) (lf 945863681806843972) (lf 1138823) (lf 1138823)) (lf 981897982156300482) (lf 3178773) (lf 1062938033081122842)) (node (lf 9346855575561) (lf 990910679573217476) (lf 3482023) (lf 115454224138252)) (node (lf 19730382887) (lf 1810641) (lf 756690503197851676) (lf 108856349065236)) (node (lf 12819226783) (lf 9445818464107209818288) (lf 747686057956655112) (lf 8707773014585280905242))) (node (node (lf 10134560903) (lf 1695823) (lf 3162407) (lf 108862456643654)) (node (lf 84628054252200188107210760) (lf 14564384969) (lf 107212853166108) (lf 1062958370958917644)) (node (lf 11678351498) (lf 15638257831) (lf 8855355975473992138780) (lf 891795194289356822)) (node (lf 1459212463857246212) (lf 16712016089) (lf 111061479538700) (lf 91267384262692))) (node (node (lf 9740205152083657170948) (lf 8781650092566125265038) (lf 3227973) (lf 7748326140072920563720)) (node (lf 51129237069845) (lf 6241869853) (lf 7526983229984559317008) (lf 909805195020763150)) (node (lf 16040583343) (lf 136904835670185) (lf 927828389891883038) (lf 1044917584841736214)) (node (lf 127008023109831) (lf 1056893) (lf 1062938032275816462) (lf 1062964968028782628))) (node (node (lf 9887797112474236461060) (lf 1522266157846528083) (lf 3318163) (lf 882787994900283404)) (node (lf 1318945) (lf 8523603999) (lf 981868287690752024) (lf 7748524301755060109326)) (node (lf 12752044182) (lf 1648379043718479918) (lf 981877083783774248) (lf 8707610884998695272474)) (node (lf 128107132035269) (lf 3449251) (lf 891801246972297238) (lf 8560199068592405823526)))) (node (node (node (node (lf 872488965) (lf 8781695123058330501190) (lf 872488965) (lf 872488965)) (lf 1679437) (lf 3326231) (lf 107762944606244)) (node (lf 114908697059465) (lf 65426781003799) (lf 3449251) (lf 891803990382395404)) (node (lf 1384489) (lf 9445732885817342951584) (lf 783712100962123804) (lf 882796790993436692)) (node (lf 1564849) (lf 16980582613) (lf 945844441561317384) (lf 8707809043382299934746))) (node (node (lf 11208351879) (lf 61028197523471) (lf 3359023) (lf 115459526410322)) (node (lf 32437673631771) (lf 51133398278171) (lf 119859854393402) (lf 78067741655054)) (node (lf 59926403915789) (lf 1071984270166769830) (lf 9150566931048665137180) (lf 1062931982679572502)) (node (lf 7822338331541218279556) (lf 17047716058) (lf 130852689133580) (lf 1062957271447273508))) (node (node (lf 7379454317793767399558) (lf 7583965201) (lf 3211591) (lf 8781559980984648679432)) (node (lf 10738704538) (lf 14832853205) (lf 7600842263873569800208) (lf 1071934784022020110)) (node (lf 7583703085) (lf 68727060930605) (lf 1080950779504181278) (lf 891797393312612378)) (node (lf 8486466157489704943750) (lf 2105597) (lf 91270269943828) (lf 127551268519972))) (node (node (lf 25840603766799) (lf 119860996235458) (lf 3473761) (lf 747682203089190924)) (node (lf 270353) (lf 14967070879) (lf 6420178592157042720796) (lf 8560199055398266290190)) (node (lf 4094124061) (lf 132507191861423) (lf 981901273039798330) (lf 7748515301152875118618)) (node (lf 8560262142083443769540) (lf 3211529) (lf 1157552657650221078) (lf 8560235097389424853030)))) (node (node (node (node (lf 1409392645) (lf 8781695125257353756746) (lf 1409392645) (lf 1409392645)) (lf 59928551661581) (lf 3277083) (lf 909818394999078950)) (node (lf 152837887819799) (lf 118211661586583) (lf 3219847) (lf 1071947978161569804)) (node (lf 57727112224777) (lf 15906709733) (lf 927827290380255260) (lf 91267384262676)) (node (lf 1614019) (lf 2072805) (lf 10804690956) (lf 8781695098869074690074))) (node (node (lf 13356032135) (lf 131405532717255) (lf 3408193) (lf 639585916293333000)) (node (lf 1270064574955225115) (lf 14967070931) (lf 5829873768000938803216) (lf 693632410356760590)) (node (lf 61026049777679) (lf 62129453998121) (lf 7379454321087469649950) (lf 8707745990788493377558)) (node (lf 1630279) (lf 1711438235534327868) (lf 725164211931660302) (lf 945864778902454308))) (node (node (lf 1269899) (lf 14027432137) (lf 3162443) (lf 882783596853706764)) (node (lf 52228882915351) (lf 14832803997) (lf 5829873772398985314328) (lf 7453232281387094294542)) (node (lf 11879702697) (lf 130307497500845) (lf 7600959365160463040542) (lf 1062934181702828058)) (node (lf 57729259986953) (lf 3195139) (lf 115459526115348) (lf 7453367402570055188518))) (node (node (lf 1216014783430656015) (lf 12544200349672429617172) (lf 3309929) (lf 945840589646282764)) (node (lf 1319057) (lf 17114587343) (lf 7600770212876601507868) (lf 8781695092272004923406)) (node (lf 4228341807) (lf 140203773255855) (lf 1144034160575987770) (lf 882790197279359002)) (node (lf 1663051) (lf 3244301) (lf 88521021095962) (lf 8781713119864653971494))))) (node (node (node (node (node (lf 1106053) (lf 891820486278299716) (lf 1106053) (lf 1106053)) (lf 181425459019851) (lf 3457297) (lf 945844442769276954)) (node (lf 7600842271574581174410) (lf 14295916741) (lf 3211631) (lf 107756703219724)) (node (lf 1368103) (lf 1827025) (lf 9150296715071022415900) (lf 84670314397716)) (node (lf 1564847) (lf 111225898279995991730552880) (lf 725162012505718792) (lf 891797396534116378))) (node (node (lf 4630814725) (lf 1062970472298815690) (lf 3227941) (lf 909835987185123398)) (node (lf 963857191877664902) (lf 5973286937) (lf 3383707) (lf 1062957271447273484)) (node (lf 1044931881915957384) (lf 1876165) (lf 1134992876326305820) (lf 7453178242589612261398)) (node (lf 11953868503918762827780) (lf 8121147479) (lf 91270269943820) (lf 891803990382395428))) (node (node (lf 40134926016521) (lf 8191291231262545068174) (lf 3547567) (lf 675614718815289352)) (node (lf 119857371897994) (lf 8191345281055680184474) (lf 8043483056850111528976) (lf 747675606019506190)) (node (lf 131403519221927) (lf 128108474212521) (lf 8043564129339985739806) (lf 8560235088593331830806)) (node (lf 118211393167559) (lf 17114718399) (lf 909815644944941070) (lf 1044946171204288548))) (node (node (lf 42334217707533) (lf 1728595) (lf 3359055) (lf 115454224007180)) (node (lf 8191210140627843104918) (lf 6376087583) (lf 711652307900809240) (lf 747675611388231694)) (node (lf 1564839) (lf 1135037413527748780) (lf 9150566932148176764958) (lf 7453232287984164061210)) (node (lf 110514274869385) (lf 3318163) (lf 88520752660502) (lf 7748524314949199642662)))) (node (node (node (node (lf 1597579) (lf 8707908145663846449220) (lf 1597579) (lf 1597579)) (lf 927853687049044106) (lf 3277077) (lf 1071945232335880218)) (node (lf 82209907429036952849072140) (lf 1761367) (lf 3506545) (lf 129749620129804)) (node (lf 11745435815) (lf 1810593) (lf 7379454319987958022172) (lf 111055640756244)) (node (lf 17114325167) (lf 9445818464106941382832) (lf 882794046778015752) (lf 8781559990880253329434))) (node (node (lf 11208302727) (lf 61028197556295) (lf 3211559) (lf 945866983227408458)) (node (lf 84628054252200188107194376) (lf 16711885015) (lf 981891931620196380) (lf 1062964968028782604)) (node (lf 1409162) (lf 16040911047) (lf 8043708243428550230044) (lf 909809593067274262)) (node (lf 117111747322053) (lf 140754200363224) (lf 115459526115340) (lf 891820483057057828))) (node (node (lf 6198790635083801870468) (lf 8781650092016033906830) (lf 3293509) (lf 909801896485879816)) (node (lf 33537051025421) (lf 6241820701) (lf 8043492064049366286352) (lf 945833992576598030)) (node (lf 16040452239) (lf 9150666052579047833768) (lf 954849988058759198) (lf 1071939182606008342)) (node (lf 127008023044231) (lf 1056889) (lf 88520216461326) (lf 1071972167417741348))) (node (node (lf 9887797121270329483268) (lf 120410953392339) (lf 3375457) (lf 945838390622994444)) (node (lf 270367) (lf 14967070935) (lf 8855355973274968883224) (lf 8560181040999756775438)) (node (lf 3825541145) (lf 140203907735783) (lf 981879282807029804) (lf 747682208457998362)) (node (lf 114912455598217) (lf 3482023) (lf 909815645481811990) (lf 8707773021182350671910)))) (node (node (node (node (lf 1409359877) (lf 8781596046065551425610) (lf 1409359877) (lf 1409359877)) (lf 59928551710789) (lf 3424537) (lf 108862456250404)) (node (lf 46731190542357) (lf 65426780905495) (lf 3506553) (lf 909818389160312844)) (node (lf 22542605918217) (lf 1892581) (lf 7600842270470639566876) (lf 909818389160312852)) (node (lf 1564833) (lf 2072825) (lf 1044923633363648520) (lf 8781596019677272358938))) (node (node (lf 13355835527) (lf 100949364644900102929432590) (lf 3506479) (lf 74768132964360)) (node (lf 50029859676187) (lf 52232909840411) (lf 5756068777307456864272) (lf 747675606019375118)) (node (lf 15906250925) (lf 1908841) (lf 9298140883638609985564) (lf 82471291224086)) (node (lf 8412634141899923931268) (lf 2064602) (lf 10805493772) (lf 1071964470836232228))) (node (node (lf 7379454317793767399556) (lf 14027448525) (lf 3260743) (lf 945830696458010632)) (node (lf 14765260957) (lf 14832853197) (lf 981863889644240912) (lf 78073244712974)) (node (lf 3288670225) (lf 1639371844329504812) (lf 1116979577060016158) (lf 909811792090529818)) (node (lf 1646665) (lf 2105593) (lf 107762944606228) (lf 129750291808292))) (node (node (lf 43432789811215) (lf 119861130453186) (lf 3490145) (lf 882790193923571724)) (node (lf 1319071) (lf 14967038159) (lf 711654506924064796) (lf 909805197973864462)) (node (lf 8389107771) (lf 140203773452495) (lf 1080983764853276730) (lf 8560172040397571784730)) (node (lf 7969930299079227113608) (lf 3260681) (lf 1062938032812687382) (lf 8707809049979369701414)))) (node (node (node (node (lf 2483134469) (lf 1071967769908330570) (lf 2483134469) (lf 2483134469)) (lf 130305886871749) (lf 3490077) (lf 945847192018108454)) (node (lf 152837887868951) (lf 999917878962176198) (lf 3391869) (lf 91267384262668)) (node (lf 97318121824393) (lf 1908965) (lf 954848888547131420) (lf 107760058925076)) (node (lf 1630403) (lf 2072789) (lf 88520752545804) (lf 1044919783864991770))) (node (node (lf 1122313) (lf 113813078204559) (lf 3440961) (lf 6124958618387998687240)) (node (lf 86871888846986) (lf 14698569931) (lf 6198808649475800924176) (lf 6125012664882062114830)) (node (lf 91277957943850287122137102) (lf 1621357445551554600) (lf 8043537107742221467678) (lf 882787998256103446)) (node (lf 1468220762757857351) (lf 2072813) (lf 88520215789582) (lf 1062958370958917668))) (node (node (lf 13624369291) (lf 16174948557) (lf 3195211) (lf 1062927584632881164)) (node (lf 34636696870927) (lf 14832738461) (lf 6198808653873847435288) (lf 7748380186566983991310)) (node (lf 11879702673) (lf 139104127393965) (lf 7896107270340352737310) (lf 1071941381091786778)) (node (lf 57729259970569) (lf 3219847) (lf 127554154201108) (lf 7748515307749944885286))) (node (node (lf 1216014783430770703) (lf 119311307530437) (lf 3342697) (lf 1044919782924828684)) (node (lf 160531650773029) (lf 778321) (lf 7822131141761518780444) (lf 1071934784559497230)) (node (lf 4228341791) (lf 1144046262788341966) (lf 88520216551438) (lf 7453376403172240179226)) (node (lf 1486237360290627659) (lf 3326221) (lf 747686059164614682) (lf 1062940779444273190))))) (node (node (node (node (node (lf 1138821) (lf 7748542345840383574084) (lf 1138821) (lf 1138821)) (lf 120410416455883) (lf 3490065) (lf 1157540563290570778)) (node (lf 7600842271574581174406) (lf 14564368581) (lf 3285391) (lf 108856349065228)) (node (lf 161631296618535) (lf 1826977) (lf 9297870667660967264284) (lf 91262015537172)) (node (lf 1564831) (lf 132507192107217) (lf 725164211529007112) (lf 7748542322750639390746))) (node (node (lf 13221568645) (lf 1062970472097464516) (lf 3309861) (lf 945864784204152902)) (node (lf 13745439023113) (lf 8120901657) (lf 3539327) (lf 107760058925068)) (node (lf 127555161366664) (lf 16040927463) (lf 1144000075715264540) (lf 7748326147769501958166)) (node (lf 1459208065542299652) (lf 13872528070710259286072) (lf 107762944606220) (lf 909818389160312868))) (node (node (lf 40134926082057) (lf 8781587041621250719886) (lf 3178821) (lf 693629111821877256)) (node (lf 15944730714125) (lf 6241869909) (lf 711647909854298128) (lf 882783596853886990)) (node (lf 11745419407) (lf 136905372803273) (lf 900806791725006878) (lf 8707809041183276679190)) (node (lf 127007486189767) (lf 1153061708313116862) (lf 945844441963970574) (lf 1071967769371164708))) (node (node (lf 42334217805837) (lf 5839167571) (lf 3277139) (lf 129749619998732)) (node (lf 8191210140627843104910) (lf 6376054815) (lf 8043492068447412797464) (lf 7748515294555805351950)) (node (lf 1564823) (lf 1957999) (lf 9298140884738121613342) (lf 7748380193164053757978)) (node (lf 114912455614601) (lf 3326211) (lf 747686058896179222) (lf 891803993603883046)))) (node (node (node (node (lf 106661890015364) (lf 1071964471373447236) (lf 106661890015364) (lf 106661890015364)) (lf 981896882577490058) (lf 3211543) (lf 88521021767706)) (node (lf 82209907429036952849072136) (lf 65426781003847) (lf 3252619) (lf 130849265975308)) (node (lf 15503581351) (lf 1777825) (lf 8043537106642709839900) (lf 115454224138260)) (node (lf 516145) (lf 9445818463007429755056) (lf 891801246032773128) (lf 909811795043631130))) (node (node (lf 13355786375) (lf 43435743043599) (lf 3309863) (lf 1044946175029739594)) (node (lf 118757994471574) (lf 14564368585) (lf 107212987383838) (lf 1062977062656868364)) (node (lf 1425546) (lf 16040911015) (lf 8043744272225569259548) (lf 945838390623109142)) (node (lf 125908377247941) (lf 17047716058) (lf 141301337702412) (lf 909834881834975268))) (node (node (lf 7379382255801213173892) (lf 5436465169) (lf 3342661) (lf 74774709829640)) (node (lf 51129237069837) (lf 6241755165) (lf 7379454313390888255504) (lf 1044913185855143950)) (node (lf 8781505959783715618958) (lf 9150666052578913616040) (lf 963857187447717918) (lf 747682203089272858)) (node (lf 8486430125394151096454) (lf 1056881) (lf 88520752545812) (lf 115456640434212))) (node (node (lf 9887797121271134789636) (lf 981902380739748034) (lf 3408225) (lf 1062931982679457804)) (node (lf 270365) (lf 14967070927) (lf 6198817663272125448220) (lf 891790799464349710)) (node (lf 8120639513) (lf 140203907735759) (lf 981880382318657582) (lf 7305793443383040573466)) (node (lf 128106595131529) (lf 3514795) (lf 945844442500841494) (lf 8781559997477323096102)))) (node (node (node (node (lf 2483101701) (lf 945866980341727306) (lf 2483101701) (lf 2483101701)) (lf 42336231399437) (lf 3490073) (lf 882796797234806822)) (node (lf 1243039678521843716) (lf 119311441748167) (lf 3539321) (lf 945847186716147724)) (node (lf 57727112241189) (lf 1876163) (lf 8043564128240474112028) (lf 945847186716147732)) (node (lf 1450145) (lf 2040021) (lf 88519813808136) (lf 945840592062660634))) (node (node (lf 11208417415) (lf 131405666967755) (lf 3350935) (lf 74769206706184)) (node (lf 50031738724379) (lf 50033349713947) (lf 5829855753602429288464) (lf 7748308128972945932302)) (node (lf 15839133869) (lf 66528037642313) (lf 9371927859933582409756) (lf 7453232285785140805654)) (node (lf 8412670170696942895236) (lf 2080986) (lf 88520215658510) (lf 107760058925092))) (node (node (lf 1171595) (lf 14027448521) (lf 3293511) (lf 78067741605900)) (node (lf 17044242358287) (lf 16980353243) (lf 7600959357463881646096) (lf 7231871352502177021966)) (node (lf 7583703057) (lf 1639378441399271468) (lf 1134993975837933598) (lf 945840589646364698)) (node (lf 57729259987013) (lf 2105585) (lf 108862456250388) (lf 130849803452452))) (node (node (lf 43433863553039) (lf 1744981) (lf 3514795) (lf 891797393312530444)) (node (lf 1319069) (lf 17114587351) (lf 7379409283991684235292) (lf 8781596013080202592270)) (node (lf 4094009373) (lf 140203773452463) (lf 1117012562409111610) (lf 8707745992987516633114)) (node (lf 8560262142083443769480) (lf 3293449) (lf 1071945232067444758) (lf 8781596026274342125606)))) (node (node (node (node (lf 4630618117) (lf 8707908153360427843666) (lf 4630618117) (lf 4630618117)) (lf 130306155323589) (lf 3359007) (lf 91270270599206)) (node (lf 10671546503) (lf 999917878962077846) (lf 3416479) (lf 891820483057057804)) (node (lf 128104447402121) (lf 15638241477) (lf 981870486714007580) (lf 108859570569236)) (node (lf 1663171) (lf 1876181) (lf 88521021014028) (lf 8781713113267584204826))) (node (node (lf 13745036271621) (lf 131406606491851) (lf 3473729) (lf 639585921796259848)) (node (lf 981871590655615114) (lf 120410684874907) (lf 6420169578360718196752) (lf 7453178238191565750286)) (node (lf 11879702695) (lf 1621361843598065704) (lf 774706001218994206) (lf 891795197510860822)) (node (lf 179225630408775) (lf 2072797) (lf 747686058359308302) (lf 1071965570347876388))) (node (node (lf 1663115) (lf 14027432081) (lf 3244363) (lf 2416082956)) (node (lf 52228882915343) (lf 6376087639) (lf 702645108646051864) (lf 8560036925811680657422)) (node (lf 11879686313) (lf 1135039063399366860) (lf 8043708244528061857822) (lf 84670314479642)) (node (lf 114912455614661) (lf 3227907) (lf 130852689133588) (lf 8781532975879558823974))) (node (node (lf 6420178585566483398790) (lf 14564368595) (lf 3178861) (lf 1062934181702746124)) (node (lf 1315075283132653572) (lf 106390194915959185433296928) (lf 7895918118056491204636) (lf 84664811470868)) (node (lf 8523341883) (lf 1080995317645164718) (lf 88519812939784) (lf 7748524308352129875994)) (node (lf 1486237360290627659) (lf 3211535) (lf 882794047985975322) (lf 7453376426261984362564))))) (node (node (node (node (node (lf 1597573) (lf 909834884787814468) (lf 1597573) (lf 1597573)) (lf 120410282221707) (lf 3522833) (lf 1044923634571608090)) (node (lf 1187857) (lf 14832804037) (lf 3457393) (lf 111055640756236)) (node (lf 19730333735) (lf 1810649) (lf 9371657643955939688476) (lf 107756703219732)) (node (lf 2089151) (lf 9445818464107210014928) (lf 88519813136392) (lf 8560199061995336056858))) (node (node (lf 9597689991) (lf 1062970472298815684) (lf 3326245) (lf 1071965573770756166)) (node (lf 84628054252200188107210772) (lf 14564384981) (lf 878288799225069596) (lf 945864778902454284)) (node (lf 1425580) (lf 15638257863) (lf 8043681221830785957916) (lf 882787994900398102)) (node (lf 1459212463588810756) (lf 13872528070709319761976) (lf 108862456250380) (lf 945847186716147748))) (node (node (lf 9740205152083120300036) (lf 8781650092566125297806) (lf 3195205) (lf 7453178234893030866952)) (node (lf 33537051025429) (lf 8389369947) (lf 7379409277394614468624) (lf 891790796242845710)) (node (lf 16040452263) (lf 136905372803241) (lf 918821190502924318) (lf 8781596017478249103382)) (node (lf 127008023060679) (lf 1056895) (lf 1044923633766301710) (lf 111058593857572))) (node (node (lf 9887652997286160605188) (lf 6107619411) (lf 3539285) (lf 7919009804)) (node (lf 8191210140627843072142) (lf 6375989279) (lf 7600842268271616311320) (lf 882783600209592334)) (node (lf 1368215) (lf 69826572574799) (lf 9371927861033094037534) (lf 8560036932408750424090)) (node (lf 128106595147913) (lf 3350935) (lf 882794047717539862) (lf 7748542329347709157414)))) (node (node (node (node (lf 1089541) (lf 8560199086184591867974) (lf 1089541) (lf 1089541)) (lf 981897982089117834) (lf 3277079) (lf 91270269943844)) (node (lf 82209907429036952849055752) (lf 47834326425623) (lf 3424633) (lf 7919140876)) (node (lf 1035923583082487942) (lf 1712289) (lf 8043555121041219354652) (lf 7919140884)) (node (lf 96718788214909369626001440) (lf 974931) (lf 909815644542287880) (lf 8560235090792355086362))) (node (node (lf 10134610055) (lf 61028197556239) (lf 3326247) (lf 111061479899210)) (node (lf 1269787) (lf 1794139) (lf 981891931754414110) (lf 129750291808268)) (node (lf 1417261) (lf 15503777959) (lf 8855419025868775440412) (lf 1044917583901655062)) (node (lf 8412670172896167502018) (lf 2081020) (lf 127554154201100) (lf 945863679390810148))) (node (node (lf 7379454313395251101828) (lf 5436416017) (lf 3162439) (lf 7748380183268449107976)) (node (lf 85837127663781805736230924) (lf 8389369885) (lf 7379481334988652527632) (lf 1062927584633061390)) (node (lf 3288719377) (lf 68727060930637) (lf 981871586225635358) (lf 882790193923653658)) (node (lf 8486466154191170060422) (lf 2105599) (lf 10804822036) (lf 1062977062656868388))) (node (node (lf 1171471) (lf 117661972979906) (lf 3440993) (lf 84664811470860)) (node (lf 270361) (lf 17114587355) (lf 6346391615862070296604) (lf 7748542316153569624078)) (node (lf 4094124077) (lf 140203907735727) (lf 7600959373956556062766) (lf 7453367395972985421850)) (node (lf 128107132035209) (lf 3547567) (lf 1044923634303172630) (lf 909818392113397798)))) (node (node (node (node (lf 4630585349) (lf 8707908148962381332554) (lf 4630585349) (lf 4630585349)) (lf 59928551710733) (lf 3522841) (lf 891803996489564198)) (node (lf 1237015) (lf 122609976631495) (lf 3187075) (lf 1062940778772611084)) (node (lf 57727112241161) (lf 15436906690) (lf 900805692213379100) (lf 1071947978161569812)) (node (lf 140750240481440) (lf 16980418773) (lf 88520215609356) (lf 8707908122574102265882))) (node (node (lf 13355901063) (lf 131405666967751) (lf 3375425) (lf 1062924286097981448)) (node (lf 50031738740763) (lf 14832853203) (lf 684626312090026000) (lf 675618017350172686)) (node (lf 1433647) (lf 66528037642281) (lf 756691602709479454) (lf 7748515298953851863062)) (node (lf 8412670172895966150788) (lf 2072701) (lf 725162012908371982) (lf 909835981346619428))) (node (node (lf 13624270987) (lf 16174948559) (lf 3342663) (lf 747675606019325964)) (node (lf 34636696870935) (lf 14832804045) (lf 7896107262643771342864) (lf 7305658328797149446158)) (node (lf 11879702701) (lf 139104396091621) (lf 1144001175226892318) (lf 1044919782924910618)) (node (lf 40136939708425) (lf 3162371) (lf 111061479538708) (lf 7305793449980110340134))) (node (node (lf 43433863667727) (lf 46734814781461) (lf 3539297) (lf 909811792090447884)) (node (lf 1319065) (lf 14967038111) (lf 7526983236581629083676) (lf 945833994992893966)) (node (lf 8389107741) (lf 131407143362735) (lf 1135026961187029050) (lf 8781532969282489057306)) (node (lf 8560262142083443753096) (lf 3178765) (lf 88520753332246) (lf 1044926380934758438)))) (node (node (node (node (lf 2483200005) (lf 1044950570190569554) (lf 2483200005) (lf 2483200005)) (lf 990906280989769924) (lf 3178789) (lf 891820489163980868)) (node (lf 14429708439) (lf 5973401625) (lf 3506557) (lf 909834881834975244)) (node (lf 96768366002312) (lf 1941733) (lf 1080949679992553500) (lf 1062977062656868372)) (node (lf 1728707) (lf 138555109966036) (lf 10804822028) (lf 1071941381629263898))) (node (node (lf 22541666230281) (lf 131406606491847) (lf 3506497) (lf 74769206771720)) (node (lf 119857371906203) (lf 14698569883) (lf 702640710599540752) (lf 8559982882616152113166)) (node (lf 16040468655) (lf 132506789404873) (lf 8043555122140730982430) (lf 7748542320551616135190)) (node (lf 179226167279687) (lf 14093889002892771967038) (lf 882794047180668942) (lf 108859570569252))) (node (node (lf 24740957921293) (lf 16174948553) (lf 3293515) (lf 91262015406092)) (node (lf 52231030431771) (lf 6376087631) (lf 7379400274593406222360) (lf 8707610878401625505806)) (node (lf 16174686381) (lf 1135039063399366828) (lf 8043735266125826129950) (lf 7231871359099246788634)) (node (lf 119310502125765) (lf 3260675) (lf 10805493780) (lf 882796794349125670))) (node (node (lf 7600770206283894702214) (lf 121510330785989) (lf 3244397) (lf 1071941381091704844)) (node (lf 160531382312964) (lf 1827037) (lf 8043492070646436053020) (lf 909811792090447892)) (node (lf 4228243487) (lf 62129856946281) (lf 725157614459142152) (lf 8560181047596826542106)) (node (lf 181424653697099) (lf 3244303) (lf 891801247240732698) (lf 7748524331441874059332))))))
set_option maxRecDepth 524288 in
private def p14089 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf44188419787a2065a215c0230856069a277c4ef0a7e02d429e426b84d60b0a417c293036915de00a882e877f15dc0588532810f00b404383be919b008c0d248cb887e0d4a464c05d0255231e02e812c90bb08b442e81fe918b067c18b44858072073a201c4850805230e08a8104918308a42b3447b87ce11ea45fc111108122f608a8106917704e408248b9805a073a45bc31f062d22d602c812c91670f8408348b18056043a457c1d5034a127624e81bc915b0afc13848ab88a206f22f8c5f10bde065a1fdc3fb08c122a610981a90402229e13a82af04e12296062806d07f20f72451c28b114309d41374419864a0c5a136c27504d902e61ef84190171055e0ab81968b5b0cac0e645ab8b5a16ac0cb46058c0a180c0cb43e987d20e9a44fc28d037d227622e820087a707b41e9446d87ba224422e846c913720bc07e489987660ebc0c383ce88d708b423581bc90e321c40d4455986461562236c1d308d9225e157828b04e50ae615b82b906211c4600f8710912b0c8c0d94893850609ba448c87103490cee1bf833a911f07740e643d3804a0f4a446c199063a0c5a41ac83503fd21c6222800090db00641f1483b855e0802251c1d9037d1266116883b03fd123600983d8890b126c1dc447f830a039a23bc01307c511ce1098017034911b623681cc88e3046400a80fc877b0ef41d9406b811200441ee83f900d511be0cc885288db08a40ff446b83fe074c10881b288d303ac41481be886b078c016804c8793085c0ff4223845a07020d8c199036103be077822281db0a8407643bf804a21c21d3c3cb074d0e961e383be81e30f2c1d2408f81e2023a055c0ef0155029e07780a6815303bc05443b987920ee21c0c3cd07010f6621a83d8882310d420843fb886a0fea1fac46907e91066242841888171214205443f891a11fa1fcc48d07f10fc624c83f085fb11dc17e443d88e20bf2217c46f05f9100e23682fc87cb11ac17e418f887e063a1ebc43d031d00061eb800087b30f9400040eb87b20002046c0f10119038607580e0879f0f3c21743d58332100a045c0f101150f4e0cc886c836706640d940d181ea0342105c19d0415039e07980e681c703cc071438b87aa0e2a1c4c3d507110e1e1ea8386836f06640db426f833e09ba136c19f04d906be0cc81ae839f066c0e741cd83360732138c19f04e109ce0cf82728413067410440ad81ee02b2106c19d04190f161e783c487570f4c1d540e581e60392221c05d041d11060c782fd08e6110221bc437031d092e0c78443088109161258303048910c62518430911720a4210447580aa11d2444c49d037d221e41c820287bf0f7c00040fb822a03ea442c023034d220e04480789103067443fc31b062d21f614981c090f7045c0834879804606a243bc10907c300041f0842c90eb006c07e4873851e15e242dc2930af12116145857983821146000845109320f62241c4990905159e42d81088aaf07540d244d580e601d42a143ff8a821352029c0d500f6000442283fe80a3014c001805081db03b4049816b01550e5e1cb8316885f0bbc1e2425984b20b4c1884383879a0e0a069c0f501a5100e19081b2859b00bc03e40cf81e2018416680ce844705b415282fd0806029a0dac42f020d06c60d881b50642088a23ac1450259101623a840481170554128808a8a6b0a640514525833600940f181b2883711d420d45078aae14d429280b70a0d155e2b38557016615e2413c19b104d21c60f1804e8acf02d405885668923017400644138922104a21dc43b031d20ce07780ab011e121e20984910801105623a84148807104c248846e87d70fac201441d89461072215c83301fd101e02a842a87df0fbc203434d87d6121a1a5c34d06260d2a0d5c1ab044d21be0df81a7093b1114227449b893a126a42cc85f020d20ce212844b88d2112a20bc3ef082d15be02c800c88cb0004232848507bd10be2178859037d15660cf883282bb057408f41d1833607421a1c26f0585077e0cc825505da15640ef8311040a0ab40db434186820d0c18b438d87aa0e322acc2d105a606da21cc439031d0da61bf836883bf09540ef83108a83156403a80730a8115662ac80710add123e0cc81b483bf077c121447387de11da1f4c3e9091d0fb61f6847305f9103624c840c90db0c740da45a1865e0c5a2cfc5a10b3e065a435c15d032d21a60cf828304e10ff61fe849908b5219e195831690cb12341ff4497826e04b2107c19d041d12261e68383031e121c244843c88c7128c231447d892e11f2207c485081d1156234845490c7211c10143dd87ba0002430c02700fd217e20f842887c700041f0c3e307c1217641c81bc87cf0f9c217485b885e070442cc3e708ad215e24c83fc88bb123422e485580460402213c3e7084d214e1918316905b000441681008813125c20448518052048a427c13902110f461e883cf075d21360ea81bc9097031400c8094883f125c20f43f7892e0fda424c201108f000422e8845891a0f72421c8250209210601180fc88bf11a422f483f845620f6101883b838220e6414845a906f08040d4883588b2111624b844490670a0c0db4831822603fc417c001105b107c24b83d69057007c0988217018a01b2215c02700190f6e1ed842b021120a624c8450904f0a641394825893210aa411c22b0381) (q (ReplayFast.packedGroup 6 0xdd41bc851900e60324063827909c5031e15280c6819303d425482c7058a148c1cb851a818f03e407a84bf04a205541e6830d01d20c3c1f683e505fa122c23183ef070608cc0468333066a06e401d81f50a2d025e07c80f5011602cc25f84a909ba03cc0c6818101b6035c0bf85070a22053c13c851f09c60944054803f02161422045c09709620c3c0ca808b0ae6029e1c4886b0719022e07b809709d2033c2ba82a502da03b425880f50a3a03e426980f30a9e03a40ca815504a203741df80a7011605d406380cb0ad620cc1cc803b007e15a40ae812506520c5a053c4b101ee13a407c84d301e6153c07a818101b6035c0bf8507015215b4487803b007e03c42b4408b81b209440aa8441031e03240668405082a022c06a80a681b3055406c40dd82aa0a940b6817701de036606f80dd01b2063c2028415121903be0bb82cf04a20554152816d08820bf406d80d707de022c06280ee819f03b404b84b101ee13a407a80f909a603cc2a7817d019e05ac2b4834704f215cc283825105d203dc27480f50a3a03cc2a780e9072a0e4c2b883bf05960a8420140ed812e12c407980f5061e06541e683c70ae6141c1c4838d06d621fa067c097049605f406780f709d203d428e80f909a603cc2a780e9031e10e420a849b02e215a401f80ed02a615c20b8c097049605f406780f909a60d1c0b882510ae5092e25880f30a9e03d40c080e082fb03d404b851d01e6153c0bb8393077d05c607b84e901ea1474079854f01d2063c21c84150936054c2b882cb0542024c22080d9014d054e1c883bf059e0ee2067c0f909a6054c0aa8569068e15ca04bc0f309c2025c05880cf05420a942af83950ac5038613c8506819f03cc04b80b101f2132c257817109c203d4067853b007e054c0b580e10a0e05f42b0825104f2158c19b824b011e0fa4200424b81e603d40ca805f026a13ba0bec0f901e6132c074830f032a0e241b6814f0aba020c2a1824d09aa05e42bd83d681c313840b580f901e602c42658153007e05c4074830f032a0f1c0be80e10496063c06284a5080a023c17d8251074a15841b28388819f03cc04b80b109c2033c0b6856301e602c4257827907260ec213cc30d060a064c0b7c9010755033e04b80b101e612bc07a80cf02f205f42a185070217243c085414f861e06541b78388819f025c05880f901e6132c1878195019e053c0aa85430ac20e241b783b4819f025c05880f309c203e426580e902de05c421d8413031e1014172841b0496119c25082e70736157c16580930156033c13c803d11210b9e04b8171016203cc48583b90ac90b96020824f02f702ac062808e82df03cc1e683cb0ac20d1c2b1409781ea154c2998393012d038601f8153090e02aa04bc0f501e613fc0bd84e1061e065429884ab071a14bc1da809702de04d4287409781ea03e4261825102aa0a940b683cb01d2092c21b818f092a10742188405074e0cd419b8527012e03d407c84c301e613fc186830f05ce0b9406e852b0a5a02340e1803b03e9025e1828193078a0d9407a850d01f2130c0aa80f309fe042c28a80e100e204ec04b810302d1042e0ca810b024112ae07a84ab076a243e18281931201154e1db83b28a4303e407984c502aa1542271c0f301ea154c059852089bb03cc07a80f709ba02cc271490d81160314053490b81620b3c2b244e181e603d407b84e5016213821a3c30f032a0d1c1c643d7811a0fac1eb4909832a04d2483c6010b3a085c30449058316240e1ba83c4877b0b4c1de406780020fdc033490190d60f1247fc285050e0c4247ec21b0419052e0a5812c80f708bc09c807a91f7073c12a81d091f30eec1d948b983c622e246dc01711b52346117886287a3094c1e8827311a209c247bc3bb063e0ecc1d7831703160dd41e74875826221d247ac28b014523ce1c785b291e30e3c2e548ef805e01fa476c28d051e17da430c0f901e62182475c30d01f20c3c07b804b00a200940f8423b81f203cc019823b00fd23a60e9804c91cf17fc0eb858491cb160c08985e283cf079c090453581e603dc29a484d88ba07ea243c413087510660bb83b884d70fc4075408585a20bac135408381060024042431986321062178c22d0af10616118884c82b305541288382815305b415280a9090e0232070c07102fe0382078c1590216048a072c16d01e1027e0c2809f01ca0bc413942ad855a0a9c0e74387830e0bd41e242a9865e00e446981d1055207da12bc257070d238e0c188c681cf0bac07348e1826e04a241ac32b06f906a610a883503510b6e16d80d291bf0a9c14e48d38072234a16bc2d706210c2601c81d0844b01741054221844a0c2411048dd843604d246dc1d703490126052804887fb0bb4179827285ef0aec1394259823a22c2073c2a904b1027e0c2809f05ee039a03dc20307fa01ea0a2c031028923662e680c50bc1235e2fd80c50ba1235607980f5017505160a2807c88f3115423c48d3865e07321c5c31306c60d7c12d838a84bf097c1c3441181360704208845691a30a9c1798310919f0aec1064351904a041a0a8c35102a10aae15583aa90d70c9443f415182a20e0223dc21b04150cf608b833d08f6041a19fc38d067e21fa29fc2bb04e10f4616982d704e1055e1e8815685730f4415c425987a209620efc3d103bd14f61e8886a8623) (ReplayFast.packedGroup 6 0x74134436785560e7a1abc277056a084c41b4349822a0d221aac01d0d110d4e09c8368869f074c13a81a6869b0c7c355404983b601221a4c3e111750b3e1678108841b0b041064347885a04221a2c38f0ed50cfe1c7875c86770e641d7418d888a233423e841f03190ce608b810485d30c8c1744337842e20ac1fd8200866b08b44314309822a226a17ec88702e90bee116883c85d30c7c3ba4233864608ca162c31f05890b9e18d875682b307540ac42e5863e0c6c40e42e3863e0c6c38f42e186360c7c40b42df8046007434342dd83aa224216cc31b0f850b3e42f810085970c6c3c342c985421a0a163c3230e9d09e600e8278858b0c6c3e7424d81aa0932159c31f0f910ac619187ae854b0c8c18f86a2854704c441642a180360064383429f871e1a9213cc0210cb909a610c887084ab0c7c34542518432155a127c2310272014a126c2930135092e01180210e09083e160820e8357075c0d54243876e0542120c0210e1d08ee00f871a847308c42bc423386360c7c40540e981fa03a446141fb86361cba0d5c49d11b50496092810e831f06f423c833a831b0d4c19c8840829f053c1a94189909a11220c0c2b510c505fe465844882fb0754455417b822a04643274179871e200a0adc15b032d05de114887282eb0a3c0e04173871e1efa071c18901c505c6109889d089105be15a846504d105b6228815882d71b940aec38f0dcd056614781be82ab076c08c842a82a70fd4212415182020d540a7c43f0845052e0c18156828b0c4c14a82ad04dd04ee189837b06ae0eb2085c3fd048503c60a3810e81df084c0fd40ed83aa06fa074c12f11c1039615d88cf07a2083a070c2d10621037e15a884881bb074c44840ab84a602aa047c365011d036e02a814481b301540a540d7806e14d2069c0570475033e1978308819b0cbc24240cb80b22352064c2d901a5031e108820a817f005c0ed81a6816f017410640b583361682059c1d5119902ae12a8894815308c409c8566814f0a4c0df40978dd61be411586f0811f040c07980f5032a064c0378139029a13c2046c84b08120002030c325111900f647c808d01e603d405f803d00c21822046c0f301ea02fc01e85f9076603cc07a80bf007a18240468907076e0d541da8481084e023c42a85fc811f0c14484846f120a049a046c9091191022e1c7860c80c3167409885f8807b0ed40638365012e03d40458061016e03e407980b5097202342808251079a129c07480b3007a023c0ac848b014e0fb2047c08b00c202dc05a80c7012e03d4079808d0a020ccc01e80f501e6129c07b84d9061a0eac281816d066e13b4054808f014f0b1c1628505072e13ea047c03d01660d9407a80f901e612e41288155079a129c07b84d901d210bc21e841307d60d34055808f070200641ee83f9014e05441a7806c81530654065403d81ea03e407984b904a2055407b84d9061a0c94195832d06ea0dcc1d584f1010613e428180750b9617042e385bd066a0cdc1a8882f01d600f405440c7860a064c1e283b4816703d407984a701ee136415282790a05025e04580f501e60c140c982e10a0e0f1407a808b00c202d405b80f305be13e41708507094e0dcc04b8173014f14141cc8316812f018404580b7016a03cc07a82e10a0e0b7c27c837909e205e41b9836501ee136425382dd09fa09e4281816d01f212e4046850104a205540748489066a13d40e180cc811b0184079808b016e02d407a84a7012d018607c80f3061e065404684ad098a0184128824f0aa20cfc2a2406181e6023404584dd01ea13cc03084e3054a02cc16480e9014e141c17083ed09260e8407240a7860a064c1e280b30116137403084e3054a03cc07a808d09e60b2407480a707da124c0b6830f032a031c1c68333074d031e079808d06ca02cc04584dd00c2138c15280f509e60b2407480a705fa0fb4245816d01f213140ca85510a42031c1c183370a6e0324065c03b0249032620b83ef02f5029e045806109c603cc04684ad05ba0acc16f854d0a92029c2a880c901960dcc06680f3038608e42a283350c590336186830505360ecc1cb827081930c140c983c5018f023407984ad10d5029e187819506da0e22030c0b301e60234256808b01ea031c03080a705c20382059c0f3011a12b407a830f032a0f341e385510a0e243c1c6406181e6023407a84ad0116137418682a1053e0a8c2a5854d0a8a09e42838061075602cc29080f30aa2031c07c84c5060a0c3c0ca8333069214dc01f808f080a122c1c1836506ce15240e18241026a2322030c0f301f2131407a84f3061e0c2c03081ab0a8d02ce18781950165031e07980f9098a0c3c0ca8251049e15442a280b3868a0e32053c08b01e603d404684f3059203a41f6849f011603cc07a808d09e60b2407980f509e610641c98554811b02341da4097861e0654053408d81ea022c05984a9061e065404680a70a3d023604b80f5011602cc254830d060a064c06380cb011a05bc271408d86ca03e407a80b3097e1444038825102aa0f3417184dd01d20a9406483ed05fa10cc24583ef02760e0c0468337020e00f41f040c981ea12a418680f901e60c3c16282b10a3621ac064832b06e6020c2e385c5066a0a0c0f8851681970c140c983c4818f022c1828193078a03e407a80b3097e12a417184dd06ca))) (q (q (ReplayFast.packedGroup 6 0x35c01f85d9071e177a01fc03501ae06540c9803f11e616aa01fc04b002603cc07b80370146035c065830501f203d41858089018a130400081c307ee01a41088225029d00d601a85a70baa059c01a80cb0bfe031430b80f901e600fc2e08055059a04dc1a3403f82ce012c01d8035007e0c3407c80f5061e01bc044808f07fe1302025c03500e2059c07c80f700e6185c2c68029014200941d0804a814300d42d3803d0c3e0c34182802901ee03cc051829b033e032c2ff82bb03e2188c00282150256175409788a480e706540cd80d700e602ec46488c711ee04d203ac0d701a602ea039c03701ae032c182830b074e053a038c00f00e601c41a040738b4e006c3094071806e059c07c819501ee0fe40f3804a806b059c01a85d10856059c01a861b00ea03cc07b801300e20f642348457089a0a2c0de80a304de08a4091800904ea082c10881a311261852038c075002603cc07b802f00aa0fbc0518229108900d603a80f301ee01c414580a3001200bc01a810b0b6900d607b80f300e20a2c051802f001201d401d816703720c3418781950326028422b81bd0462031c0df812d029a018401a81f503da045c03941bf81ee03cc14580a30012042e00983e3085a10d2063c075085601c414580a108ae06f41168229089a03dc07980a3001200ec0dc830d061e07cc1e7813702122094063801301d5031e2ec88a107a2174c2eb80c70345028607b80f30146002421b407180ea00ec0dc830d061e06fc0da8457022e0f9c08480a1021602a4246807103da07ca038c0f901e6135c038855a82170ff408540a180ea06fc22b83fd0142042e24685b481430c340dc8305053606fc22b83e7021204dc03a81b5022e0ff401d830f0152028424681ed03e60f3c08583a7001e0f620f6c5dd00c2176a03ac07503d90ffe03081f283db06e421581ed02ce03cc07b83ff0afe1624201c02f11ea0ff21ffc19f01e603dc01480a305160ffc007846887ff03dc079802901460a2c0b3840707fe16f20f6c30d060a03cc07b829b080a164203ac0f301ee07b414580a3005216040b38589086615f44368019018a10b4455810900ea04dc20141ed82ce06fc22b83e703da002401484350b1107b623481ed068315f400c858083db003c0b383ff0b46007400c81ed0c2907c618680f9061e03dc1fc804b068207c20f6c16703da1742219c42b02ce06e406580f301ee17ec301819f0866161401480a3051607b40da81bf07fa0ffc2fe8111089e16e400788eb088a02a42ce81a50c16086418c8608886710ac065860301e603dc219843b0516028c137802f04ea16e421c842d08aa112c0de8229045a1804112821103460a0c2fe443982ce032c2fd8439020d10ee06581670bf606d421cc1130bf10ff602a83fc885703dc079830d03720c14131829b014600bc0b3843908760a34215861d087a03ac4558825045a04243178137118d10f600885b2887703dc079830d03720c14131829b014600240b381bf08ae0f9c096838f026e042430e443981ee03cc18681b9060a098c14d80a3005200240b385890b2a227c22b843787ce10d624b81088867032c008859c886308bc1c0442f8bfe175406285a6806b065401a88508857172c14685c088470e3c2e2441d8c560e3c317434790da0d1a1fec02f01f203cc16683fd00fd106e01083d880e703e407984cd00e614e2091c1230c310f461e885d287f303e407b83f8883308b4111883903f9105e10d83d4882b0ca44464413802a20c2047c6170c4e0c1407c80f5061e06540c985c10492053409c808f097a01cc28943ff81f203dc025804d0222074c0da41ed81f203dc012804b009a07b41ff44058052028a05dc005060a03cc07a830b007a02ec161440381f203cc07a84bd00ee12e2200c28f052618c2091c22d0b7900fe18680f901ea0c3c0ca80f7024607d42c684c109be00fc28543ff81f2065407b8111024623a40da43fd826e23021fdc1d311550fe6014804c87eb066c43343ed860a0c2c02c814e87d7065446e435b804603e407b88910002074c20f88bf00a10d661f58195026a0d641ad805d033a0fb21f7c0f901e623ba1f6c305032604b418b8903075d0fae0d083e9861e0c2c10f43e5860a0c3c193832504910f8647885c4879f03e407983ce87af008400e859887a3005c0108580879f15041e784cf00ee131a1e7c0f901e60ffa1e6c2af00790f1610a883682c309cc13882a705e60a720a0c11b028222c2087c0390286043c0b0883485eb0f141e782f504e5056e0c1815a85030a04138414b8256052c09643cb877623e41d782ef05a20b0a1d0c111116505260a483a0878f017409443bf83b222aa073c0e7091d0ee610a820081cf06dc073827085af123c0d982a705ad094600e82508763067418b42a1803a0a821d6c0250869083602d820c841f016c10743a7833a12421d2c147065a043a1d0c13f032d0e5e18f80b487270674194887e87230154095436387760d8a1c6c1d5022a06d21c5c01d07b10bf615a822b05f903a6212842d01d10e2611781808707210c0754381856a080a1bdc3bb11f20ebc1c58191079d0de613a884a80930084024437587c2213a052c825109d02660528098829f0b0c01e40fd829e03f21b9c11511650dbe1ed842081d30454074436d81aa026e1ef840f01350da61c787c684d3) (ReplayFast.packedGroup 6 0x17e026805f042a032c300405f809a0f6423080cb007a20ec300404d809a0104031821500bd018e01385d70b860314022c3cd0089017e00083f700be16ec2da85c3105603142e4806d025e018202fc02701e603d406a805f09ee01ac062858106b6173a02fc0f901e603d403184f700be1322031c0f901e603d403280630971019e15783b880c30c7c1b1404d808201342cb802701aa00f40758825015e01841578195032616a42cf85a300f616c40848137024e04bc09a8309063216ba026c041007a009c075840d07b211340578061060a0c2c2cb85b306da093414585a706860d3c066404581aa02e2021c01d005f006c30840278196001c02280410b6e00bc1088323004e06dc2cd80250b0602242e6800f008604bc2f080c500cd009e0228027060a0c2c14183ed11aa053a021c007008a0c8c01385eb005e08440214045800e009c2f5802f0bce08542cd40438b36085c1b185f2804f009c003804304ea166c0178211041a0212021c0070646166c051802f042206dc0d7800503a600bc10880070762082c11481c5115617a2013c05d000e166c01785e7043217cc18f819d008616dc18b800701a617a42cd802f0422023c11480a3000e03e407980f707b2115c0de81d303aa075c2f785830652009c02885e500fa044409b83828087001c2cd802f0422179c0478229060a0c3c03780430492001c2f4859b005e179c10c85f3014606740ca8193063205f42f8404380de00bc10880070b36179c047819d000e166c01785e7043217cc18f80b5062e0f940e28044805f001c2cd80730b6e010c2f3804d000e178c003802f0bea166c05180a10bd6067402e80710bca0f8c074886b0bdd010e003802f0bea166c05085eb064601a4021812f026217cc10d805d025208941b8836080e304bc0a3812880d3001c2f14043800e17dc2cd80a300020fdc0368043000e166c05085eb050609c415e88d8805f001c03985b7014217ac1b2802f026e04e42f2805d00d204a409780710bce0c1407c830f032a03dc09a83eb07aa11ec124832f00720eb40f0812480e3001c2cd804d80d6160c1ad85e2805f00bc00380730b6e166c05180a10bd603e407b80b10bd20f74432804d04360eb42c1808900f208a4112404d800e166c05180730b6e02c42f483dd10ca179c0268583011201e41148071064e001c05088810bd501c6186830f055207dc022c04500e10136003859b014603e407b802d00d2037402640b18146001c07c8195032603dc11883e307b20f74216845710ca06f403c81d30112160c0288111020a1794015811d009a17c401281850bcd00be1b2800700e616dc2cd80a3014217ac182830f061602c42f48249046215e4112828b005e089a058c007014217ac03985b700ba166c05180f9032a064c07b83dd10ca02c42f38323075a160c035812f025202d40a640b1800e02842f5806900ba166c0ce830f06160684113800d044a00b411488830b0501ce07c80f301b6001c05085eb01a617a402b859b014601a403940a3800e006c2f1407381f203dc051802710c201cc02640a3800e179407c80f30b0602c41148083026e028a058c007115615e40eb828b0bce00be449802e80d3001c03480410b6d01a600380a10bd601a42c185e3004a179c464812f06b5028e472838280d3001c2e680070b360224007800107ee01a406280cb0bc1028600380410b6e02842f4822d03fe11842f185cd003e0f62050c3cd0336010400385b7014217cc0ca81930402116c22c848301620c5c05a80a3064e0cac2f285f106a617d2058c0070be606540c9831b064617c42f185e7031a04c42cd40a3800e08b411785e9065617d2050c007063e01042db80a103fe08b411785e907ea17d2050c0070bc602842f38023108d028600385e3008216dc05085f5045e07fc22e80070b36006c1ee40a1800e11bc0c9832d02d1023e0038215041617aa046c01b1059021600385cd003202342f0407580b602f2039c22907f500d601a812b032a0e5c09a407181f203dc0288007032a064c2c185e50be2166c2db8071022e02242664071800e06540c985830be2076c2f34045832a0482021c38f0bd9010607c80f301b600d60c9800702d100be00388ed080217b2003c043019600f4003804500c200d4096802f026e0dba01ac2af008200d40e980cb060a03cc187830b01ee002402e80550146163c16180850afa15fc14580d7036216342c5821508310186182830b033a067c161402f82ce001c095812f025a010c020819503260034017814d10d6164c07d8586808b010c0208007001e0014095812d025e04dc1678586800f00d40e983f9000a001c095812d11ee2422021c041006a074c0b380f901ee16241fc8051000a009408885a30c1e18542e8886d084a2104097812a808301140b380cb008217ec0218035032a059c01d811f00e6032c022804111ae168a022c01100261662020c04500ea00ec01a816701960c1407c830f032a064c07b80d70bfe239c0ec80710bfa181c2dc80610c1609240a682310272139c02084d080eb0114065804a80e703e407a80f70976010426d40459166010e01a80f901e603d407b8043008a12cc25a80b1096d01c607980f7080500fe1358046806b00d406b803f07c200d401b819b00aa01d4006403f806a035c065803f0097022c301403f806a)) (q (ReplayFast.packedGroup 6 0x14fc3ac82af0ea605c4239403b871e1d540ec817f089e111401d874f017f036c031403b807602fc06981a504ea013429f875904261d4a0bfc1d90946029c1d18721067a059c3a6417788ae0f9c43d417581161da204bc09702ea2064116881082eb08c4117880e824b0cb445b40b7841208d40924043844a010c05b416f86460d9c16a88688007077424781af0006094c447415b843a07ac01283d482af0a0c026412d88c204b2039c32f04de01cc1394155851e0bea0a9c0190036004431f414d843205320a8c02306a905360bf81a482871c1400d865e828300f411382eb041103be0c3833a80cf03bc033821503f904d609a812681370c4c0a08163013505060b1802f0732050c44c4073807201ca07cc0f900db222c2514067854a019c0aa815080cf0c7c0ab831f02a61aa4033869704aa008c0b3866d0d5e0a4c0a0406784aa019c0ad834d022a008c0a6808108ae01b20adc06704aa04540ea8023029a020422b81a704ca03b20a9c25500460c7c0a9815b0d2d055e0ab86aa82b7019c1b9825482a706e418f8157069a054c016831f004e0a2c0a0c0b10cfa0c7c189816306da196c0a0802e82ab095418f81550cc9055e1c786ae82ab019c07c842107e220a408c8155009209d413b834d04de0a2c251831f02a719b405086a882a30c7c31b40c1800a083416082db0181053e149841082970bc4451887080cf032417082c50466008c0a5821507b221c4171846104ea09dc172806704e105361f3810682970c7c18d86ac82930f741ec845d025b1134454409b80de22c2020c041024d01de04d83d908ae070403b887682570e3c3694129871e1ea2092c23d0079048e12f8257039902ae17980ab048d048600c83de823f007c1a4411b871e1dc208bc7db021f0e3c3ef410b871e1de206fc2170032037a082c01b0cb103fe2bb80f8811b04c404640fd84ea013207dc03d051208741c2835c80e70b441568072815702ac44740f98232005407f40f78796013205ec01d017901ce01c807281eb00740d440f3865a043a074c32904b10196193806481cf007c01082c881c708b4455404d81c60eec0268319113101861d982ef075d01361dd831f00c20e7c15580e7009a0eac18083070766231c137804d116a0b0a073c3bb075d038e1dd806100160ebc096804d83160132030c31f077601841af825b01c606740cc83bd043d038e1dd83af00c20c7c1dd835f04b60e7c47c82d305de00f41d480e3062d039639e8741045a1ada071c31f07760d7c1b5837a81c3092c06ec7110f4102061a8844680cb0784032407f80fe038c04040db800a001e191800681af0ad419a406d83aa02ec0764065863a073c0e6806d063a0192025c04b04e5005e0eb80170376080c14582af04da069a03ac23f00e9034e010801d002e18ca067c6e9071e1bb2066c26f03a223ec17682d1055a00f2032c2f300c9032e117821503fd032646388c911c60132023c1d908e202240a98046818f216407f405f80ba017a05ec2190262054205dc28b1142069a05cc22d115d02c602c88ad057e032406040af84262172050c2990141009e0138272814707544448250814309cc01b8026811f0c8c144408b80b2018a042c1870769020e2108829044501f600d8131042e0dfc07e407b88f60c8447e8043082d01d611b803c80e70cbc06788fb05da00f2038c00b10cd01be08d802e80db094c0f481b2800f0a0c137800701cd01ae003815a80d3001c0a44065800e0b5a031c0070295017e00380e480af001c47f404d800e055a025c0070571010e00381de8083001c29e403d800e0c42017c007032d009e003831303a20bb447d826f028a0382003c0cb061a001c1828043053a00bc17b8027009500c6190848e804f0104026803d00ae009c018829306d90136017830d000e0c14021829d0b960bdc2114045845a07fa01ec0310b66172c2ef80c5008900be01e802f050600f413a80430062009c02686290c4a17fc311829102dd01360138401006203ac414841d009a088c02085c4809b00c40b7808a807b013401e4057808600c42ff842f008a1702026c30d000e0c14021829d061609bc1614043805e11bc0038193065e05a201ac327111900c6018801b003e1662018c1950326167c00c85ce805f00c401a802f06b22322017c05f005d00c61f48034805f00d4187830b043e00c4114802f055e110a018c30b061e00d410f83d908ae00bc1578027008600c4069861f0af205d414582730c41010e01782af01e603d403a40318b7e01342d2402f805e1884185830f006a087c15d803c805f0c2c1878035043e098c013802f00b6015c10385fd0b7e0354031402f86160c3c01a85a5043e03e4079804301a6187c017806500fe020c018813701d60f6c30a406582ee009a021c5a5008616942df8065009b01342fe406586160c3c01a821f00d20814032406981e603d405e406586160c3c01a820f043d018e07a80f309fe03dc272830d0616174c14480930abd017e01785a4806b00d402f80410b7d017e01a80cb0bfa1694017804d808a03142e94045808a009a01ac3d7009a08340138305061e02dc02e822500820aec114805f0b8a00d409682490b8204dc0a3828f0ace16f202fc02700ba06540c9805f07b2181422b806302ea17fa031c05d0069017e24b8052809b013402f80cb0b39) (ReplayFast.packedGroup 6 0x1ea025c1ad04fe02da016c033005a002c034804b071e1d74035879f065a1daa035c38f00fa007c1b9879a80971d54035804a80d300cc016800300d201c41c7875d017201f61c7870280e308ac3aa806b0eca1e54380801f02ce216c392406b8f1e0dcc00d867880d300b40058069071e01ac3c1832f0ed501ae3cd875d0e06018c02a811f0d8101a6019800b00d200cc3aa802d0f1e0454001806b00fa1e42035c03301ed01a63b2832f0ef9012e3b2832d0f2500ce016800b000601fc0388033009601ac196806880d7000c0058033005a01fc038804b00c6001444c8069065e001c1cd877700d61db2034c0bf0ebd012e0118081065a012c06c86bb00d219c2040c0810662008c0b1810d05ea049c1da812f005e0abc42a8133084a109c22f812d077219f2040c32f113219c41db80bd077605d2019c0710006002c016807f022a026405f8033018d01c6001800b005a0204038877f01061d9c19680f90f31020e038807f02061dfc19880d90d7e19ec116821501060a2c137827304ea0abc0c4887880e301fc1958071010302fc3b9407180e2226402683b70cf602f43cb407f8eae018c03f87510102036c3a7407f80c619bc02a86b9000a0cbc195874d0eb603b4117842d08be07fc065821102e1012e196832b0ec100b60058329009601fc005804b005a0c94077879f00c60154360868100360dd2077c0ef071e0c9444c839b08260f4c32440ef864a03bc3cf87790046018c02a83750d8103be192838f0ee203dc3c88899076e02f433c40a9851a02a2025c0bf0006002c1928327009603bc07c8777015a1e7444c867f076e02f207cc89901e70e6c0354083845a159c041813701e3009c42a40ef81de02fc3b640ef913219d41db83bb017a1e02025c327064a0ca43a687510eb6012c21680ed80c6015442786b8809708ac22a845f0096208a05cc22b003e218c133857881670a0c03540ad87762262036c29305e1002e237800a80cf01b4238403380661d3a005c0ad0016019c08540ad867e002a053c22b014715e4028c89710c5012e44b82028017002c001804b01461dc43aa878f0f2a01443be81d5015a1e4410980b3088e20a40b380a70e4902b601180ad02ce1c92056c1d5052603f443740518336014418b40a3801623140318163067600a400482f5027a028a03ac07501e5028e02080f0812308ac0c7408180aa1ae4337822d042a0074457407f868a1d92005c46f001501f603e867880ef066418b406b84e209bc157828b107d009e09781268017002c3bc811b00161d3c02588c50ebe1dcc08a82e9117a10a420f88750ce5002e001802700161d72013c38f00ce009a034c2150171019e001800b801601461cc889906760ecc0c38069005e0abc093815f025e0df442a8229084a117c03340278eaa009c462404b8636002e18b800b00c500f646280ef02d100ce00d86728053058c017400380060e3c3c6400380521e343a98785007a09bc13a80030ef6224c13e86ff0ede007c0198167015a1c8c149886f03a607543c3811d00d603a2019c785007a09bc13a80030ef6191c0eb886f0526059c39140298ea61d8c3c68785007a09bc13a80030ef6224c3b780290f0e04540ea8081110900a63c2803d11261dbc01180290222031a014c0330f0a00f4449876f004609bc13e827500061dec0148723015a0a4c437807703a61af40288091009500a6019807f0052013e0028062805300a43c2803d04de09f4027804b04c20e541a5407f8f0a00f4137827d03de012a019c6470226041c216844b007a000c3bd878504de09d401981d7110900f603f876f007a1e1c3a9828b00061dec3c280f901d901fe1458753007a1e1c001877b03aa008c4378275009a1e24051867680d701ac028403d80fe0ca401e407f8ea61e14145876300fe1e1c001877b022a0e340da876f03b203b632380a1804a001a03fc763007a0c94145878b00061dec05486bd00930154031403d8f0a0c6c46240038f0a01243b78893007a0cbc024876f01da000c3c2403d8f0a01243b780ed0ec6224c14a82970532000c189832b0396071c0e4878b0506036c0b7848f035e00f4007825d06ea01fc35e4003852e0a54191828302de000c01e40498ea6008c0768049065e02843b140cd853201c413740a186e61e1a024c78501da1e1c01b8723019a01cc14a8297015e012432380a102470e1c07ac33b1189033607687870ec60266011837280930a2c02483f3081e0262024c11900921bfa01bc299006e033441340ed8f0a067c193833305960c5a04cc0990dfd00ee23b842c80670a0c3b74027804e03243a94027804e1d4417382c7063e1d64109866f04a2111c224882908ba0804157802d04e60a2c076402780661d6c013802d867e1d52013c2e7007619140168027028a0a5c05080af856e0a02050c02d007a01d40f285ac81270754057403380660b9c18f8759058e084c18a80930ea207540d580af0c8a1ae4203800f115d024e18d831306ca0c7c173803b0c8a00b409180330eb20dfc163821303f20c8c33782210dfa034407a852904ee024c3aa84eb014205140564033863e1d64173837f058e0c4c114822f04561ae43a88033039a074c337801d029a04bc1c841718ab21d3a01dc75d071e00ec3aa8751017e1d3c0ed817100e3018c1cd839d00e222620b8c04d04e2)))) (q (q (ReplayFast.packedGroup 6 0x2fc334807905461ce2020c02700d6010402b802b113202fc40680f3100d01ae02f80268083015c0138293008207e41118453081e02c403e40418192015c0138041017e046a020c2930081015e0048056809701c40b38037057614fc17b804b025a058415382ff06060f0409d814080af009c0b182f5006e03d4031810d000a049c097882d000e020a015c16300460bd41f1842501ea043407840278056008c014813d004d010604581028057010401580570dca032440480ed00d6059c39b406b80da201202bc02b02ba00ac0358041005603240b380f9071e0bc4403402b805603040844051813602a2015c04100ae01bc015815b00a100ae01580c9010e11bc1898167004a02443a2873f0cd622640988217048502461ec845708c211ac40980ab102901be01d806f0192022604580f680df015c02080c900de021e37a86ef0456059c35a885b0ded01be20a816700de1d143a386410e861cfc0ec8119012101be05282931042207c044865280af00ec02b402b80560e940b1806e80af025c012802b033201042b780c9005a015c0b3809d071e1bec17e86b680af0f642308167071e021c1478056812f002420a80410192059c1c781b9013e0a3c439816d010e025c0ec863c814b08e4178846901a21942020c041014a006c353801f071e1c72052c0a5008201ac076407781360ec2020c041019e0104052816a808301dc05a80e48013018c0048040816b00e4020c163028e01041d24077819201dc05a87fd10021ffc11787fd01160604016410386da00b203bc32300ee03ae086802681cb00ec0bc87fe817711340ea80bb08d1036e11683c881a3076440c40ab852608e2054c19d065a0c5a043c3d908ae088c043409f83721d2432180e5077d022611883be810f08e440d406980ba01a2025c0710576012c29f403f811200fa041c02300361a7203cc023003619a2009c0130f7901c619688c480af1d0406d874a80a301341dd806100ad00ee196846e80270d940288013006e1c24058875100be01243db86c7013e0914068868500e208bc062837509f21e8c06a81670e51004e009803b007b05343d3403b86ca00d605a80a88027022c064802d0092004c07382b501061ac43628277007a1952009c3650152022c064802d015600d4024801301ce04ac09c822f0862116c42b882500f2021c45d40138116032401680ab009200ec00980eb07122094366887b0c7100ee08180150e161f0c325813900760ce2055c36501520324045802d0156012405a80e10d860e24073c0c906d102d605a8399113102ae0738365015203240838115015604a208ac0e7011603240168013056a23440954107814a1e92073c4750251020e0418388815700e419781e3004a22e405588d281730e4c3e840a980f605cc3dc40a5865e11ba03dc07b00a202943d9804901921b443e2868d003a08540a540a5817e01ea028c05101ce01ec08f805180f602c4064803300a2029c06480490d9202a43d2824f0229014603d80490192059c02880eb0d9202943d240a9809203240a281670f8e216c3954051845607e4028813e80fb0934016407b80f601f4024808b01920514365802d0f8202a439680d502461042054c167020e1e9a03ec049011603240a2802d00fa0a3c09a841101aa1b2203ec0c9011600b4024807d01520e3c06d87a901721b4a054c6c90f4a02a43e3407d82ce01f20a6c0c9020e1f020a2c22b04621b2209fc2390af208ac3644135856a20fa00bc45708c2113400b412d84e2237c1394125842a1a22091c2930f99042e15a815480f701ec3e54001800203243db40018192042c09180010f85048e3d287c30142224c325828b02ee128a07ec28b01f900063d681d505be000208fc00f000d04760ea800081fb07642344001800211a422280ba819b0014004806480eb00740a44073803a03f201ec01d078900de01e8075006d00f6066803d065e048c039411b85be1a7c00d87ac822b1cac05e8734802b1b6405e86c8802700540094105820a008c120410584761ed2073c2a101ce045433040af8d86008c36a40818102008c0824037865600da03ac073052a00a40578074807b02b40b48191030604d201bc0370079012e13d804a8087010c0d94085810a00ba08ac02304f1044e0cf81248223113413281a6820f02f408880bd020e1f2c02483750d95041e05e81130656045408381510f5d041e03186890012045408387ae822b06840cc82b1062d044e08980bd0f7202f4064804901161b2c1ec822d0d1211841e480f70f91044e05e81118e1a0064344410b86d21f02084c01b003e198a083c21508d903f61ec8461042a0ee4453887081f30a34147873a81df0a3c17840ed8046006c35040db84560e02065c22f03fd005600d801f002a18ca061c00900c502f60618063000a02f4011801b003e001c33040c7845a028a061c0bd0036007c33180bd0183007c00d838f0ccd02f61f1842d021204dc01340878222021a05cc0a508b502de13a81210816212a013c027105902761c786f2813304cc09f812680b71c2401087aa801b016c160820f001a026417c83b4813311fc061400d80b60b040ce80c1001a0274061408384f20b22040c6c5003a195203fc2410f69004e0a986350026197203ec38f0e6501ee1c787d480e31a1400c870880d7006c14f4069804a) (q (ReplayFast.packedGroup 5 0x1fca00cc71500d200943f980430262084404580190ec900fe327817b008d00f61bb847a806702f40a64017802e00760248000802f02f4019832d021e00cc01e8325065a0e3c3fb81d5003a0f6400b403d80660cac196803b871e1f9200ec01d0d3500e61c787ee8067032419687db00660cb419587e3064a1fc40ea87e7112200d610a869480670cb43ed801d0d2900be38a838f0e3100ae00f8142805302f4000401980322292013c0c504de09d404a4017822211a2009c01d00250046008803e802b0024057400f8f4e003623a8008800f023c07d400180020034365819f006e1b1c03d886b0d9a001c3678157009a1b1404086b104ea07540d3841b0899001e000800d0d96067c01b86c700f621ac36680090192005400386c50102084c16e400780020034365819f006e1b1c03d886b0d9a0a0c00380a104de003c07e863880270e2c05d400d825600060008009007a0004073838f03f2022c01680f70e1e1f4c06f868e800302fc064803700021edc00487a30f561a1400e800d0f76002c1ba87bc801b00dc03a868480170264005400180be02c401980010f6a1eb4341800d0f62085c06d849908b20a2c204826f06f21c1a006c07b0132021415782fb05261c9c0b2802e8003002403d800104f2031a000c037033e21ac000400b87760ebc1e1802e8013002c01a8009006e003403d8012801b00ec005c00b0012010436580370d8e01ec02586c90d8a044c36780810291002e0048041001a1ebc014800b0f72066c19580c90f8200e418b870d004211b410982b2801b002c0048037002600dc006804b0f6d003601b87ab00b600dc0a481130f75002e020800900161ebc03d816701621d3c006804b0f59003639380d50f6a0a4c015400b80120104005802700f6059c006804b0e55003603d832d118a07ec08980930e61002e004800d00f6002c00b802101a60144385401780f60cb4462804b07b202ec16c400b816201ec19681f9045a002c06a8017029e041200bc22d07b2014c0be8457002e04dc43e80e90fa1005e22b801710fa1932006c00900821f34149800d0eaa05441b6400d801201043e68293001a1f04092849880830024095826300520cb4004838f0f6a010402b875d02ce1ccc08587c700d601dc069406b87b2115c0ac80b880af00241318029071e015c00687c680af01040b38733020a03ba020c7bf01921f1c01c87b5065a01fc1cb846d04261f4a01ac03b0053002401a402782ce1cb2004c027008200a4004816305ea015a014c0290101015e07580f4808302fc0134029801200a2015c22d082100a601380410056058c17a80f502ce00a408681270266) (ReplayFast.packedGroup 4 0x24014800103f2215409880890fe500be10a8461089a0ee44538878804f00dc08b402580761f8a00bc0bf002d007e01b802e802700d4001c7a50026000c3ec40138072004c3f340038072000c3f34013803e055c3f54003806e1f8434987130162000c011819f0242004c20587e9004e21ac024828b0fda08e400a401f8d26007c15187a4803f006c3d2401980f61e8a00bc00508dd005600a80190db500560048029002e1b5400a86d9057614fc47c865704ea09a436f40158052005c36a819f002a21ac37080370dae1acc01080a6802f00a40cf801510d61b8401b86d7050602cc29f86d8802b00a436e80370dae00540ab889301421b7c32b8001051618ec0988066802b00a436e86d5002a00dc014811d0dad001600280d90001001605e8004800f0e3c3fd4005800a0cb4003801f0ff6023434d4005865a04a40024007802e013414383bb050a0184003401f871e001200cc38f0dc5001601980050032007c007401980660cb438a40058066003c019832d00321f9c19587e300c6015402c86db0d2a1d9411680050fe60f2422c83f710561c52002c32d00660cac3f180190fce018c02a86db0d2a005c00280590eca038c0e98031016e1c5200cc32d0066005c34a83250fe20cac3f1831300ba036436d8019007e04bc09883c7007a))) (q (q (ReplayFast.packedGroup 3 0x193c03283d50fe2074c0bd80108017030c00080c900060084004800f0d2a006c0248063002a03343f880ff0c9e078c0098459083e040409887f3001602b2009c1ff019608a42d687f48003012401080270012000400480c900250006000869480430094004c0bf001200dc3eb80c9000601cc34840098192000c0248015045a002405f80dd01450026010801501b20022010c0c9000608b403980a30042197a004c0370032002405f87dd0192000c011869907b200ba004c0c9000608ac06480bf000603840514001801200a400a80010192000c01884250896117c4668045019607fc0e987e30fea08a406185ac8063) (ReplayFast.packedGroup 2 0x8c0038357003d001e00080c90012022400340058042066c004800b000a214a005c01d00560324001808b005a000402480150712007400080c9011600b400182b500121c5c34c833701121fe2000c02100120324001800f0002002c10880c30d2a085c3f980110027012400a401180121a5402783210a4a)) (q (ReplayFast.packedGroup 1 0x38400280010372032400180170092022c00a802d01ae00ac00c40058012032400780890d2a02343f94001800200840648003011600b400e8005004e) (ReplayFast.packedGroup 0 0x3a02f4006808b000e001400080c9000600b406b8012800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14089 : (runProg 6 (evenMask 217) (s14089,get4 s14089 0) p14089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h70 h73 h85 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u93 := (R u125 (R u89 (R u85 Z1510 85) 89) 125)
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
  have u117 := (R u125 (R u113 (R u85 Z2725 85) 113) 125)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u90 := (R (R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93) u121 121)
  have u91 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93) u121 121)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u122 (R u90 (R u89 Z1337 89) 90) 122)
  have u94 := (R u122 (R u90 (R u89 Z1340 89) 90) 122)
  have u82 := (R u122 (R u90 (R u89 Z1342 89) 90) 122)
  have u74 := (R u122 (R u90 (R u89 Z1343 89) 90) 122)
  have u27 := (R u91 Z1360 91)
  have good : Claims4 f s14089 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z7737,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3394,Z6318⟩,⟨Z349,(R u122 Z2168 122),Z3817,(R (R Z6944 u70 70) u123 123)⟩,⟨(R (R (R Z908 u17 17) u26 26) u50 50),(R u112 Z2473 112),Z5069,(R Z7195 u74 74)⟩,⟨(R u32 Z1582 32),Z2864,(R Z5962 u74 74),Z7456⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7828 u123 123),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1973 u70 70),Z3489,Z6542⟩,⟨(R u91 Z558 91),(R u48 Z2255 48),Z3879,(R Z6994 u70 70)⟩,⟨(R (R Z1037 u82 82) u92 92),(R u113 Z2554 113),(R Z5145 u93 93),(R Z7293 u82 82)⟩,⟨Z1712,(R u57 Z3000 57),(R (R Z6048 u70 70) u82 82),(R Z7491 u82 82)⟩⟩,⟨⟨Z159,Z2024,Z3619,Z6772⟩,⟨(R (R Z669 u73 73) u93 93),(R u125 Z2341 125),Z4758,(R Z7080 u123 123)⟩,⟨Z1180,Z2664,Z5225,(R Z7375 u123 123)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R u125 Z3251 125),Z6134,(R Z7539 u82 82)⟩⟩,⟨⟨Z262,(R u112 Z2076 112),Z3670,(R (R Z6907 u70 70) u74 74)⟩,⟨Z749,(R u48 Z2404 48),Z4916,Z7103⟩,⟨(R u96 Z1245 96),(R Z2783 u117 117),Z5303,Z7414⟩,⟨Z1847,Z3325,Z6234,Z7597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7752 u123 123),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1918 u117 117),Z3412,Z6330⟩,⟨Z354,(R Z2184 u74 74),Z3830,(R (R Z6952 u70 70) u82 82)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u27 27) u51 51),(R u112 Z2478 112),(R Z5077 u93 93),(R (R Z7206 u74 74) u82 82)⟩,⟨(R u96 Z1606 96),Z2890,Z5978,Z7463⟩⟩,⟨⟨(R u65 Z116 65),Z1977,Z3498,(R Z6594 u123 123)⟩,⟨Z590,(R u112 Z2273 112),(R Z4148 u93 93),(R Z7004 u70 70)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R u113 Z2605 113),Z5161,(R Z7311 u82 82)⟩,⟨(R (R Z1737 u33 33) u50 50),(R u122 Z3092 122),(R Z6070 u70 70),(R (R Z7499 u82 82) u123 123)⟩⟩,⟨⟨(R Z165 u3 3),Z2028,Z3635,Z6786⟩,⟨Z678,(R u48 Z2352 48),Z4775,(R Z7087 u82 82)⟩,⟨(R u85 Z1189 85),Z2674,(R Z5260 u93 93),(R Z7386 u123 123)⟩,⟨Z1808,(R u48 (R u32 Z3280 32) 48),Z6150,(R Z7547 u82 82)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z2105 u9 9) u33 33),Z3756,(R Z6922 u70 70)⟩,⟨Z777,(R u48 Z2411 48),(R Z5007 u93 93),Z7138⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R Z2810 u51 51) u53 53),(R Z5368 u93 93),Z7418⟩,⟨Z1856,Z3333,Z6258,Z7606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7783,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1924,Z3430,(R Z6362 u82 82)⟩,⟨Z386,Z2205,Z3861,(R Z6962 u70 70)⟩,⟨Z989,(R u112 Z2487 112),(R Z5104 u93 93),(R Z7217 u74 74)⟩,⟨(R u96 Z1645 96),(R u122 Z2984 122),Z6002,Z7469⟩⟩,⟨⟨(R u65 Z126 65),Z1996,Z3536,(R Z6646 u123 123)⟩,⟨Z621,Z2302,(R Z4536 u93 93),(R (R Z7039 u74 74) u82 82)⟩,⟨Z1114,(R Z2626 u123 123),Z5184,(R Z7315 u82 82)⟩,⟨Z1760,(R u125 (R (R Z3154 u93 93) u121 121) 125),(R Z6086 u70 70),(R Z7526 u82 82)⟩⟩,⟨⟨Z192,(R u48 Z2050 48),Z3644,Z6859⟩,⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R u112 Z2375 112),Z4818,(R Z7091 u82 82)⟩,⟨(R u32 Z1216 32),Z2749,(R Z5264 u93 93),(R Z7402 u82 82)⟩,⟨Z1817,(R u112 (R u96 Z3306 96) 112),(R Z6182 u74 74),(R (R Z7555 u82 82) u123 123)⟩⟩,⟨⟨Z308,(R (R Z2134 u73 73) u121 121),Z3761,(R Z6933 u70 70)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2431 112),Z5059,Z7146⟩,⟨(R u32 Z1522 32),Z2823,(R Z5733 u93 93),Z7446⟩,⟨Z1865,Z3352,Z6272,Z7612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7804,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1943,Z3446,Z6418⟩,⟨(R (R (R Z536 u3 3) u9 9) u27 27),Z2230,Z3868,(R Z6967 u70 70)⟩,⟨Z1005,(R u113 Z2549 113),(R Z5140 u93 93),(R (R Z7225 u74 74) u123 123)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u122 (R u90 Z2990 90) 122),(R (R Z6034 u70 70) u74 74),Z7475⟩⟩,⟨⟨(R u65 Z130 65),Z2015,Z3615,(R Z6734 u82 82)⟩,⟨(R (R Z640 u5 5) u9 9),(R u125 Z2333 125),Z4751,(R Z7068 u82 82)⟩,⟨Z1167,Z2647,Z5198,Z7357⟩,⟨Z1765,(R (R Z3181 u58 58) u61 61),Z6110,(R Z7532 u82 82)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R u112 Z2067 112),Z3661,(R Z6891 u70 70)⟩,⟨Z737,(R u112 Z2387 112),Z4904,Z7099⟩,⟨(R u96 Z1232 96),Z2779,Z5269,(R Z7406 u82 82)⟩,⟨Z1828,Z3319,(R Z6206 u74 74),Z7589⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z2162 u58 58),Z3799,(R Z6939 u70 70)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2435 112),Z5065,Z7159⟩,⟨(R u32 Z1574 32),Z2833,(R Z5746 u93 93),(R Z7451 u123 123)⟩,⟨Z1871,Z3375,(R Z6294 u82 82),Z7623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7739 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3395,Z6322⟩,⟨Z350,(R u122 Z2170 122),Z3820,(R (R Z6949 u70 70) u82 82)⟩,⟨Z936,(R u112 Z2474 112),Z5070,(R (R Z7200 u74 74) u123 123)⟩,⟨(R u96 (R u91 Z1603 91) 96),Z2865,Z5966,(R Z7459 u123 123)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1974 u70 70),Z3491,Z6570⟩,⟨(R Z560 u73 73),(R u48 Z2260 48),Z3881,(R Z6996 u70 70)⟩,⟨(R Z1040 u92 92),(R u122 (R u113 Z2556 113) 122),(R Z5146 u93 93),Z7299⟩,⟨(R Z1734 u33 33),(R u57 Z3002 57),(R Z6050 u70 70),(R Z7492 u82 82)⟩⟩,⟨⟨Z160,Z2025,Z3620,(R Z6777 u123 123)⟩,⟨(R (R Z670 u73 73) u93 93),Z2343,Z4763,(R Z7082 u82 82)⟩,⟨Z1181,Z2670,Z5230,Z7377⟩,⟨Z1796,(R u125 Z3252 125),Z6138,(R Z7540 u82 82)⟩⟩,⟨⟨Z263,Z2083,Z3680,(R (R Z6910 u70 70) u74 74)⟩,⟨Z773,(R u48 Z2405 48),(R Z4926 u93 93),(R Z7105 u123 123)⟩,⟨(R u91 (R u89 Z1397 89) 91),(R Z2785 u117 117),Z5304,Z7415⟩,⟨Z1848,Z3326,(R Z6238 u82 82),Z7598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7754,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1920 u117 117),Z3417,Z6334⟩,⟨Z377,Z2189,Z3831,(R (R Z6954 u70 70) u82 82)⟩,⟨(R u91 Z967 91),(R u112 Z2480 112),Z5078,(R (R Z7207 u74 74) u82 82)⟩,⟨(R u96 Z1607 96),Z2891,Z5990,Z7464⟩⟩,⟨⟨(R u65 Z117 65),Z1989,Z3500,Z6602⟩,⟨Z591,(R u112 Z2274 112),Z4172,(R Z7017 u70 70)⟩,⟨(R (R (R u85 (R Z1093 u81 81) 85) u93 93) u117 117),(R u113 Z2613 113),Z5167,(R Z7312 u82 82)⟩,⟨Z1749,(R (R Z3103 u92 92) u123 123),(R Z6074 u70 70),(R Z7522 u82 82)⟩⟩,⟨⟨Z188,Z2029,Z3639,(R Z6798 u82 82)⟩,⟨Z679,(R u48 Z2361 48),Z4779,(R Z7088 u82 82)⟩,⟨(R u85 Z1190 85),Z2679,(R Z5261 u93 93),(R Z7393 u123 123)⟩,⟨Z1811,(R u48 (R u32 Z3283 32) 48),(R Z6162 u123 123),(R Z7548 u82 82)⟩⟩,⟨⟨(R Z270 u5 5),Z2110,Z3758,(R Z6925 u70 70)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2428 112),Z5025,Z7139⟩,⟨(R u32 Z1430 32),Z2818,(R Z5459 u93 93),(R Z7421 u123 123)⟩,⟨Z1857,Z3335,Z6262,Z7607⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7799,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1930,Z3434,(R Z6366 u82 82)⟩,⟨Z472,Z2209,Z3863,(R Z6963 u70 70)⟩,⟨Z992,(R u113 Z2506 113),Z5107,(R Z7219 u74 74)⟩,⟨(R u96 Z1646 96),(R u122 (R u90 Z2985 90) 122),Z6006,Z7470⟩⟩,⟨⟨(R u65 Z127 65),Z2002,Z3542,(R (R Z6714 u70 70) u74 74)⟩,⟨Z622,Z2310,Z4733,(R Z7040 u74 74)⟩,⟨(R u85 Z1125 85),Z2628,Z5185,(R (R Z7318 u82 82) u123 123)⟩,⟨Z1761,(R u125 (R (R (R Z3156 u93 93) u117 117) u121 121) 125),(R (R Z6094 u70 70) u123 123),(R Z7527 u82 82)⟩⟩,⟨⟨Z193,(R u112 Z2058 112),Z3647,(R Z6867 u123 123)⟩,⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R u112 Z2376 112),(R Z4854 u93 93),(R (R Z7093 u82 82) u123 123)⟩,⟨(R u32 Z1218 32),(R (R Z2757 u50 50) u53 53),(R Z5265 u93 93),(R Z7403 u82 82)⟩,⟨Z1818,(R u112 (R u96 Z3309 96) 112),(R Z6194 u74 74),(R (R Z7559 u82 82) u123 123)⟩⟩,⟨⟨Z309,(R (R Z2135 u73 73) u121 121),Z3762,(R Z6936 u70 70)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2432 112),(R Z5062 u93 93),(R Z7150 u123 123)⟩,⟨(R u32 Z1523 32),Z2830,(R Z5743 u93 93),Z7447⟩,⟨Z1866,Z3355,Z6274,Z7613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7813 u123 123),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1956,Z3456,Z6422⟩,⟨(R (R (R Z538 u3 3) u9 9) u27 27),(R Z2236 u123 123),Z3874,(R (R Z6969 u70 70) u123 123)⟩,⟨Z1021,(R u122 (R u113 Z2550 113) 122),(R Z5141 u93 93),(R (R Z7255 u74 74) u123 123)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u122 (R u90 Z2991 90) 122),(R Z6038 u70 70),(R Z7477 u123 123)⟩⟩,⟨⟨Z141,Z2016,Z3616,Z6735⟩,⟨(R (R Z665 u73 73) u93 93),(R u125 Z2338 125),Z4752,Z7069⟩,⟨Z1173,(R (R Z2651 u50 50) u51 51),Z5203,(R Z7360 u123 123)⟩,⟨(R (R Z1787 u3 3) u33 33),(R u125 (R u122 Z3189 122) 125),(R Z6114 u82 82),(R Z7534 u82 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2070 112),Z3663,(R Z6896 u70 70)⟩,⟨Z738,(R u112 Z2389 112),Z4905,Z7100⟩,⟨(R u96 Z1235 96),Z2780,Z5271,(R Z7407 u82 82)⟩,⟨Z1834,Z3320,(R Z6210 u74 74),Z7590⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z2164,Z3800,(R Z6940 u70 70)⟩,⟨(R (R (R Z905 u17 17) u26 26) u50 50),(R u48 Z2458 48),Z5066,(R Z7168 u123 123)⟩,⟨(R u32 Z1575 32),(R Z2834 u117 117),Z5883,Z7453⟩,⟨(R (R Z1892 u33 33) u53 53),Z3380,Z6298,(R Z7625 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7741,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1899,Z3397,Z6324⟩,⟨Z351,(R u122 Z2176 122),Z3823,(R (R Z6950 u70 70) u82 82)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2476 112),Z5071,(R (R Z7202 u74 74) u82 82)⟩,⟨(R u96 (R u91 Z1604 91) 96),Z2869,Z5970,Z7461⟩⟩,⟨⟨(R u65 Z65 65),(R Z1975 u70 70),Z3495,Z6574⟩,⟨Z567,(R u48 Z2261 48),Z3886,(R (R Z6999 u70 70) u123 123)⟩,⟨(R (R Z1041 u82 82) u92 92),(R u113 Z2602 113),(R Z5147 u93 93),Z7300⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z3075 u58 58),(R Z6062 u70 70),(R Z7493 u82 82)⟩⟩,⟨⟨Z161,Z2026,Z3632,(R Z6779 u82 82)⟩,⟨Z676,(R u48 Z2349 48),(R Z4773 u93 93),(R Z7085 u82 82)⟩,⟨(R u85 Z1186 85),Z2671,(R Z5258 u93 93),Z7378⟩,⟨Z1797,(R Z3262 u123 123),Z6142,(R Z7542 u82 82)⟩⟩,⟨⟨Z267,(R u57 Z2086 57),Z3703,(R (R Z6912 u70 70) u74 74)⟩,⟨Z774,(R u48 Z2408 48),Z4932,Z7130⟩,⟨(R u91 (R u89 Z1398 89) 91),Z2787,Z5305,Z7416⟩,⟨Z1851,Z3327,Z6242,(R Z7603 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z7764 u123 123),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R Z1922 u117 117),Z3424,(R Z6342 u123 123)⟩,⟨Z378,Z2203,Z3854,(R (R Z6955 u70 70) u82 82)⟩,⟨(R u91 Z980 91),(R u112 Z2483 112),Z5083,(R (R Z7208 u74 74) u82 82)⟩,⟨(R u32 Z1629 32),Z2892,Z5994,(R Z7466 u123 123)⟩⟩,⟨⟨(R u65 Z118 65),Z1990,Z3505,Z6606⟩,⟨(R (R Z614 u74 74) u92 92),(R u112 Z2279 112),(R Z4212 u93 93),(R Z7022 u70 70)⟩,⟨(R (R (R u85 (R Z1094 u81 81) 85) u93 93) u117 117),(R u113 Z2614 113),Z5178,(R Z7313 u82 82)⟩,⟨Z1755,(R u125 (R (R Z3152 u117 117) u121 121) 125),(R Z6076 u70 70),(R Z7523 u82 82)⟩⟩,⟨⟨Z189,(R u48 Z2039 48),Z3641,(R (R Z6804 u82 82) u123 123)⟩,⟨Z680,(R u48 Z2363 48),Z4789,(R Z7089 u82 82)⟩,⟨Z1199,Z2680,(R Z5262 u93 93),(R Z7398 u82 82)⟩,⟨Z1814,(R u48 (R u32 Z3284 32) 48),(R Z6170 u74 74),(R (R Z7550 u82 82) u123 123)⟩⟩,⟨⟨(R Z272 u5 5),(R Z2130 u121 121),Z3759,(R Z6927 u70 70)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2429 112),Z5057,(R Z7143 u123 123)⟩,⟨(R u32 Z1432 32),Z2821,(R Z5537 u93 93),Z7444⟩,⟨Z1860,Z3337,Z6266,Z7608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7801 u123 123),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1931,Z3437,Z6410⟩,⟨(R (R Z484 u9 9) u26 26),Z2217,Z3864,(R Z6964 u70 70)⟩,⟨Z993,(R u113 Z2509 113),Z5110,(R Z7220 u74 74)⟩,⟨(R u96 Z1655 96),(R u122 (R u90 Z2988 90) 122),(R Z6022 u123 123),(R Z7472 u123 123)⟩⟩,⟨⟨(R u65 Z128 65),Z2006,Z3613,(R (R Z6717 u70 70) u82 82)⟩,⟨Z628,Z2313,Z4734,Z7061⟩,⟨(R (R (R Z1147 u70 70) u82 82) u94 94),Z2645,Z5186,Z7324⟩,⟨Z1762,(R u125 (R (R (R Z3157 u93 93) u117 117) u121 121) 125),(R Z6102 u74 74),(R (R Z7529 u82 82) u123 123)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u112 Z2061 112),Z3649,(R (R Z6887 u70 70) u82 82)⟩,⟨Z735,(R u112 Z2377 112),Z4860,Z7097⟩,⟨(R u32 Z1221 32),(R (R Z2759 u50 50) u53 53),(R Z5266 u93 93),(R Z7404 u82 82)⟩,⟨Z1821,(R u112 (R u96 Z3310 96) 112),(R Z6198 u74 74),(R (R Z7562 u82 82) u123 123)⟩⟩,⟨⟨Z310,Z2136,Z3763,(R Z6937 u70 70)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2433 112),Z5063,Z7154⟩,⟨(R u32 Z1533 32),Z2831,(R Z5744 u93 93),Z7448⟩,⟨Z1869,Z3357,Z6278,Z7614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7818,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1962,Z3460,(R Z6442 u123 123)⟩,⟨(R u91 Z555 91),(R Z2240 u123 123),Z3875,(R Z6992 u70 70)⟩,⟨Z1025,(R u113 Z2551 113),(R Z5143 u93 93),(R (R Z7263 u74 74) u123 123)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R u122 (R u90 Z2992 90) 122),(R Z6042 u70 70),Z7479⟩⟩,⟨⟨Z152,Z2017,Z3617,(R Z6746 u123 123)⟩,⟨(R Z666 u73 73),Z2339,Z4754,Z7074⟩,⟨(R u85 Z1175 85),(R (R Z2652 u50 50) u51 51),(R Z5211 u93 93),(R Z7368 u123 123)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R u125 (R u122 Z3190 122) 125),Z6118,(R Z7535 u82 82)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u112 Z2071 112),Z3665,(R (R (R Z6903 u70 70) u74 74) u82 82)⟩,⟨Z739,(R u48 Z2402 48),(R Z4910 u93 93),Z7101⟩,⟨(R u96 Z1238 96),(R Z2781 u117 117),Z5287,(R (R Z7409 u82 82) u123 123)⟩,⟨Z1845,Z3321,(R Z6218 u74 74),Z7593⟩⟩,⟨⟨Z347,(R u122 Z2165 122),Z3810,(R Z6941 u70 70)⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 Z2471 48),Z5067,(R (R Z7188 u74 74) u82 82)⟩,⟨(R u32 Z1576 32),(R Z2836 u117 117),(R Z5954 u70 70),Z7454⟩,⟨(R (R Z1893 u5 5) u33 33),Z3384,Z6310,Z7733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7746 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1906,Z3399,Z6326⟩,⟨Z353,(R u122 Z2179 122),Z3829,(R (R Z6951 u70 70) u82 82)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u27 27) u51 51),(R u112 Z2477 112),Z5072,(R (R Z7205 u74 74) u82 82)⟩,⟨(R u96 (R u91 Z1605 91) 96),Z2887,(R Z5974 u82 82),Z7462⟩⟩,⟨⟨(R u65 Z115 65),(R Z1976 u70 70),Z3496,Z6586⟩,⟨Z588,(R u112 Z2269 112),Z4124,(R Z7002 u70 70)⟩,⟨(R (R (R u85 (R Z1090 u81 81) 85) u93 93) u117 117),(R u113 Z2604 113),Z5152,(R Z7310 u82 82)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z3078 u58 58),(R Z6066 u70 70),(R Z7494 u82 82)⟩⟩,⟨⟨(R Z164 u3 3),Z2027,Z3633,Z6785⟩,⟨Z677,(R u48 Z2351 48),Z4774,(R Z7086 u82 82)⟩,⟨(R u85 Z1187 85),Z2672,(R Z5259 u93 93),Z7379⟩,⟨Z1799,(R u48 (R u32 Z3274 32) 48),Z6146,(R (R Z7544 u82 82) u123 123)⟩⟩,⟨⟨(R Z268 u5 5),(R u57 Z2095 57),Z3715,(R (R (R Z6915 u70 70) u74 74) u123 123)⟩,⟨Z775,(R u48 Z2410 48),Z4971,(R Z7135 u123 123)⟩,⟨(R u91 (R u89 Z1400 89) 91),Z2795,Z5306,Z7417⟩,⟨Z1854,Z3328,Z6254,Z7605⟩⟩⟩,⟨⟨⟨⟨Z35,Z7770,Z35,Z35⟩,(R Z1923 u117 117),Z3427,(R Z6350 u82 82)⟩,⟨Z379,Z2204,Z3860,(R (R (R Z6957 u70 70) u82 82) u123 123)⟩,⟨(R Z985 u81 81),(R u112 Z2485 112),Z5097,(R (R (R Z7213 u74 74) u82 82) u123 123)⟩,⟨(R u32 Z1642 32),(R u57 (R u49 Z2907 49) 57),Z5998,Z7468⟩⟩,⟨⟨(R u65 Z125 65),Z1993,Z3506,(R Z6622 u123 123)⟩,⟨Z618,Z2295,Z4236,(R (R Z7029 u70 70) u123 123)⟩,⟨Z1095,(R u113 Z2617 113),Z5183,(R Z7314 u82 82)⟩,⟨Z1759,(R u125 (R (R (R Z3153 u93 93) u117 117) u121 121) 125),(R Z6078 u70 70),(R Z7524 u82 82)⟩⟩,⟨⟨Z190,(R u48 Z2048 48),Z3642,Z6811⟩,⟨Z697,(R u48 Z2364 48),Z4816,(R Z7090 u82 82)⟩,⟨(R u32 Z1209 32),Z2748,(R Z5263 u93 93),(R Z7401 u82 82)⟩,⟨Z1815,(R u112 (R u96 Z3300 96) 112),(R (R Z6178 u74 74) u82 82),(R Z7552 u82 82)⟩⟩,⟨⟨Z300,(R (R Z2133 u73 73) u121 121),Z3760,(R (R Z6932 u70 70) u82 82)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2430 112),Z5058,Z7145⟩,⟨(R u32 Z1521 32),Z2822,Z5543,Z7445⟩,⟨Z1863,Z3339,Z6270,(R Z7610 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7803,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1934,Z3439,Z6414⟩,⟨Z512,Z2226,Z3866,(R Z6966 u70 70)⟩,⟨Z999,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z5138 u93 93),(R Z7223 u74 74)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u122 Z2989 122),(R Z6030 u70 70),Z7474⟩⟩,⟨⟨(R u65 Z129 65),Z2009,Z3614,(R Z6726 u70 70)⟩,⟨Z634,(R u125 Z2327 125),(R Z4740 u93 93),(R Z7066 u123 123)⟩,⟨Z1148,Z2646,(R Z5197 u93 93),Z7355⟩,⟨Z1763,Z3158,Z6106,(R Z7531 u82 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2064 112),Z3651,(R Z6888 u70 70)⟩,⟨Z736,(R u112 Z2385 112),Z4862,Z7098⟩,⟨(R u96 Z1229 96),Z2771,(R Z5267 u93 93),(R Z7405 u82 82)⟩,⟨Z1822,Z3317,(R Z6202 u74 74),Z7588⟩⟩,⟨⟨Z320,Z2145,Z3764,(R Z6938 u70 70)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2434 112),Z5064,(R Z7156 u123 123)⟩,⟨(R u32 Z1535 32),Z2832,(R Z5745 u93 93),Z7449⟩,⟨Z1870,Z3372,(R Z6286 u123 123),(R Z7621 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7821 u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1972 u70 70),Z3488,Z6534⟩,⟨(R u91 Z557 91),(R u48 Z2249 48),Z3878,(R Z6993 u70 70)⟩,⟨(R (R Z1036 u82 82) u92 92),(R u122 (R u113 Z2553 113) 122),(R Z5144 u93 93),(R Z7278 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R u122 (R Z2993 u121 121) 122),(R (R Z6046 u70 70) u82 82),(R Z7484 u123 123)⟩⟩,⟨⟨Z158,Z2020,Z3618,(R (R Z6750 u74 74) u82 82)⟩,⟨(R (R Z667 u73 73) u93 93),(R u125 Z2340 125),(R Z4757 u93 93),Z7076⟩,⟨(R u85 Z1178 85),Z2660,Z5217,Z7370⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z3235 u61 61),Z6130,(R (R Z7537 u82 82) u123 123)⟩⟩,⟨⟨Z261,(R u112 Z2073 112),Z3668,(R (R Z6904 u70 70) u74 74)⟩,⟨Z740,(R u48 Z2403 48),Z4911,Z7102⟩,⟨(R u96 Z1242 96),(R Z2782 u117 117),Z5293,Z7413⟩,⟨Z1846,Z3323,(R (R Z6226 u74 74) u123 123),(R Z7595 u123 123)⟩⟩,⟨⟨Z348,Z2167,Z3813,(R Z6942 u70 70)⟩,⟨(R (R (R Z907 u17 17) u26 26) u50 50),(R u112 Z2472 112),Z5068,(R Z7194 u74 74)⟩,⟨(R u32 Z1580 32),Z2841,Z5958,Z7455⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z3385,Z6314,Z7734⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14089 ok14089)
