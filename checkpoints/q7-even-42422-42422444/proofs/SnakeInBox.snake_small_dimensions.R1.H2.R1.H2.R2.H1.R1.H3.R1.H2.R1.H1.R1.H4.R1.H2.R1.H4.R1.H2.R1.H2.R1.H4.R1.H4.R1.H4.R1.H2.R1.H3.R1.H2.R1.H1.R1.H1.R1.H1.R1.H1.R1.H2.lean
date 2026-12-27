import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s13827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098989367538040874) (lf 57349) (lf 57349)) (lf 12416622745) (lf 136905708437688) (lf 963882481382768716)) (node (lf 1187857) (lf 1468216364308684806) (lf 3309861) (lf 76968632811532)) (node (lf 12684861589) (lf 64327135158293) (lf 3424633) (lf 909808493555695636)) (node (lf 130854635823246) (lf 958501) (lf 927833893154439208) (lf 129749620391972))) (node (node (node (lf 4630683653) (lf 1107994367903711300) (lf 4630683653) (lf 4630683653)) (lf 8389107771) (lf 14020102025499227619436) (lf 1135026963804553306)) (node (lf 1220629) (lf 50033081294923) (lf 3359031) (lf 76970377756684)) (node (lf 2751766533) (lf 118211594469526) (lf 810737552788455440) (lf 82466727821334)) (node (lf 11879653521) (lf 7315497005) (lf 981879287706239020) (lf 1071972167417741348))) (node (node (node (lf 110512261177481) (lf 945864780378947654) (lf 110512261177481) (lf 110512261177481)) (lf 4228341791) (lf 1056893) (lf 666607516205088776)) (node (lf 118209782161559) (lf 15906480269) (lf 3244363) (lf 78069889269774)) (node (lf 12349472937) (lf 2056411) (lf 734173611149213724) (lf 1107967979624923158)) (node (lf 64325255864357) (lf 111225898279995991998988336) (lf 954862087988478004) (lf 115454224187430))) (node (node (lf 112711552966797) (lf 1564849) (lf 3244303) (lf 1098953083654062088)) (node (lf 14698373279) (lf 5436465169) (lf 3539291) (lf 8781713106670514438158)) (node (lf 130304007577741) (lf 6376054863) (lf 963877533110681628) (lf 129749620178980)) (node (lf 93696104730989123407757334) (lf 136905641074869) (lf 918836589504331834) (lf 130849266532390)))) (node (node (node (node (lf 155655) (lf 1126029657402867754) (lf 155655) (lf 155655)) (lf 16711622809) (lf 69827377979483) (lf 1135019267223158860)) (node (lf 82209907429036952849055752) (lf 113263121064130) (lf 3326247) (lf 945832893064970252)) (node (lf 10671546511) (lf 16443416787) (lf 3244411) (lf 1098959680723828756)) (node (lf 3288703017) (lf 66527500509225) (lf 1080971124227833896) (lf 137447141310500))) (node (node (node (lf 4764803079) (lf 1062960569982206020) (lf 4764803079) (lf 4764803079)) (lf 8389107757) (lf 139105067245805) (lf 1144052854756982908)) (node (lf 46732801155093) (lf 1053955576194228418) (lf 3473729) (lf 76972793823244)) (node (lf 10773132750418941878276) (lf 5973401673) (lf 954852740864573456) (lf 945838390623109142)) (node (lf 32439284424723) (lf 1135039063399415980) (lf 1144008874291871788) (lf 134148204068900))) (node (node (node (lf 109962438312073) (lf 1108000964973756498) (lf 109962438312073) (lf 109962438312073)) (lf 12819325103) (lf 3219847) (lf 74771354386440)) (node (lf 117659959279767) (lf 61028197556295) (lf 3457357) (lf 1062927584633061390)) (node (lf 1342097980676988938) (lf 2072795) (lf 783715955829489692) (lf 111055640772644)) (node (lf 134153036562613) (lf 132507124990128) (lf 1116991674574110772) (lf 108856349327398))) (node (node (lf 112161730035853) (lf 104466222612656) (lf 3211543) (lf 7453376393276635529224)) (node (lf 14631256222) (lf 5436416017) (lf 3473761) (lf 81368424153108)) (node (lf 129754184654988) (lf 1925315) (lf 1116982328255512604) (lf 4563812388)) (node (lf 135252279746710) (lf 2023543) (lf 1135009371618508858) (lf 129749620244522)))) (node (node (node (node (lf 872488965) (lf 135247849619506) (lf 872488965) (lf 872488965)) (lf 67624193450027) (lf 1702429936633724986) (lf 1135020368882270286)) (node (lf 96766755192972) (lf 57729259987013) (lf 3309867) (lf 1125976880844144652)) (node (lf 270367) (lf 65426781003847) (lf 3416479) (lf 81370840334356)) (node (lf 7583703057) (lf 16040943819) (lf 810742501865848876) (lf 945866977925742628))) (node (node (node (lf 4764917767) (lf 129749620686916) (lf 4764917767) (lf 4764917767)) (lf 12685107357) (lf 16980549821) (lf 134149076582436)) (node (lf 98966516727957) (lf 59928551710789) (lf 3342661) (lf 8707809035685718540300)) (node (lf 1324087980348203014) (lf 1794139) (lf 734172511369134104) (lf 1098960780235407382)) (node (lf 1378133375436873746) (lf 1648379043718479918) (lf 927848737299611694) (lf 1099008059235991588))) (node (node (lf 2885804043) (lf 12819292319) (lf 3318163) (lf 74773770305544)) (node (lf 84628054252200188107194376) (lf 131405532717199) (lf 3227987) (lf 78072305205262)) (node (lf 26941055131685) (lf 1745053) (lf 837759151358033948) (lf 134148203528228)) (node (lf 31339772796967) (lf 16443662547) (lf 918834390481076278) (lf 129749620391974))) (node (node (lf 81605370723237347941498886) (lf 46734412161093) (lf 3375389) (lf 1071931485487693832)) (node (lf 10478020867438799912972) (lf 1522266157712302098) (lf 3309935) (lf 1062930883167944724)) (node (lf 25841409253391) (lf 133056612024482) (lf 810737553727979550) (lf 129749620244516)) (node (lf 3825639449) (lf 140204444672215) (lf 927851487487967304) (lf 111055641018410)))) (node (node (node (node (lf 1409392645) (lf 134148204068914) (lf 1409392645) (lf 1409392645)) (lf 16845889723) (lf 9372081034555501134010) (lf 1135023665269669972)) (node (lf 5570207763) (lf 99135754527527676485861384) (lf 3227955) (lf 909804095509184524)) (node (lf 29140078370853) (lf 103367511432038939215052822) (lf 3539325) (lf 8707809040083765051412)) (node (lf 16174686383) (lf 68727060930637) (lf 918841537910636588) (lf 1098989367538040868))) (node (node (node (lf 40134926082057) (lf 1099008059235991620) (lf 40134926082057) (lf 40134926082057)) (lf 16980091061) (lf 140204578824383) (lf 630578721601978376)) (node (lf 84022336846697872777953286) (lf 12249124497688531386380) (lf 3293511) (lf 9002677718788222386190)) (node (lf 57727112241189) (lf 1558312547588464714) (lf 918823944382414872) (lf 82467935895574)) (node (lf 33538661834773) (lf 1144046262788374702) (lf 819754099167117364) (lf 1126030756914511908))) (node (node (lf 24740957921293) (lf 17114325151) (lf 3482023) (lf 1062924286098194440)) (node (lf 101165338640532) (lf 130855776895118) (lf 3424597) (lf 1098956382189010958)) (node (lf 59926403964941) (lf 1135026967093543068) (lf 927831143905607708) (lf 108856349114404)) (node (lf 65424633258023) (lf 68727597867093) (lf 981884785264377910) (lf 1062960569982205990))) (node (node (lf 95668115996815) (lf 5704818693) (lf 3522845) (lf 666609715228344332)) (node (lf 1286285) (lf 1744981) (lf 3482023) (lf 945837291111497748)) (node (lf 131404458745999) (lf 860197) (lf 783718705078321192) (lf 108856349327396)) (node (lf 12416639145) (lf 1117028513516011702) (lf 1135017068199903304) (lf 134148203773994))))) (node (node (node (node (node (lf 90117) (lf 1062964968028782634) (lf 90117) (lf 90117)) (lf 16711622837) (lf 16712122552) (lf 981896879892283468)) (node (lf 9346855575561) (lf 1468220762355195910) (lf 3211559) (lf 76969169682444)) (node (lf 1302559) (lf 64327135043605) (lf 3449251) (lf 945837291111530516)) (node (lf 1450033) (lf 565285) (lf 927848736896958504) (lf 130849266237476))) (node (node (node (lf 4630814725) (lf 1126008766681628740) (lf 4630814725) (lf 4630814725)) (lf 4094074909) (lf 14020102025499227619388) (lf 1135039058432458864)) (node (lf 46731190509587) (lf 1486230763086635018) (lf 3391803) (lf 909804095509250060)) (node (lf 3557138469) (lf 135254360342678) (lf 837759150552727568) (lf 82467935780886)) (node (lf 16174686377) (lf 68726792233005) (lf 1080958479508570156) (lf 1098993765584617508))) (node (node (node (lf 110512261243017) (lf 9224480031222948347974) (lf 110512261243017) (lf 110512261243017)) (lf 4228309039) (lf 1056889) (lf 675614713312362504)) (node (lf 100066162573463) (lf 129756131049612) (lf 3293515) (lf 909805195020763150)) (node (lf 11812544648) (lf 16846119115) (lf 756694358065217564) (lf 2818883620)) (node (lf 64324987297813) (lf 111225898279995991730552880) (lf 963869287243235380) (lf 4563812390))) (node (node (lf 94568470151309) (lf 1548473) (lf 3293455) (lf 1062924286098292744)) (node (lf 12483543196) (lf 5436448841) (lf 3318163) (lf 81366410887188)) (node (lf 130304812884109) (lf 6376054815) (lf 981874339434151964) (lf 130849266024484)) (node (lf 135802505322647) (lf 1135043461982863572) (lf 954865386523361338) (lf 4563812394)))) (node (node (node (node (lf 155659) (lf 1126034055449444394) (lf 155659) (lf 155659)) (lf 1531963) (lf 69827377979451) (lf 1144026466477916236)) (node (lf 79724190736521) (lf 117661167575234) (lf 3195179) (lf 76972793561100)) (node (lf 12819095703) (lf 14295916693) (lf 3342715) (lf 1125981278890704916)) (node (lf 3288702993) (lf 16040960235) (lf 1134999476013858856) (lf 945864778902454308))) (node (node (node (lf 2617368583) (lf 115455700910148) (lf 2617368583) (lf 2617368583)) (lf 8389107741) (lf 16980599029) (lf 4563697697)) (node (lf 29139004465157) (lf 1053962173263995074) (lf 3506497) (lf 1062926485121695756)) (node (lf 30239724216359) (lf 5973385289) (lf 963877532305375248) (lf 82470351699990)) (node (lf 11289668611578937106450) (lf 1135037413930401964) (lf 810743601377476654) (lf 135247849914404))) (node (node (node (lf 1006739467) (lf 9003074072938827055186) (lf 1006739467) (lf 1006739467)) (lf 12819325087) (lf 3227907) (lf 891787497707962376)) (node (lf 1253401) (lf 43435743043599) (lf 3359055) (lf 1071934784022020110)) (node (lf 1342104577746755594) (lf 1794205) (lf 878297595318222876) (lf 6979633188)) (node (lf 134152768102548) (lf 16175186096) (lf 1135006073083625524) (lf 111055641018406))) (node (node (lf 1171471) (lf 1630403) (lf 3277079) (lf 8707773004689676255240)) (node (lf 1286173) (lf 7583965201) (lf 3514795) (lf 909808493555646484)) (node (lf 129754989961356) (lf 1925283) (lf 1134996726765027356) (lf 111055640870948)) (node (lf 135252682399894) (lf 66528440148023) (lf 1144016570873266234) (lf 134148203626538)))) (node (node (node (node (lf 1409359877) (lf 1107994367903711282) (lf 1409359877) (lf 1409359877)) (lf 67623924949035) (lf 140204713140411) (lf 981901277938794580)) (node (lf 96766755192968) (lf 40136939708425) (lf 3326251) (lf 1062926485121449996)) (node (lf 270365) (lf 47834326425623) (lf 3441021) (lf 1062930883168206868)) (node (lf 11879702701) (lf 1941613) (lf 837764099630121004) (lf 111057654333476))) (node (node (node (lf 4765048839) (lf 130849266532420) (lf 4765048839) (lf 4765048839)) (lf 16980091067) (lf 1139548161054703804) (lf 130850541649970)) (node (lf 116558702772373) (lf 42336231399437) (lf 3211591) (lf 9003074034455920082956)) (node (lf 26940786663461) (lf 52232909905995) (lf 810737553325326360) (lf 1107967979624366102)) (node (lf 1482805) (lf 140203907735759) (lf 963877534318641198) (lf 1108015258624950308))) (node (node (lf 5033287691) (lf 17114325175) (lf 3326211) (lf 1062924286098178056)) (node (lf 84122774184073) (lf 131405532684431) (lf 3277139) (lf 1062927584633077774)) (node (lf 26941055131661) (lf 2072781) (lf 900809546141335580) (lf 137447141064740)) (node (lf 34638307680295) (lf 16846348531) (lf 954863187500105782) (lf 134148203773990))) (node (node (lf 81605370723245044522893318) (lf 5167980613) (lf 3391773) (lf 8707502790911056789516)) (node (lf 10537312397) (lf 1522266157846519826) (lf 3342703) (lf 1098959680723779604)) (node (lf 61026049810471) (lf 893033) (lf 918823944785068062) (lf 130849266090020)) (node (lf 8120639541) (lf 140204444672183) (lf 954873085252239432) (lf 115454224400426)))) (node (node (node (node (lf 2483134469) (lf 1099008059235991602) (lf 2483134469) (lf 2483134469)) (lf 137451705696443) (lf 9298289549712696230074) (lf 1135024764781297750)) (node (lf 3422740499) (lf 1646790) (lf 3277107) (lf 1062926485121482764)) (node (lf 24741763391493) (lf 135804116164759) (lf 3383707) (lf 1098959680724336660)) (node (lf 11879686313) (lf 68727060930605) (lf 927836092177694764) (lf 1107996566926999588))) (node (node (node (lf 79791760605869319544422404) (lf 1126029657402867780) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12684992669) (lf 140204310388927) (lf 639585916293333000)) (node (lf 84023517438318590189256710) (lf 12249124497688531337228) (lf 3342663) (lf 78067876003854)) (node (lf 57727112241161) (lf 1794259) (lf 954852741401444376) (lf 82470351814678)) (node (lf 29140480991253) (lf 1080995317913600174) (lf 900818892459933748) (lf 3355787302))) (node (node (lf 42333143965709) (lf 96718788214909369626001440) (lf 3514795) (lf 1071931485487153160)) (node (lf 101165338640520) (lf 1071970524325265550) (lf 3359063) (lf 78072305451022)) (node (lf 59926672416805) (lf 6376087639) (lf 954852741669879836) (lf 111055640805412)) (node (lf 65424633258007) (lf 68727597867061) (lf 1080971125167358006) (lf 1062964968028782630))) (node (node (lf 113260302041231) (lf 11953868503918762827780) (lf 3359007) (lf 8707529812508821061644)) (node (lf 1548445) (lf 48933972369477) (lf 3211639) (lf 1098959680723795988)) (node (lf 104465417232526) (lf 892997) (lf 810740302842593320) (lf 111055641018404)) (node (lf 12416639129) (lf 1144050111280234678) (lf 1135017070347386952) (lf 108858631045162))))) (node (node (node (node (node (lf 155653) (lf 1098993765584617514) (lf 155653) (lf 155653)) (lf 12416524441) (lf 16712106168) (lf 1080976071694614604)) (node (lf 82208726765350394861289480) (lf 1468220762757849094) (lf 3227943) (lf 76970377641996)) (node (lf 10551960982613844549654) (lf 12544308436063486623764) (lf 3506553) (lf 81370840121364)) (node (lf 3288719405) (lf 66528037642281) (lf 954855490918711336) (lf 134148203773988))) (node (node (node (lf 1006706695) (lf 945866977925742660) (lf 1006706695) (lf 1006706695)) (lf 8389107765) (lf 14020102025499227553852) (lf 1135039060579942512)) (node (lf 29139004497941) (lf 1486237360156401674) (lf 3350935) (lf 1062926485121548300)) (node (lf 3020201989) (lf 1108003719927611542) (lf 900827137522073616) (lf 891795194289356822)) (node (lf 16174686353) (lf 132507057627309) (lf 1135001675037114412) (lf 129749620686884))) (node (node (node (lf 92369178460297) (lf 9003074068540780544074) (lf 92369178460297) (lf 92369178460297)) (lf 8523341855) (lf 1056881) (lf 74769609555976)) (node (lf 117658348617879) (lf 1695823) (lf 3342667) (lf 945833992576598030)) (node (lf 12349415560) (lf 1794261) (lf 774708756574732316) (lf 3355754532)) (node (lf 134702591025301) (lf 111225898279994892218925104) (lf 981883685752750132) (lf 129749620244518))) (node (node (lf 112160656195725) (lf 1548465) (lf 3408145) (lf 74773770567688)) (node (lf 14631026844) (lf 7583965261) (lf 3408225) (lf 81366679322644)) (node (lf 103365905588364) (lf 8523603999) (lf 981891931620196380) (lf 134148203560996)) (node (lf 104465954168982) (lf 1135043461982863540) (lf 1080966176089964602) (lf 111055640870954)))) (node (node (node (node (lf 1161938600137375748) (lf 6979878962) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 34638576115755) (lf 68727731871803) (lf 1080977173353726030)) (node (lf 97316511015053) (lf 117661570228418) (lf 3244331) (lf 1062926485121433612)) (node (lf 12819095695) (lf 16443416725) (lf 3375485) (lf 1062930883168059412)) (node (lf 7583703085) (lf 16846266603) (lf 1135014319756378152) (lf 108858631045156))) (node (node (node (lf 4764852231) (lf 1062964968028782660) (lf 4764852231) (lf 4764852231)) (lf 12685107381) (lf 16980599021) (lf 8657600548)) (node (lf 46732801187861) (lf 1679437) (lf 3522881) (lf 1125976880844406796)) (node (lf 1324083581899038726) (lf 8120901717) (lf 1134996725959720976) (lf 1062931982679572502)) (node (lf 1378131176279400466) (lf 1957999) (lf 900827139535339566) (lf 137447141605412))) (node (node (node (lf 2885787659) (lf 9076861049233799479378) (lf 2885787659) (lf 2885787659)) (lf 17114325179) (lf 3260675) (lf 909801896485879816)) (node (lf 84628054252200188107210772) (lf 61028197523471) (lf 3539279) (lf 78068144455694)) (node (lf 1342104577880973322) (lf 1745101) (lf 810737553593761820) (lf 129749620146212)) (node (lf 134153036538004) (lf 16175169712) (lf 1144013272338382900) (lf 115454224400422))) (node (node (lf 25840603766799) (lf 1663171) (lf 3424537) (lf 8707809033486695284744)) (node (lf 1279055281669775380) (lf 50033618231379) (lf 3539297) (lf 945837291111481364)) (node (lf 1433647) (lf 1990851) (lf 1135014318951071772) (lf 115454224252964)) (node (lf 1515577) (lf 69826975031351) (lf 918844286085726280) (lf 137447141163050)))) (node (node (node (node (lf 2483101701) (lf 111057654333490) (lf 2483101701) (lf 2483101701)) (lf 11585104751533025091634) (lf 140204578660539) (lf 1080980469741125716)) (node (lf 96766755176584) (lf 57729259986953) (lf 3457325) (lf 76969169731596)) (node (lf 270361) (lf 65426781003799) (lf 3473789) (lf 1125981278890917908)) (node (lf 11879702697) (lf 7584194637) (lf 900814494413422636) (lf 1062960569982205988))) (node (node (node (lf 1122313) (lf 134148204068932) (lf 1122313) (lf 1122313)) (lf 12685058221) (lf 2089087) (lf 630578717038575624)) (node (lf 116560313417877) (lf 59928551710733) (lf 3227975) (lf 9224434963340837355532)) (node (lf 31338833174565) (lf 67626072694859) (lf 837759151089598488) (lf 1125982378402283542)) (node (lf 31339638579221) (lf 140203907735727) (lf 1135002774548742190) (lf 1126029657402867748))) (node (node (lf 5033517067) (lf 12819226783) (lf 3350935) (lf 1071931485487136776)) (node (lf 101715094462613) (lf 130855776895174) (lf 3293523) (lf 1125977980355788814)) (node (lf 24741897609229) (lf 1679517) (lf 900827138327379996) (lf 3355787300)) (node (lf 65425170161715) (lf 16577880275) (lf 963870386754863158) (lf 108858631045158))) (node (node (lf 113810124972175) (lf 5704851525) (lf 3473693) (lf 8781289767206029213708)) (node (lf 1286293) (lf 1089988771796639938) (lf 3408241) (lf 1125981278890655764)) (node (lf 61026049810447) (lf 958569) (lf 1134996726899245086) (lf 134148203626532)) (node (lf 8120639513) (lf 136905775308983) (lf 963880284506996808) (lf 6979878954)))) (node (node (node (node (lf 4630618117) (lf 1126029657402867762) (lf 4630618117) (lf 4630618117)) (lf 1548349) (lf 9372076526007534436538) (lf 1135024766928781398)) (node (lf 5570224147) (lf 1646728) (lf 3309875) (lf 1098955282677317644)) (node (lf 3020234789) (lf 135804116066455) (lf 734172510832263184) (lf 9003074038853966594068)) (node (lf 11879686289) (lf 62129722466349) (lf 954857689941966892) (lf 115455700910116))) (node (node (node (lf 92919001391241) (lf 7748542346939895201862) (lf 92919001391241) (lf 92919001391241)) (lf 16980091053) (lf 140204511772862) (lf 8707502788712033533960)) (node (lf 100615985504407) (lf 15906480331) (lf 3457353) (lf 78068144439310)) (node (lf 57727112224777) (lf 16846119115) (lf 981874339165716504) (lf 891795194289618966)) (node (lf 64324987412517) (lf 1144045712696787118) (lf 918833290969448500) (lf 4563746854))) (node (node (lf 42334217805837) (lf 1564861) (lf 3547567) (lf 74770146476040)) (node (lf 101165338624136) (lf 5436465229) (lf 3359067) (lf 1062927584633323534)) (node (lf 59926403915789) (lf 6376087631) (lf 954870333855924252) (lf 115454224187428)) (node (lf 65425170161703) (lf 8389566517) (lf 1135007172595253302) (lf 1098993765584617510))) (node (node (lf 113261375783055) (lf 1630279) (lf 3408159) (lf 675616912335618060)) (node (lf 103914386137229) (lf 64327135158341) (lf 3252619) (lf 81367216242708)) (node (lf 130854635831471) (lf 892965) (lf 837761900606865448) (lf 115454224400420)) (node (lf 16711622839) (lf 113643749955258445950812216) (lf 927853684363739212) (lf 1107994367903711274))))) (node (node (node (node (node (lf 90119) (lf 1099008059235991594) (lf 90119) (lf 90119)) (lf 16711622825) (lf 2056315) (lf 1117004868713644108)) (node (lf 82209907429036952849072136) (lf 118211393167559) (lf 3309863) (lf 909804095509135372)) (node (lf 10551960982613844549646) (lf 12544308436063486509076) (lf 3219847) (lf 1062930883167993876)) (node (lf 7583703087) (lf 62129453998121) (lf 981877088682983464) (lf 135247849619492))) (node (node (node (lf 2617319431) (lf 111057654333508) (lf 2617319431) (lf 2617319431)) (lf 4094009373) (lf 14020102025498824900668) (lf 1135043456478969976)) (node (lf 46731190542357) (lf 1486237360290619402) (lf 3408193) (lf 1098955282677383180)) (node (lf 3557072901) (lf 5973401685) (lf 918823943845543952) (lf 909809593067274262)) (node (lf 32439284441139) (lf 1135039063399416012) (lf 1135014320024813612) (lf 130849266532388))) (node (node (node (lf 109962438246537) (lf 9224434997425697816650) (lf 109962438246537) (lf 109962438246537)) (lf 12819325111) (lf 3195139) (lf 74770146426888)) (node (lf 117659959230615) (lf 44535523139655) (lf 3440973) (lf 78072305188878)) (node (lf 32438747504683) (lf 1794253) (lf 878296495806578716) (lf 4563714084)) (node (lf 103366442524820) (lf 132507192107185) (lf 1080962877555081268) (lf 134148203626534))) (node (node (lf 112161729937549) (lf 1515697) (lf 3457297) (lf 1125974681821151240)) (node (lf 14631256220) (lf 7583965257) (lf 3440993) (lf 81367216193556)) (node (lf 129754989985965) (lf 12987084340326780502048) (lf 1080953531236483100) (lf 137447141097508)) (node (lf 135252682408119) (lf 1135041812513849524) (lf 1116994973108994106) (lf 115454224252970)))) (node (node (node (node (lf 1589410) (lf 129749620391986) (lf 1589410) (lf 1589410)) (lf 67624193450035) (lf 1702428837122097210) (lf 1135020366734786638)) (node (lf 97316510998665) (lf 1646665) (lf 3260715) (lf 1098955282677268492)) (node (lf 104464276177038) (lf 1761367) (lf 3391869) (lf 1098959680723894292)) (node (lf 7583703081) (lf 16846282987) (lf 783720904101576748) (lf 1107994367903711268))) (node (node (node (lf 2617434119) (lf 1108000964973576260) (lf 2617434119) (lf 2617434119)) (lf 12685107373) (lf 16980549869) (lf 134148203511841)) (node (lf 117110136316053) (lf 44535388921925) (lf 3547567) (lf 8707773006888699510796)) (node (lf 1324087979945549830) (lf 8120901657) (lf 1135014318145765392) (lf 1071939182068531222)) (node (lf 1378133375302656018) (lf 62129856700463) (lf 918829992434565166) (lf 1071986461069115428))) (node (node (node (lf 5033271307) (lf 9224471044914414518380) (lf 5033271307) (lf 5033271307)) (lf 12819292335) (lf 3293443) (lf 945830694041714696)) (node (lf 84628054252200188107210760) (lf 100949364644900102929465358) (lf 3195219) (lf 78069889286158)) (node (lf 1417261) (lf 2072789) (lf 819744752848519196) (lf 130849265991716)) (node (lf 1499191) (lf 16846332147) (lf 837769597188259894) (lf 6979878950))) (node (node (lf 43433863553039) (lf 1728707) (lf 3490073) (lf 1062924286098735112)) (node (lf 1279055281669775372) (lf 1522263958689046546) (lf 3285391) (lf 81370840072212)) (node (lf 34637770743847) (lf 1990819) (lf 1144003926019784732) (lf 6979731492)) (node (lf 3825655849) (lf 1684412239320891446) (lf 918844288233209928) (lf 108856349327402)))) (node (node (node (node (lf 4630585349) (lf 1062960569982206002) (lf 4630585349) (lf 4630585349)) (lf 16845873339) (lf 9372081034555501134042) (lf 1117009266760155220)) (node (lf 3422724115) (lf 57729259970569) (lf 3195187) (lf 76970377691148)) (node (lf 270353) (lf 65426780905495) (lf 3506557) (lf 8707773011286746021908)) (node (lf 11879702673) (lf 7584194605) (lf 918828892922937388) (lf 1071967769371164708))) (node (node (node (lf 40134926016521) (lf 135247849914436) (lf 40134926016521) (lf 40134926016521)) (lf 12685058205) (lf 140204578889967) (lf 630578719186059272)) (node (lf 1237015) (lf 59928551661581) (lf 3260743) (lf 666610813532012558)) (node (lf 22542605918217) (lf 1558312547588464722) (lf 878304192119652376) (lf 1062931982679621654)) (node (lf 33538661834789) (lf 140203773255855) (lf 1135014320159031342) (lf 1099009158747635748))) (node (node (lf 1155085) (lf 17114325167) (lf 3449251) (lf 74773770321928)) (node (lf 101715094446217) (lf 113813011087502) (lf 3342675) (lf 1062927584633110542)) (node (lf 59926403964965) (lf 2072733) (lf 918823944650850332) (lf 4563746852)) (node (lf 30239992635415) (lf 2007157) (lf 963877534855512118) (lf 111057654333478))) (node (node (lf 113811198713999) (lf 4899512325) (lf 3490077) (lf 666609713080860684)) (node (lf 12684861581) (lf 1089990970819895490) (lf 3457393) (lf 81368424169492)) (node (lf 131403519221903) (lf 860229) (lf 774711505823563816) (lf 135247849472036)) (node (lf 12416639157) (lf 140204310192311) (lf 1080973874818842696) (lf 129749620391978)))) (node (node (node (node (lf 2483200005) (lf 108858631045188) (lf 2483200005) (lf 2483200005)) (lf 4094124077) (lf 68727732084845) (lf 1117012565295038554)) (node (lf 5570453523) (lf 1663051) (lf 3326259) (lf 1125976880844193804)) (node (lf 3557105701) (lf 135254360342726) (lf 774708755769425936) (lf 82466190950422)) (node (lf 16174686381) (lf 8389501005) (lf 963877534184423468) (lf 1062964968028782628))) (node (node (node (lf 110511187435657) (lf 9076707920249398837318) (lf 110511187435657) (lf 110511187435657)) (lf 1564735) (lf 140204243271870) (lf 666607514057605128)) (node (lf 118208171548823) (lf 13758980237) (lf 3195211) (lf 78068681310222)) (node (lf 101166882300040) (lf 1794251) (lf 1134996726496591896) (lf 945838392099880982)) (node (lf 64324987412501) (lf 111225898279995991999184944) (lf 927840490224205876) (lf 111055640805414))) (node (node (lf 112711552868493) (lf 1564857) (lf 3326217) (lf 891787497708011528)) (node (lf 12550660253) (lf 5436465225) (lf 3391835) (lf 8707809036785230168078)) (node (lf 90673421238059478307651596) (lf 6376087583) (lf 963859940924637212) (lf 6979665956)) (node (lf 65424633159703) (lf 68727329169461) (lf 900822190994817082) (lf 129749620686886))) (node (node (lf 113261375897743) (lf 1468220762757857351) (lf 3522847) (lf 8707538819708075819020)) (node (lf 10537312397) (lf 46734814781461) (lf 3408249) (lf 81368424202260)) (node (lf 130853696299150) (lf 958533) (lf 918826693899681832) (lf 6979878948)) (node (lf 12416622761) (lf 113643749955257345633878072) (lf 954875282128011340) (lf 1062960569982205994))))))
set_option maxRecDepth 524288 in
private def p13827 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbfc3c248f985fa0c0437448b780a222da47bc1d701710d9e194836106cd23d60ce809491e700cc00648f1846a071a039c073029912661c683cf0852106a1fbc49909a206bc17881b305f202d2122c1690b2d041e1b28245020d0e46115842282d7123c0d8416982d209940b542d184d609b41d982d483eb07d41fe425384a60fdc21f42a987220b4415448ef86260bba038c07109fa12d41404077832e01dc0484883866a220a351c33505e51a8635086a291db0cd445343d5833608bc134431b889e04ba17ac31b07aa0bd2202c207080923ae02e83a311d303bc275842491cf02f406c48e583e60f6c1fe48e384120372470c347069a0bda46fc06900ca067404941cd816a02cc10080da8397073413181ca91bb00b4140450988b211d2207c509091a052c1d1840e91b703cc03448d980a201c2231c0f3016901ce231807291af076424448d5827204b243ec05510f9234e287844691a30154151445f88be12ea467c04d029107f60fe84028087010c10280dc919b12cc140439585920e52465c87b029522ce137800e90d308d40c982688d430ad415886a08c7f0bf437d44f3862222e21d8c099004e22ca1d0c14f10d10e5e0d2807c872b01541cb839507420ec40a4845509e5123e436844c8027123c00b80130dd1123e32480210c7d07ae0a5848f035d07a60f5825f03d1232601086e6918f0cc41568862866f0d7c19b48c586160bda461c01f0ded1126164844910a5220e153888305e1230607c80e488c7118c24848bf89a60bba1cbc055072d0dce1b9877e88ff065c0be4397854611fc262839708aa052245ec175029109fe164827e917705c4015813090af215c0a448b980660a0a1f7c3ef071204ba45bc171029122d614a8282835b114424e81ac9167004c0064899821201e2442c217043209a2434c20b029513fe27f850f08451f7e01882828a230dcc288451b813e1da2288c37d06f61dfa146c30f058a0a32281c3cf0856106a27cc0d3016513c643482e689db03cc07344e9877a0cc427844e786fa0de43ef44e5878213dc255433782220cda066c11501991386089889888b7044c22d44a9822612a20c3c445030d1176220845c895f044c27044a583fe22121ffc44307fd03be08980ee81e3044c0784085822e02121fec44307f9022608b8088877f11141df40d1822a0342067c115019d108e2208422884f1104213442188821082212c44108490f0622283c088f312bc23c400d894a003224fc4a5093d117e252845e899313e4264449589f2125226cc50309b1137e28884de8947144425144dd8a3613721b3c4ed06cd12ae274836688a7139c1b3444789ca0d9a12dc4ab04b50036229800c85cf111c006410582220412083c111020d021e08b8086831f0b9c0c74467844a119a458c1ff110d0aa613682a885eb09bc17a428b84d60a2a144c26b05110bde13782f6855709b415545018362123c0a544ad84b60d9c28084ac915f096c25784ac893706c40a6848f891e126a456c10900f50b4e169828c80cf022c03348ab821203a2454c33105e1229e153888305e506061bb837906e61e020bfc17f04c2060242ec09f05dd138e016885c889b11340064485890a04c2231c4e308c5112e225800c8917216424548a5806612e442848a390d60a9a450c131089f00342278486891300cc244489f862600c4283488f82120322283c285096700342598507088d21a6283888e90c3042403f44f1858a0a9a244c48902611186430814a878b01cc006886908c1063e222818f070e0f1223fc3b10546130c2784187830e0f0222ec22b08490306060838b83f60362171c38b07790aee13882e305750cde082833708ba11fa44ec113044e0164078446788820f7c21340cd83ea0cbc1b384670199226e0b783c291331384275842688b708ac22d44eb8a2e11de275847681db044c05080ec912f044c076489583e6044c19780a5019911b6281846c8a0b03cc05944a18a361282237c50509d611ba449c0c101b5138611580f088cf11b428184e688b31164233445d88ba138222dc4270a2e116c23b80ec88f7146c23d48919122136227dc50709f521be19a886e89ef116427b44bd89f212f2287c5110a1d2246281851290df084c04f886e89df0bcc269c00d09a613bc226428d84d60a32447c4b30505129e253825a911b09ac007450188ba13b222bc4570a0111a6283846891170e341d54889833608d40b24887846a0722442c235033609a2247c4ef091d220e26084d0895308ac254448580e6121427ec4fd08c111262598449097e0a8a440c43707f512a6220825b01e2129c239c51108e50f0e22283c304b613dc27c84a88a1313f428444db8a36136a265c51b09952186430886290ff2194245446b89de11aa25cc4b9050121f615388610299124e02881710299115622a849290f71244228c00d089f1144227485b90b60a02244c489050a115425d44b98972138c243487985e621de14288758966141c26744c189fa130226ac4e309a921ce27784d290e305cc0a4486f85e606c426a84e3093921b6277849a90d70034260886989fa112a433c08b00f92196241812c90c7015415248618922130e27184c290bf0b2442ec2a7050a216e25f88598a0e12ca246c4fd0919215e09888558916120e283848290a70b241424851806604c2143c2870535) (ReplayFast.packedGroup 6 0x179a36ec11306de0dac221832f0dba18243108339822a101c20b80e506721ae430746dd895e11dc28b845d0443101c08ac21b01cd00e61b7836b0ac615ac2ab85310a8615a42208115065e042c01c8513084a08842a8821b01ca105c19c85590d7301d41d982d886730d7416e833880730cbc23680d1006a00e414e85528217101c206821b0aa103361a8834d073e05a408580cd0a890e7e032890d00d1042e1a2818d06a20d3c1b5831d02d203342d2822b021506361b788c5031a072a03bc0cd06a215141a6859700b6147c15783450b420dac1a783ab00d20e7c15982a10fa21fdc2cd80770b1e05c436e807501c90e7e1b5831d069e0d341d582af019a165c275838310510abe066834f069a165c1cf85a483130df43bd40cd86a20d340348345069e0dac18e818903960c2c05780cd055e05640ae876506fe1d5a157c2af070b0dec34242af82ae0a8e1c18696819b072c050836b075601a40d983850ac6155c29886070d5e1a4c35586b10d1a1a9434d8055055e008c04f8333066a0a8c06686b501ce15a410b82030391181e275815509ff1ffc15987f689d71e041598794870b072c050836b075601a411383850216017430184ff0f3e1e5419a84eb112d13fe0aa839d87061fda085c1b30d5e1a4c35586b10d1a1a9434d80ef00aa008c04f82a308ee19fc28b80e50216039c22e822d080e086a1c2c60900ba1a340eec3810d6506261a88345031208b407341d582aa20220c4c39d07c20c341eb836b069e0d341d58351038e07b40ff820103ee0e142b585690a8614c42a784410452109c0c481150a261464457845703ea07740ea87c4870b0c340e381ff073a23ec1f083d706d60d3c1a683ab06a201a41a282270f9a109c28b847701de0174301860709fe15fc1c286b88f9b182402e86f98d560e0c346439d861a23ec1b5834f069a0eac37c8609073a0f3431146f9869a0d3c18688fb06d60eac1d1839b0d730f3430244ff838e097c0f682010a720cbc27f8407081a086c2f045ef8ad60e8c2ab40c582120312118c0e50462086a20ec845037a1e521e9c3d3071e10722f6c42f07cd01ce015817100e5134e14984d28a6f17b42f783708a6b017c47a44df80a60b2c259c02d09662372227c033089e2402249c4df092513ee164885a825b04dc09644df90aa22ea223c3d30d7110ce219834903190ce6150844709be0ce21b4c36906aa0eaa24ac5350a6e003a11dc23b02c90f460ce8164809700ac025418d86120f420c3c1fb1125057e0c6849509ee057c0b9818689e705cc0964123824606ba1f7c4fb09062164019831103b20fbc279463f8c7e1f343e983010ded18fe3ee863f0df11f7618182ff0fb9257e10080c292bb069404843d187a20bda35cc38f0d71013e02782b305491ef607f83588e871ef43a1495b8436092c0724959817e0fc419147bd87061ef24abc0f301c9248e17e8922929702744a544e380a6138a0c8c4450321138622084e08033007400c49558116011a4a9c0f301c5254610081c8924b0ddc32848538852105a368c3770da11f561bb87d485f70abc17d42a3805e249213fc26d001d001e164827f10a609cc00382a2911710a4445494f84f209dc4a7472b87060ddc395494f80660bbc43a8282926f0f3c49b494d8706253a4a5c94d00620c4c4a588be929f0ddc3c64879866a0b2443c494d84f209dc269494b84ea24624a4c50f084d251e1c183770edd127e24f8410928b096421f493386ee24ca4a1c38312830ddc3d5493f86ee1eb249ec38312770ddc3a5493986ee1d7a494c4291252126249bc42907cd1f5e1bb87d684f70a8413d47a986ee1ea2363c3770d8d24d61bb879292670dec3d2493187061e420b5c02f03ae05aa497c055042605aa496c335042621f2495c055054d24360ce88ea895b014448642fb85f612b2366c05500a61b32494c417049a10fa450c02f03ae2282486c02b1219249e43d8492924b075c0d6492386061c0a275c4eb08b92436228890c9243022c032491f827604b2271c2cb09c52476109814c923713641824919806212cc3ef485b90b60a8a48bc0190d09245600e8914883b10dc20e401980360064374481b8386206a48ac0210ced137626e842489a71f7c43a84d292230bfc488491385fe0bf438e4709837a06ec38444dd8a1a137419c491185fa1c22025c04b08a1232601188c88dc7008c01086e2921f06ec383490d892222da022c08b0089242e045806290ef21dc177429185221942484c31105050a0601482930501127e24f850a920700c4481484b8606212a483c0d90089190600a801f0c81241618980310509240e189887709a51f7e18987de91df0d3446f48eb846a059a049c265046e08d4049806290f30c4c01888788db3080405946b9886e105a35bc6b70d7206ec36c416182c6058413446b7837a070c35b44d3813a23ba18ec345069a0aaa145c31d0515052e02a814a85e3134c17843f7813e0fda0c8c117032101ce028807286cf0b7c1b340cd88860332270c22b09c1118602a846088b708a447541458882116a0a1c14504ce050a0fac32f03e9239e0fd88e691030f4c4404901806604b221ec259087923fe12c810e91fb064c0bd48fb84ce09940e344e589d603ba0c8c19105d61392284c5090111235e18888d689ff13fc1ff4503868e140a47cc8f90de6)) (q (ReplayFast.packedGroup 6 0xeac075806900720d64116818904360cec19f80e1047e09341238249015e01ac2b5855b0aae15bc2a785410a9217bc220822906ca04440c286070d561a9434986af0d62074417d406b815e08b40c4821b049209341308077007203ac1ac80e106de00fc1f18203038e028402f806907ae089c44b847108f607240e586290aea16d4083806b00da024429641cb874605120e4c60b0ae616bc083806b00da024429340af845a062410d826100ee00e4075836f007e0f8c10181c701420dac02f83ab07ae165c2d28545015e05120c4c077007203ac1a08358830f0dec3ab40eb86de01dc01c803f07c6080c11b80f5038d00fe0e580f506d600e40e580b304020724116836f00ee00fc1a0841a807f00e40e580b304020724116803f068e039a01fc0eb0072072c0598201039208b410e80a100ee017c1ac8069007e061c108818900ba05740ac86090eca107c3b3418981e2063423b8517031108462f483a30bc106260c4860903fe083e0ab82130d0507fe34b82b1067e1a620fac211041e1a520c4c41f0311063634881570d3d0626211869d04261a9a0c3c03f06d6017c03b83ab0072072c0598201039209942cb85a5015f0e641e685a2812b165c02d82b7056a147c04882a9031100fe1b5805f00ee0eac03480eb0072072c0598201039208b413280af0b2e16742c9811500b6147c04a803f0b2a09c408bc83b0fee084c40740af86d6017c03b83ab00d200e41ac80eb039602cc10081c9045a0874132825d022e17842f1805d0d661aac3528693015e0bf420086b105ea079433f81d70b9d045e050811500b2017429386090122025401f844106de0dac29b8113112e11e4071833b00ea042414485fd06420d9c30041158d6a1a94109869a81d703ac01c807700be0dac2a285630ab60d1c03483ab0aae17bc19d833f0c0e1acc35582fd0d6103ae01c81cb016608040e4822d0662039a057c5e90bce0f642f14077807208e41ab807703961b640e4407786920d5c03b80e50496039a043c5430a9e04ac2a44077869210ac11c8357022901be02c805b0b2d017e037805f06a60d5c21780ae80df08d401c81cb110e099c100850502c9017e11a803906de0f8c10181c701d60cc402f87bd0199017e11a805f11d60b040b2405f80be044c0fa8039046a0dbc1f18203038e0d5405980eb01420f5c0c6836b04c2060c0ce8193033601dc16082bf022e07fc0c3804701b6100c14582210c32188c037844505d60b5404383b907e2186a110c4af08ea11dc22c85170722101c206821b0afa17942ef82eb006e02220ffc52d095e11dc28b8391080e103410d8522830f00e40c6823506de0f8c10181c7014203ac0fa805f033a064c0cd80770582045c130811306aa0cc41eb8187095e11dc28b82210721061e01c83d70c32188c22282eb010e186c143806f8b6a188c1b583bb0c1e01f403783af06fa1b2a08bc11307ae0dac27086190c4614b42da844505d6021c30d8117050e0eec307807d00de0ebc37041178b1614b431185f9008e00dc1c3866e80ef066c0c9819d02260f5c0b4839309c21864311852d0b16111417580870c3601dc14385f9008e00dc1c3863880ef16d4296862306d60eec307807d00de0ebc33a405f83ea0d54075833107ae08d402f839305820af444483d102ca09840c1819300ed017e1aa81f50ace15ac22080390ab608d41b783e30406071c05980eb066202841eb816911d6017c13081930336147408585490a86045c17580870abe061c2a985490a3a0dbc1b58403050e0fd41f8855900fa153c20b806f02561b520c3c5430a3a159c1478037070e011c32b81870256153a0fac19f074a23aa075c0eb03ea0d541a3856283eb08d41b7803907c6080c0e380a107ae063406680ff073e0194059855b0aae0e4c0ff829d0aa503ae11a836f00720f8c10181c701420f5c0c680eb016607d43108619068e1824066839f00ca0e4c0ff85f9053b0cac13882bb060e136426341ff807e0a72066c36b019a05a20fac0eb031a08d427084af072611dc0b488eb0a2e0e7c1308391068e08820c6c23506d6015c444816907a205941c982610306099c47d8193033e072405083d7085e0e9c1aa8347057a01dc0c681450c41063611a805711120f440b4839302ca09840c18193033e099c0e483d7085e0dac1d38355068e0af403b8113007223ec059836f11c20f8c05081450c3214b431182eb088a0394073821b082e021c4ac861a810f0d6c17683271236114a03bc5630ad6150c28e85490ace042c17584210a2a116427b83c1031e0eb41d785530ab20a7416c803500d6021a01cc36b069a0d3c01c805700ee05a411a80cd874e067c0b24039855e0d140c68351069e0d341b5831d019a00e41d583a707ae0c341f088f1046a067c12f81ed03fe08040fb816500ca0ce42b1856b0a62150c2b4854f02160cbc210851308ae11b40fa83ff07d20fac1c4855f0aa60c8c14e80b7006a033a19cc3d706de0dac089853d092a1824310862708860cbc19c449587ae125229ec53f092b08ac2728426855f0d441a68393055e02be1cf81688073072c05780a1068a0d441a7834d06d60c7406683ab074e08d444388b1033e097c0f6820302ca019401c87cd0dba14f429f84af08ee145c22e8407081a086c24a47cd8c3e189c25784770a2e1174203840d0436) (q (ReplayFast.packedGroup 6 0x3bc150847500e616fc22c80850ce601d4290408d804a172c220836f06d6101c20b8425049a145428c84f7115e05bc2d5817d075a0ed41df85c680d700942a6826500b701ac4ad403981d601b41a2834d06d60c7401f8039026604d409c8119011a0eac2d285450b2e168422082250226045405c826512b6101c21285170a3211dc45780ef02de016c2c781970a3d04562d085a506de0dac2d48417081220740dd81bd028902e61128441049a02e41d681150b460ed41d9858f0b3605c40b7835d05ba0a8445784cd059d04561d6822505ca0efc1e184f502de143c2c78427076e06f42cd82a1102d02e61e4817d0b46163c1728173113502361b7836b045e03344ad805700ca101c20b819d049a059c1d380b9037606f40db811501de138423886090c42132c1e583ad076a0ecc2da808d0c1d04561b583a70ad6155c2b184250a1a132c1e583ad076a0ecc2a48559011b05c404640b986d60e9c05c85570ac60f2c40a83b30542156205cc36b074e044c11180ef08ee11cc28b845d0c12188405c83b3102a0a8430740b982fa16d40b9816f0c66129a01cc58b0a86089405c8039022a08bc4ad840711d104561b583ab00d21a9201cc05702aa00e42bb40eb80da03061a280e6817306ec0de815a811b0d7416e82a1059d01b61c0806c80df08fc254406d807e0094036806f0af6150c056858480df009405a8133026a04e4037808d0b9602b430c408d82260094220822b084e143428c84db115e08fc0b7808d0376025c0e9820d0b8216e40d580a7092e14cc24180c103f6239c1c588510b86079c2b880b706c60c9c1f48318811b0dbc1f3881880ef064c0be406f827200941b783e70a9a06ec40c406d804a02d401f815b004a0dbc1f381390e3500fe1c0803e80d700942de85cb0456101c10b845b08ba164428b80cd08ee012e02b80ee807f00fc025834d068a01ac0dd83830f8501ae01285cb0a9a08ac213851708ee03bc02b81550b22033402fc22f01cd012e050802506de0f9c3e381bb0b82012c470863e809700941b783e706b20cec31f403f870200fc1c186f6807f009405a830d07061f4a01cc22f019900961b7836b0072017c03b803f07ae0f8c10180eb00d60d1c036806f0a06105c116824d038e09a405080b9022a055c01283a9034604740ad4025817201b408a8157009600941c186aa804b017c075836f00d623841b5803f00de140c116807700720f8c1018347082e0934134804b017204540368157022e071c050820b07ae06cc15f8063011a0684047815b023605743e287d90da6196404f811100aa0094247415d826e19ac331863d00aa027c015892682b7162c0a28542822f1f6c3588063011a065c0d0808f0dbe19b40b881370af1045605c836b00ee017c08a811707520e7208bc0b9009601ac1b5803f00de140c116836f00ee00e41f18203068e105c126826901d6017c0d28063054504561be80b88223027c0d740ed830e1d8205cc04b00d6144404a82c10d160ddc342409583021e92025c03901d60dbc03b803f07c6080c035836b00de140c11681c701660d1c20b824d04d2082c03688e100be06cc05c815902aa012c043c93b0e8d012e07281030196028404387710f3e027c0d78497093a11a402580950e59012e08480d30d92012c32940b98166032c07280a106de0f8c3a180ed0eaa1d7404f81af092e127423480b903ae1c7c08480d30d7a1914025c011009502e63aa809f0e86040c06580b90e3e02fc05e85d50bb20bb42e940b9805e02e2076c74301ca040c00d815d010e1fa4401809f035e125c24e846900961b5c0848737012b00bc47b408786d60dbc20b83d707520f1c0d28199034624a41f9808700b20514296406f80d60d1c075806f01cd01b6035834701d6017c036805f00ee16940758545045601ac1b78039007e0f8c10183d706d6101c2818391045a145c0e3847701d901b6036859300df08b44ad406d8416039a035c0eb00ee017c01c836b06b201a41d5806b00da165c2d285450b2601bc02d851f02220e642d181a5012a0f22088c341022e0acc088833f0ffd0446088833f102d0446109833f108d041e40782b3102d01be02f807700da16940758545045601ac2c980390b2e0dac1d5806906b200fc1eb806f080e02be272839080df08ac08a81ff067e03bc23b85170846084c350406d80d60dac02f8077075603ac034803906b201b42b586090bd20174037833f0146055c34b82b10d31028e34282b10d0d01be1a0811480db01ac1b5805f00ee0eac0758069014617840c4806f022a01b4078821302aa1dc2037c18900d6028c0758557007201dc01f83d700be01a41b583ab015e08a4220836f07c60e6c302810700de149c0d283cc820f17840c6820f0bc206340fa855702261d0c340869502b603bc0718477087a096c1f981d10ba103c61ce876081470dac02f8077075603ac034803906b20e8c051833d0c0e1be2051c03f07ae08a41d184270a2e11dc0d9803900ee03ac02f806906d60eac1ac833100d602bc21a8107022215442f1805d01e21a94051849f035d044608a833f0c0d02be114836f06d6106405783a3084e145c23b8107022215bc2f5805d02290446114840b0aa20174077410780da1ad402e8550815f1784305840b00da06340ae81590ecd01b608a81d50f6901ae1b5805f00ee) (ReplayFast.packedGroup 6 0xd2c17b807581ea01aa037c05b004a02d42e0836f07ce00e403782f700d501be01c833b00d723e43be87a306061bb202dc34506a2039c01283510a9a0d341a285cb06d601ac1c9805b075501ae01283510a9a0d342de8039007e164403483a300ba1a3201fc169045e00fa020c02508c500f61ab806900ca08f401e403986fa00e201fc065007b06740b34039804a0dac01c8743007a00fc18e834d069e0d441a2804101420c3418580b100d606f43f487e50fc61f9c1d383ab033e01bc19a87ed01ce039444280a9040a035c03288df0cba01d409b8581054215fa037c36b07560e9c0cf81c1037a1d0c2b186210c060f6c159861f0d2a101410481630b0e09a4099806e80d7028440087f9100a01ac40583350c060acc042406b86d6201c1d583a7033e02843a1836f0836105c11780a9049a034413480d70cc204dc0ad4041807e0d141a8834f069a0dac18e8039007a1d0c012836f00820e9c1d5819f00d606ec0de87090e020f94184870300be033402b8085066a1c2c0738885040e056c09c8704810b158c270862080d700e41c187e2807f00e401e803f008201ac38487eb03861bf2035c02506de17b2020c90f0fd100fe01c803d004a0dbc1b580b501fe04041aa8357019a0f9c1d587e9037a201a01ec02506d600fc01e80b501fe04041aa834b06ae03342de82ab075613fc34d403d804a00fc2e0836f008200f41f3842f085610c4383843310060bfc3fb4041807e0dbc020804386760bda020c025007e170449187f306021bfa01fc02506d60d341a78351068a16f42a680e700b616441d5806900ba1a6a01ec36f100e00f440288e106760bdc1a880250a9a0dac1a783450756016c073403d900e00941b7836b007a0c741a6834f06a20d1440083ab0a9a171419a805b0836202a01ec0250b8224443fc403986d600e41aa8357007a0e9c1d5819f01f208ea01ec03906de0d44012835707ce00f407a806a807b00e41a5836f06a20bdc012835707ce170401e803f022e244c425403f8072009407f81690b22055437c403d905a20e418080f50e2500e60128039010a0234021803f016a170401e819b02d2059c131822f027e039c1a385bd00ca034402085330b76029c1388712807b0094046803d007f010c042803f004a02342e5834d068a039c02d859100d2055424a81dc80870234042803f06d6010c1a683450756022402dc22f00b502260608043810a00fc04680390112066c02180bf02c9010e01285c106de0f9c2e5805705820344202804281130094046803d8b820dbc042803f07ce172c01c8591007a10140aa80438a66172405383d909c100f6012808d007202d402185bb040a037401e852105d200d42e0836f010a00fc1f385cb04561644202815502a2172404483d912921192054c22f02c90236042803f007202340678025015202c4042803f00720dac05c831d069a0d1405680690336017c0b340ad815a06ec06c40a9811a021401f8039004a0dbc1b580a9020e0f9c186831d069a0e9c06880d98e261c5c06c867a820f0234042803f007200941b580cf01720c741a680d1015a06f420e88390d6603660aa82b304890346102806900ca066c01e813e819f0dac06c40a9811a06ec05440ad8d4a05540838244815300e41028085007e0dac0a0819b07520e0c407408d8072068c04682050281023601c81a302820214046803f0a7e02940f88025016200e41b781f9040e177431383e5065e0e0438786fb03ae076444a846f07f9023601c81a3010a00fc1b58141079a097c1318207040a02a40a283db07be185c1a68345075602343e640a986d6070c05280ad0a760d341d5853d011b015c06640858072023404280a9068a158c1a680250a9a15ac112811503460dbc1b5814102860f3412f81ed03f2081c10280350756042c2a7856907ca02c429880cd084a0f6c19780650116144c0bd86b708ae11b42a488e5019e05c40ed87c6815315ac0d180250a9a0dbc1f3855b080a119c2b4851303e60cb423681410286081401a85310152034208ac1a3017d023601c836b010a023406cc3a707520d1c160819b00be0592046c0250a9a021401c80b9069a023413280bf84c6050205cc36f07ce02d4035408d804a1534042856b044a159c01c808d016202d41868205068a158c05c895b0aa2103440e81bd109d02e62ab82e50ad60dbc1b584070836105c212824d01721452046c5670aae0b94012854d010a15ac112803906de0dac03583d707ce0f942138345040e1454046841b082e093405cc3d504d201a42a2819502aa15240af8692811b0d140754085804a02342a6406d886203aa01cc02500720d241a780b5007e15342a1806d0232151411e80ea807f0d3c01280b506de0d2417b80b90b82171401f826504ce0454215842d010a104c07285cd022e029c29980d911ce02fc2dc85c307f60fb4176884c822f1c4c4898718822b0d24075c95b01cd02e6012808d869e02d41a4806d010a08cc4ad40858692039a036c42b085a01ae03581bb103501ae38681bd0e3900fe1a480e7004a0d3c2e080b506de0d2417b83530466256c215842d02ce01a42c881550cf61acc18086b0807300941b5803f00da0c741a6834501d6082c01c85cb0a9a15ec2de85c50456044c0998135026e04e4035808d12b603941178103075601a42c881550d5e)))) (q (q (ReplayFast.packedGroup 6 0x2ac037850d07d20fcc2ed8589016e1284121809081570ebc1e080a389ea143c210407f8bea17cc2f885ad0a4a17dc1b08327075e0642021c5fb0c4a18442db858d075e010a02cc38d08520f3c0cf888504d2106421c83ca806f0e34445850300fe222c080826f01c209641c6842907520b4408a83cf07c609ac06b893704060e4c1eb8407045a105413483c70346069414d8945008e0fcc06380df11c6028402c80370aca15742a3856d0aaa0bb41958229015500de0a285fb0c22169c2c6852f05c200dc05140598b3e187429580590ac103861c68429079e038208ac07f071a10a41e7811501c3106407080cc822b01fc080838d08520ea41e783e3126e080c16888ff022a22140cc8396822b222c1c6850280ff0f3c21483e311160404135826f01ae01fc06480f107e607f206bc347019a0fc418f407f926e0f3c21483e30406222c1c683a90202035c1a380cd09320b44116824d00fe01ec0cb8268822709bc135832081af10a41e783e3126e080c06b842911160e341d4810104d60a6c08a811281af0e3421480d70751045602382c112b9044e4458429079e0f8c03a8347020210a41e783e3126e080c24c822d038e0da4059405980b21382085c73906ee1cea083c3830e7904061c683cf01d903fe4248377105d03d63c58379108103c61a380cc81df1ca41bc873e81db00941b840eb852622e206ec02905260b2446640db8dc6230c3a340d982e222dc015887e80c703cc031404b83b204ba021c26b0096010a06bc1a30281010e06b8043052e0a4c3c640d78c921dfc09d87468097035c025865a81af04dc09c867081a31ea43c240cf81e20df40c340cd879e0e3442940c3813a21e2051c18b0145030606980c2817f0c4417740b9848e0944071406d80da095407140b181e602c2057c21303d502b625182148157108c4488304815322f4166848b11b900ee22f803a814f0a6c024406f81ca01bc07340a5813a227a051c89d00b21422048c1ef02560782046c44508821892044c8d100aa21aa042c11311a6117203ac20901b501be125810e80db08b4124826880bb015442b405b802e007431a40578822053421a816d05c5012e3f0813d0e9d010e32582910c9101063e783790e8d00fe399803d86f21d0201cc155003621ec467402586d600e4012834d069e0d4418e803d007e01a41d58043008218242d2805d01461a32021c36b004a0d3c1a6803d007e0eac1a88069063a00e42ab85450bde13ac346404180b600e4025804107ba1d92020c04b00820dac012834f069a00f401f83ab00b600e402183dd0f61012e020836b004a0d3c1a6803d007e0eac01c804b0eaa010c3b8404b804a0dac1a7834d007a00fc1d5803901da0094186804100320f5c02d822506d60d3c1a6803d007e0eac1a88069063a00e4026804309d6109c122851902a61bc41b58025069e0d3401e803f075600e43a6811300b608942208351068a06d404b80a50a720394457836b004a0d3c1a6803d007e0eac105803902d61cb405e81d30ba1010e01e803f06d6009418e834d007205642cb82b7056a1dea020c36b004a0d3c1a6803d007e0eac1a8806900720e14346403f86d6009418e8351069e0d341a2805b06de00fc117895b07260e9c0668407082e015c03280e500821ae402185590ad6155c150835d044a1372021c041004a0d3c1a6805b044603bc23a84770992145c22e86090c1e0a8416e82b8808300941a8834f068a016c3108563044a23a201ec02506a20302012c039004a0dbc020835306920d5c17b80b5008601ac025859d047a03ac216803d02d1012e0208353007200941ab80b506de0d2417b804300d617fc2ad814f00ba01a4042404380820d241ab806c808300e4012836f07ce010405a804b008601aa025c05b00720dbc01283e700ea1dd402080b50de606e403786190ab6012c04487b102b20e8c34785ff068e238415f86130f461e6419a80ae8113012c0a7808900b6009402080b506de0f9c01c80750de6156c0558775012e1d44037836b07560d1c160868f01ce013402c820b0a5205ac07281a501220424398404b8112016c0128041016a0dbc1f3803900ea1bcc30c87750372167404687b1084e0e9428b878506b217fc23b804b0d1e0acc19f87988097012c2ad408d804a0dbc1f3803900ea0232044c02506de0f9c01c8075011202361bd8784811300e41b7802507ce01d430c8615011216743ba8041016a1bcc04b805b036a06e4318862f0ea201bc1b587b1084e0e9c15e8519068e0b043cc805501ce082c05485010306074c457408986d6053c1cd83a90f6101d603a804386de010a03ac025008202d41b783e700b601d41ee861880eb00e4035404186de00941f3805b007201043b48785037e03d4374404186de0d2c17b8355004a0f9c01c8075008203d403585ff056603e4042c68f00b600e433b81bf0d0501061b5834b06aa0aac1b7802507ce016c01c876b0f321e540df83a707561bac0cf8041047501d61b7834b05ee0dac1aa82ab004a0f9c02d803900ea1dac3cc8791037e0bf437585ff00820adc051407586de0d2c17b8355004a0f9c01c82b100ea17fa037c36f004a0f9c02d80390eaa1d940df86e501ea02d202dc05b007200941b78349069e0d5c17b85c1016a01ac036c42b00d9016e01c802506de016c1f385c100de) (q (ReplayFast.packedGroup 6 0x863a986f500660084026406b853e1d1c0b9806b010201fe0698109018a01fc060406b85921da43a38173125a1e241ca87810066061414f806b10ee0c3c03a80818d820644007407582e60154164888f039e057424d84870416130c08c88aa800f133c26888590982001a038c017022a24d2018c00d09760c44484802984ea22fa00bc1150ef5002600487630f061e8409786550526005c02a802901221cba014c65500520a4c3b98055013e112c466848d09820dec16282cb06fe1ebc36587b7018e028c0788085022e1ee200bc009022a1e5a004c15f002e0024018805501020374327894b0c8500c6018805505921df43918313014a241442f84490026004425a8331055a123446d83a109d9013616480828013005c0268075124a05b402a82c901ba025c00480710d8a027c35f4075821201d4492408380aa2334139808880eb0154164802901ba0a4c140809709f612d415984c112560cc407280f30d12027c341404d802e19243a380750efd005e08a877b0f221934014801705260264361808d0e4e027418984d30fbe024417c82ff096e0134375846b0d0e03cc05980cb0176040c0414099859a014404d84b2811b04543bd864d05261e4404680990137027c3b540998212193414980170052020a046c30f0622223c3cd8749039e078c0b988a5058a02b2041c28309e212dc02688730d0e0bbc17982ff0662255c375408183061db404d872880e305d41498281011a12d40a784fd0102018a004c00b0012020c04f86470d0601c435f40838c9e1a2436280718526020c166817500e1025e04b876d01321b9a0c2c51b0ef902f60e780bc82df00b401986ba82db00b4014863a812f025c04f86ec82bb05cc4284031805200c4321415b90ea02fa025c04b0f19041619a81051145035e06b813082af1fc41c1875a82a724c4412404f803a013a0a8c2ff02b900ae01580150f3905261a3834b124103ee07d80e6825704ac0ad4147928605443c341458f1200743484143927e1e220a0c7d70f9504fe49a877a825f1e0c00b86548027055c00940198032018402d8678812b14440a480948253251c094880c81a304ac050c0d106ea0282095c38107060622094c3790ed1015e1628056808324f4020411d84ea04ba036c25f00d9016e01189148023016c00840dd802e0372050c37f0efd012e1bb8778803f05b400f402b830a00560128014803f082c0a14015827a012c0158379002a007c01181410e22199405082c10289012e1bc818f02a6027c1c187f500aa046c40f803311e6012c08e84d70702051441b8833106a00dc21482f91152111a090c063120d04761738451090604fa08bc14f0416045a088c129028e044203fc30f039e01fa050c0f3124101fe1648173091101ce06980c480bb0cc4066403988a206b42408039025604a2015c02b024200ac06c814c805705640a98115080e05340c9838300560de408d881e805705c402882cb023a028402e81d3005606a443e833700e500ae015807f066e05ba0c9c3830326027c0128824832705c4028802b08a2121c46a8826832309f41d682cd02fe0b6c2d8418f822a062e1bc818a823b05c4028809f0239050e1c7843709d20f4a08bc499118e222a025c2e70906076408b804a8243008c0a140d9824a048406c418d9102073c428816d05ae0ef20c5c383104d06261bc8834830f1e740c2c3770ef9060e04f809d0e4105be028802b02e20f120b5c93306e61e020b3c78306ee1e9a0b2c9410f0d058e36386c082bf24e43ab415d8de201ae17c803700d5056e3bf83750f0905661c181428103020446c415386f2054a0abc0230c81054e1c1880c82a30de441b414d87060de43fa411d889e04742564149870605161bc837d1061050e1bc86da8283008c00d86a8827f1244279811d10e102de01584ad023a02da09ec379070620aa09dc38306f2207a09cc7fb06ee1fba09ac383104104ce19a88a2825f09e426f4025804a22ca08dc02511190466198892a822f047c0d6404f90d6013a007c025001d0456012827e80eb0b240b98074820b0a342774101846203a203ac033052a12e403a40f180aa0532056c86108fe22b202ec02b00a605c402e88bb0926121410f84870482130c228892b06be041419b847d013e02b2076c09f114d038647f807c8023038400d80110c91038634280150c6d037e0ac81570d09035e16280c782da218205ec30f111d02de028817110ca0b9a055c37b0e5902a63c3837b0f65028e02a891c80db09840364039809a00e2050c09b114100ee014803a8123027448c408d80a202a2030c0a100c1016e011805a810b01540a4407f80aa228a01dc295027600ec45a407d86420fea03ac027123d018600f8021122d016636886ce808f1ddc1c1881080870e0c4174037879e0e340768937006e08d41e7842907c6080c1c68059074e03c40238043046a0184252404784ae21a2021c3cf08520f8c49b8203006e08d41c68059074e03c4135829b04de035c1eb806102c20d041aa80e507a223c402380b30086100c03a80bd1101010e135829b00c205841e88047011a09b416a804304d60a6c1c984070a6a01f403f80850b061834051818e810b0b7c1c9840700c202442d9835506520d84042854a80c30984126825902ca0184071409185be0e4c203826903060d041aa8421087e) (ReplayFast.packedGroup 6 0x9c324811b010a0084342812900c2003c01680090e46075c0034009802600140108019001e0184342829f021203040e7800790de002400080070f020b0c15a80df0b3100b6002830f06261c8c05180c4804f004c0138035009a0154094809f000a0044173802f005a015c08d8789010a252c0448734805b004c0178055004e04a404f803500220034262844b00620dec01687b5020a0212018c01300aa1e243c08213010100be0008094805b04a404f802705ce00144a580890155002e08a800a805700cc011c11b0109004e0a6815e8013002400187148023004c0018010802b009c096400782d2000608d8025080e000401880628003010400a8007025200ac000877f01a200dc21482f9004602340a34023813e02fc1f784ce80030ddc00a8007006604543b787930ebe027c02a80010f5610dc011868b0006008437780130ca20bfc1d8808305260bc4258827a8047013c02e80d08007011400188db068e008c276822d0095008e00188db068e00b42768217004600140178099006e139a017c003069a236a011c0f301ca000c01188da805b03cc072800311b602a4011c021021200fa001c02304ba000c27682190095000e198802301e60d141a3846300da000c01080f3039a218446f400b831604fa001c4630366141406580f30046045405c814f004a0b14016811b004204340e689530192082c18780410006014c0ab8129005e002c0d78497093a216426a828505e620f2017c1eb013e054a001c003054e12fc262885908aa052c04d82850271000e0018055029a19143af803b0eb100b608d82d6804703cc01e802d004608bc10d8091005a03cc01e8025029e008c105822f043602a402182ad02820164028802f066201ba021c03d01e6008446f402f854a118426087bb07ee1f02016c03d01e6008401788ef005900be021802f038a0342017c03d02c209a40178005068e012c05484e6808702c406a8161012900f60228235007a042403b826910d201ea01ec0f3008600f2022c46300870c34068403f869a073201ec021039900be0798065033a236a016c0fd09f2024c05a40218042003a011c10f01c50086020802300ea0082011c00504de04f4094814d02b2027c05240218042008c017826f06da09ac016802103f607e4024826b053500be13582070412029a016c32107f1008e137826b064a07a4011803d004609bc0f480ef04de09ac192805e804700fc13781e904d60c94011804710261e3c0eb802d0bad008e13780fe804309bc1358045064a07a40108043007e03fc017826b04da027402388130f1e210c410883f03ae008c49787fc808f0c4c2eb81d7008d010e137804503d209ac192803d0086017e02f81070e49017e18885d703b2042a021c26f01dd00f6137826b03be175c18b831501e900b6137803d008609ac1898134804302a4045801504d600b4086807902f20082016c05f04ca00b202fc0a900be09ac134819b0536255202fc06706aa242a022c26f06da09ac0568069000a022c03c810d03ca01f402f84370089017e045805e80d302b400a8069011601e4086805f80fe017c045807f043603e4073406980d2079407c80b880d30054137836d04d60384038806904d2023c080807f81f201fa034c0f701c60394117834700d101c6137836d04d60384038824d00f902b6056817f015e05ec47e808f032a0482057c26f06da09ac127843b00f902b6135804502ee05e40a4826900bf03dc02f890a81530054002407b833a2262028c0510d9a1efa03bc1f712bd01d60848149118100c64a68779002a208a000c12900aa027c018827704f20002031c7d50f91011608a804500c6022c16a88ac80c702a403a8076808b018c06980450152065403bc08b02fa095416a807a80c7022c007806300ee02a616a886680ef01dc1b6824f04ae044c1fd407584ce065403a40a581b202da051c01101a60062050c055015d022642c8089017a03aa04dc033004e197a02bc451092200342858213066a015c099408d868a111a044c03310b2120c06b828080e303a41a580e280a700cc0138668809703cc4ad84ec805b098c0444009811a0512002c163000a046c0254005804a061c04380a100e200140048129059600b404f8053006e0be443b831102c9014e16580a911ae05c4067400980e2001400380a1086e002419880cd02d5002621b838f00a60b2c14f827d054e138c25f830f09060632002c129013e0b2c0a180050eae05c4496400580a60b2c0044001800a00040ad8908813314144a88462812f1144465849d024502461a1806e811b008c00d86ac81130d0444280fa810b04ec0254081866a103c431407f868e019203ac08b120d01ae0dd8110809b046c010c0070095002608e8882800f00940b3818702be001c038805500120b2439180c312061e2417c812b006e0252004c94b0e55001e0c3815f001201c403582c9053e09f4003874502e6008403f82db02fe01d2010c033012e23240264007801201c403582c9053e09f4003802105b605fc1bb80810e950086069805506f6027c164810900fe0314060874d061e094c476837f01da1d4c02e8750800f0024038806b05920a7c13e800705b605bc0bf8021010305cc03ac5b1001d008604f80db0105001e003830f013e01d449e400780aa0dec04f82c911da00840a8800710b9))) (q (ReplayFast.packedGroup 3 0x16009804100aa00ac00981290082000400d8155013e00e2000c087004a061c0028001002d001608a89350003004c0008055000a001c0118129013e00cc01484f0800f04a404f811b129e0212002c001009a001418782d3010a0c4c003801d0022008402d80730cf9001e009804d00020c3c094800505a60214019809f00aa00bc1bb809500ae1eb2000c013004e013402a8129013e001408d80850066001c006844d05ce1314436848300020c3c18983110e461e1c44781cf125e06c4098801f0f1100060098055001a135c316862b09de141c45f84f10d460ccc163832b0f1212ac00084bd03020a62003c013053e) (q (ReplayFast.packedGroup 2 0x12743338715026e01ac00a4005808200ac09480130002002402a809f000a084c0508125012d0016000802f070600143564009800204a4009802f000a015400383830012084c35640098252004c000809f024e025a003c02b00810016009804100aa0014015801302520004020801b013e025c0d3811f0635) (ReplayFast.packedGroup 1 0x1004a0de41c1882b0016001c00980010706001402a8021005e010409480010026027c0018011012e11441098481090e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13827 : (runProg 6 (evenMask 217) (s13827,get4 s13827 0) p13827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h50 h66 h67 h69 h73 h77 h82 h83 h85 h89 h98 h110 h115 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s13827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7664 u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u96 Z1451 96),(R (R Z3101 u108 108) u128 128),Z4598⟩,⟨Z353,(R (R Z1788 u33 33) u51 51),Z3495,(R (R Z6947 u82 82) u85 85)⟩,⟨(R u110 Z716 110),Z2146,Z3860,(R Z7230 u85 85)⟩,⟨(R (R Z1200 u83 83) u85 85),(R u50 (R u49 Z2531 49) 50),Z4282,(R (R Z7526 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7739 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1523 32),(R Z3179 u46 46),Z4702⟩,⟨Z459,Z1873,Z3572,(R (R Z6982 u89 89) u98 98)⟩,⟨(R u50 Z899 50),(R (R Z2237 u108 108) u111 111),Z3998,(R (R Z7309 u82 82) u89 89)⟩,⟨(R u96 Z1244 96),(R u50 Z2753 50),Z4350,(R Z7548 u82 82)⟩⟩,⟨⟨⟨Z186,(R Z7776 u116 116),Z186,Z186⟩,(R u32 Z1575 32),(R u48 (R u32 Z3280 32) 48),(R Z6754 u98 98)⟩,⟨Z548,(R u110 Z1970 110),Z3665,(R (R Z7085 u82 82) u98 98)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R u110 (R u77 Z2331 77) 110),Z4122,(R Z7386 u116 116)⟩,⟨Z1322,Z2864,Z4442,(R (R Z7571 u83 83) u85 85)⟩⟩,⟨⟨Z293,(R u96 Z1645 96),Z3385,(R Z6826 u85 85)⟩,⟨(R u77 Z660 77),(R u48 Z2039 48),Z3741,Z7163⟩,⟨Z1137,(R u48 Z2406 48),Z4168,(R (R Z7507 u82 82) u85 85)⟩,⟨Z1385,Z2988,Z4518,(R (R Z7619 u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z7681 u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1458 96),Z3108,Z4614⟩,⟨Z379,(R (R Z1814 u67 67) u115 115),Z3506,(R Z6952 u82 82)⟩,⟨(R u77 Z761 77),(R u110 Z2168 110),Z3869,(R Z7235 u85 85)⟩,⟨(R u32 Z1212 32),Z2648,Z4300,(R (R Z7530 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7743 u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1534 32),Z3189,Z4730⟩,⟨Z475,(R Z1920 u69 69),Z3617,(R (R Z6995 u98 98) u116 116)⟩,⟨(R Z904 u17 17),(R u48 Z2247 48),Z4022,(R Z7313 u82 82)⟩,⟨Z1266,(R Z2782 u114 114),Z4366,(R (R Z7554 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7821 u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1600 96),Z3320,(R (R Z6796 u82 82) u98 98)⟩,⟨(R (R Z564 u67 67) u73 73),Z1989,Z3675,(R Z7090 u82 82)⟩,⟨(R (R Z1065 u17 17) u53 53),(R u112 (R u110 Z2377 110) 112),Z4134,(R (R Z7493 u82 82) u83 83)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z2890 u104 104) u128 128),Z4458,(R (R Z7588 u83 83) u98 98)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3424,Z6848⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u48 Z2048 48),Z3761,(R (R Z7205 u82 82) u98 98)⟩,⟨(R (R Z1144 u82 82) u85 85),(R u113 Z2516 113),Z4178,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩,⟨(R (R Z1410 u83 83) u89 89),Z2999,Z4546,(R (R Z7638 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7695 u89 89) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1481,(R (R Z3131 u53 53) u57 57),Z4644⟩,⟨(R (R Z403 u80 80) u104 104),Z1821,Z3524,(R Z6958 u82 82)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2203,Z3875,(R (R Z7251 u98 98) u116 116)⟩,⟨(R u32 Z1221 32),(R u113 Z2719 113),Z4318,(R Z7539 u82 82)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7754 u98 98) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1548 96),(R u110 Z3203 110),(R Z6391 u82 82)⟩,⟨(R (R Z506 u66 66) u73 73),Z1930,Z3641,Z7017⟩,⟨(R (R Z962 u17 17) u51 51),Z2295,Z4050,(R Z7317 u82 82)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z2810 u51 51) u53 53),Z4392,(R Z7558 u82 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1604 96),Z3326,(R (R Z6800 u82 82) u116 116)⟩,⟨Z591,Z2019,Z3701,(R (R Z7101 u83 83) u116 116)⟩,⟨Z1096,(R u112 (R u110 Z2387 110) 112),Z4146,(R (R Z7498 u82 82) u83 83)⟩,⟨Z1362,(R u113 Z2927 113),Z4478,(R (R Z7592 u83 83) u98 98)⟩⟩,⟨⟨Z323,Z1723,Z3451,(R Z6870 u116 116)⟩,⟨(R Z697 u46 46),(R (R Z2108 u33 33) u57 57),Z3824,(R Z7210 u82 82)⟩,⟨Z1160,(R (R (R u113 Z2521 113) u114 114) u115 115),Z4202,(R (R Z7517 u82 82) u89 89)⟩,⟨(R u32 Z1425 32),Z3031,Z4560,(R (R Z7644 u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7720 u89 89) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u77 Z1508 77),Z3153,Z4666⟩,⟨(R u1 Z415 1),Z1844,Z3557,(R Z6974 u85 85)⟩,⟨Z894,Z2214,Z3879,Z7273⟩,⟨(R u96 Z1236 96),Z2748,Z4336,(R Z7543 u82 82)⟩⟩,⟨⟨⟨Z161,(R Z7760 u98 98),Z161,Z161⟩,(R u96 Z1558 96),Z3252,(R Z6725 u116 116)⟩,⟨Z533,(R Z1948 u46 46),Z3649,Z7050⟩,⟨Z993,(R (R Z2319 u13 13) u46 46),Z4086,(R (R Z7343 u89 89) u98 98)⟩,⟨Z1313,(R Z2835 u115 115),Z4422,(R Z7563 u82 82)⟩⟩,⟨⟨Z261,(R u96 Z1608 96),Z3335,(R Z6813 u83 83)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z2027 u104 104) u111 111),Z3710,(R Z7125 u89 89)⟩,⟨Z1105,(R u110 Z2399 110),Z4158,(R (R Z7503 u82 82) u85 85)⟩,⟨Z1375,Z2958,Z4494,(R Z7607 u83 83)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u50 Z1732 50),Z3458,(R Z6907 u98 98)⟩,⟨(R u110 (R u77 Z706 77) 110),Z2136,Z3830,(R Z7220 u83 83)⟩,⟨Z1194,(R u50 (R u49 Z2526 49) 50),Z4258,(R (R Z7522 u82 82) u98 98)⟩,⟨(R u96 Z1444 96),(R Z3049 u115 115),Z4582,(R (R Z7649 u85 85) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7668 u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u96 Z1452 96),(R (R (R Z3103 u108 108) u116 116) u128 128),Z4602⟩,⟨Z354,(R (R Z1789 u33 33) u51 51),Z3500,(R (R Z6948 u82 82) u89 89)⟩,⟨Z724,Z2156,Z3861,(R Z7231 u85 85)⟩,⟨Z1201,(R u50 (R u49 Z2532 49) 50),Z4284,(R (R Z7527 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7740 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1531 32),(R Z3181 u46 46),Z4714⟩,⟨Z466,(R (R Z1894 u33 33) u53 53),Z3591,(R Z6984 u89 89)⟩,⟨(R u50 Z901 50),(R (R Z2238 u108 108) u111 111),Z4006,(R (R Z7310 u82 82) u98 98)⟩,⟨(R u96 Z1245 96),Z2754,Z4354,(R Z7549 u82 82)⟩⟩,⟨⟨⟨Z187,Z7796,Z187,Z187⟩,(R u32 Z1577 32),(R u48 (R u32 Z3283 32) 48),(R Z6765 u82 82)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1973 u98 98) u104 104),Z3668,(R Z7087 u82 82)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R u77 Z2341 77),Z4126,(R (R (R Z7489 u82 82) u83 83) u85 85)⟩,⟨Z1327,Z2865,Z4446,(R (R (R Z7578 u83 83) u89 89) u98 98)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u96 Z1648 96),Z3388,(R Z6834 u89 89)⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R u48 Z2041 48),Z3756,(R (R Z7202 u82 82) u83 83)⟩,⟨Z1141,(R u48 Z2408 48),Z4170,(R (R Z7508 u82 82) u85 85)⟩,⟨Z1405,(R Z2993 u114 114),Z4526,(R (R (R Z7633 u85 85) u89 89) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7686 u85 85),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1466,Z3109,Z4618⟩,⟨Z380,(R (R Z1815 u67 67) u115 115),Z3519,(R (R Z6953 u82 82) u116 116)⟩,⟨(R u77 Z762 77),(R u110 Z2169 110),Z3872,(R Z7237 u85 85)⟩,⟨(R u32 Z1215 32),(R u113 Z2708 113),Z4306,(R Z7532 u82 82)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7748 u98 98) u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1535 32),(R u110 Z3190 110),(R (R Z6361 u82 82) u98 98)⟩,⟨Z476,(R Z1922 u69 69),Z3618,(R Z6996 u98 98)⟩,⟨Z941,(R u48 Z2253 48),Z4028,(R (R Z7314 u82 82) u116 116)⟩,⟨(R Z1275 u17 17),(R Z2785 u114 114),Z4370,(R (R Z7555 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7824,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1601 96),Z3321,(R Z6797 u82 82)⟩,⟨Z565,Z1990,Z3680,(R Z7091 u82 82)⟩,⟨(R (R Z1067 u17 17) u53 53),(R u112 (R u110 Z2378 110) 112),Z4136,(R (R (R Z7495 u82 82) u83 83) u116 116)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R (R Z2891 u104 104) u116 116) u128 128),Z4462,(R (R Z7589 u83 83) u98 98)⟩⟩,⟨⟨Z300,(R u113 (R u65 Z1701 65) 113),Z3427,Z6858⟩,⟨Z671,(R u48 Z2050 48),Z3763,(R Z7207 u82 82)⟩,⟨(R (R Z1146 u82 82) u85 85),(R u113 Z2517 113),Z4182,(R (R Z7514 u82 82) u89 89)⟩,⟨(R (R Z1412 u83 83) u89 89),Z3009,Z4550,(R (R Z7640 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7703 u89 89),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1484,Z3135,Z4654⟩,⟨(R (R Z404 u80 80) u104 104),Z1822,Z3525,(R Z6966 u83 83)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2204,Z3876,(R Z7252 u98 98)⟩,⟨(R u96 Z1229 96),Z2734,Z4326,(R (R Z7540 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7755 u98 98) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1549 96),(R Z3206 u128 128),(R Z6519 u89 89)⟩,⟨(R (R Z507 u66 66) u73 73),Z1931,Z3644,Z7028⟩,⟨Z990,Z2306,Z4070,(R Z7318 u82 82)⟩,⟨Z1307,Z2821,Z4400,(R Z7559 u82 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1605 96),Z3327,(R Z6801 u82 82)⟩,⟨Z593,Z2022,Z3703,(R Z7102 u83 83)⟩,⟨Z1098,(R u112 (R u110 Z2388 110) 112),Z4150,(R (R Z7500 u82 82) u83 83)⟩,⟨Z1371,(R u113 Z2930 113),Z4486,(R (R Z7594 u83 83) u98 98)⟩⟩,⟨⟨Z326,(R u50 Z1724 50),Z3452,Z6896⟩,⟨(R u77 Z702 77),(R (R Z2109 u33 33) u57 57),Z3825,(R Z7212 u82 82)⟩,⟨Z1161,(R u50 (R u49 Z2523 49) 50),Z4218,(R (R Z7518 u82 82) u89 89)⟩,⟨(R u32 Z1426 32),Z3032,Z4564,(R (R Z7645 u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7724 u89 89),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1514 u85 85) u89 89),Z3156,Z4686⟩,⟨(R u1 Z420 1),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z3559,(R Z6977 u85 85)⟩,⟨Z895,Z2231,Z3881,(R Z7280 u116 116)⟩,⟨(R u96 Z1238 96),Z2749,Z4338,(R Z7544 u82 82)⟩⟩,⟨⟨⟨Z165,(R Z7762 u98 98),Z165,Z165⟩,(R u96 Z1559 96),Z3255,(R Z6734 u82 82)⟩,⟨Z534,(R Z1950 u46 46),Z3651,(R (R Z7082 u82 82) u83 83)⟩,⟨Z999,(R u110 (R u77 Z2328 77) 110),Z4094,(R (R Z7347 u89 89) u116 116)⟩,⟨Z1315,(R Z2836 u115 115),Z4430,(R (R (R Z7567 u83 83) u85 85) u89 89)⟩⟩,⟨⟨Z262,(R u32 Z1642 32),Z3337,(R Z6814 u83 83)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z2029 u111 111),Z3716,(R (R Z7131 u98 98) u116 116)⟩,⟨Z1108,(R u48 Z2402 48),Z4162,(R (R Z7504 u82 82) u85 85)⟩,⟨Z1376,Z2959,Z4500,(R Z7613 u83 83)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1734 u33 33),Z3460,Z6912⟩,⟨(R u110 (R u77 Z707 77) 110),Z2138,Z3852,(R Z7224 u83 83)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u50 (R u49 Z2528 49) 50),Z4262,(R (R Z7523 u82 82) u98 98)⟩,⟨(R u96 Z1445 96),(R Z3051 u115 115),Z4584,(R (R Z7654 u85 85) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7670 u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1456 96),(R (R (R Z3104 u108 108) u116 116) u128 128),Z4606⟩,⟨Z374,(R (R Z1791 u33 33) u51 51),Z3501,(R (R Z6949 u82 82) u98 98)⟩,⟨(R Z747 u13 13),(R Z2159 u46 46),Z3863,(R (R Z7232 u85 85) u116 116)⟩,⟨(R u32 Z1203 32),Z2646,Z4286,(R (R Z7528 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7741 u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1532 32),(R Z3182 u46 46),Z4716⟩,⟨Z471,(R (R Z1896 u33 33) u53 53),Z3613,(R Z6987 u89 89)⟩,⟨(R u50 Z902 50),(R Z2241 u111 111),Z4012,(R Z7311 u82 82)⟩,⟨(R u96 Z1247 96),Z2776,Z4362,(R (R Z7552 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z7809,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1582 32),(R u48 (R u32 Z3284 32) 48),(R (R Z6794 u82 82) u85 85)⟩,⟨(R (R Z560 u67 67) u73 73),Z1977,Z3670,(R Z7088 u82 82)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R u112 (R u110 Z2375 110) 112),Z4130,(R (R (R Z7490 u82 82) u83 83) u89 89)⟩,⟨Z1349,Z2866,Z4450,(R (R Z7583 u83 83) u89 89)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u96 Z1649 96),Z3393,(R (R Z6842 u98 98) u116 116)⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u48 Z2044 48),Z3759,(R (R Z7203 u82 82) u85 85)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2411 48),Z4172,(R (R Z7509 u82 82) u85 85)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z2994 u114 114),Z4538,(R (R Z7635 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z7691 u89 89) u98 98) u116 116),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1477,Z3115,Z4636⟩,⟨Z382,(R (R Z1817 u67 67) u115 115),Z3521,(R Z6954 u82 82)⟩,⟨(R u77 Z764 77),(R u110 Z2181 110),Z3873,(R Z7243 u89 89)⟩,⟨(R u32 Z1216 32),(R u113 Z2712 113),Z4308,(R (R Z7533 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7749 u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1546 96),(R u110 Z3192 110),(R (R Z6363 u82 82) u98 98)⟩,⟨Z478,Z1924,Z3619,(R Z7000 u98 98)⟩,⟨(R (R Z959 u17 17) u51 51),(R u48 Z2254 48),Z4042,(R Z7315 u82 82)⟩,⟨(R (R Z1278 u17 17) u57 57),Z2787,Z4384,(R (R Z7556 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7825,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1602 96),Z3323,(R Z6798 u82 82)⟩,⟨Z588,Z1996,Z3688,(R (R Z7095 u83 83) u85 85)⟩,⟨(R (R Z1068 u17 17) u53 53),(R u112 (R u110 Z2385 110) 112),Z4138,(R (R Z7496 u82 82) u83 83)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R (R Z2892 u104 104) u116 116) u128 128),Z4466,(R (R Z7590 u83 83) u98 98)⟩⟩,⟨⟨Z308,(R u113 (R u65 Z1704 65) 113),Z3434,Z6864⟩,⟨(R (R Z694 u13 13) u46 46),Z2084,Z3764,(R Z7208 u82 82)⟩,⟨Z1148,(R u113 Z2518 113),Z4184,(R (R Z7515 u82 82) u89 89)⟩,⟨Z1413,Z3018,Z4554,(R (R Z7642 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7706 u89 89) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1489 u13 13),Z3147,Z4658⟩,⟨(R (R Z405 u80 80) u104 104),Z1828,Z3531,(R (R Z6971 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2205,Z3877,(R Z7256 u98 98)⟩,⟨(R u96 Z1232 96),(R u50 Z2746 50),Z4330,(R Z7541 u82 82)⟩⟩,⟨⟨⟨Z141,(R (R Z7756 u98 98) u116 116),Z141,Z141⟩,(R u96 Z1556 96),Z3211,(R Z6717 u82 82)⟩,⟨(R (R Z510 u66 66) u73 73),Z1934,Z3645,Z7030⟩,⟨Z991,Z2312,Z4078,(R Z7319 u82 82)⟩,⟨Z1310,Z2822,Z4414,(R Z7560 u82 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1606 96),Z3328,(R Z6802 u82 82)⟩,⟨Z594,(R (R Z2024 u104 104) u111 111),Z3704,(R Z7106 u83 83)⟩,⟨Z1101,(R u112 (R u110 Z2389 110) 112),Z4152,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩,⟨Z1373,(R u113 Z2933 113),Z4490,(R (R Z7599 u83 83) u116 116)⟩⟩,⟨⟨Z335,(R u50 Z1726 50),Z3455,Z6897⟩,⟨(R u110 (R u77 Z704 77) 110),(R Z2133 u73 73),Z3827,(R Z7214 u82 82)⟩,⟨Z1164,(R u50 (R u49 Z2524 49) 50),Z4246,(R (R Z7519 u82 82) u89 89)⟩,⟨(R u32 Z1432 32),Z3035,Z4568,(R (R (R Z7646 u85 85) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7726 u89 89),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1519,Z3157,Z4688⟩,⟨(R u1 Z421 1),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z3560,(R Z6979 u85 85)⟩,⟨(R u50 Z896 50),Z2235,Z3978,Z7284⟩,⟨(R u96 Z1241 96),Z2750,Z4342,(R (R Z7546 u82 82) u116 116)⟩⟩,⟨⟨⟨Z184,Z7769,Z184,Z184⟩,(R u96 Z1560 96),(R (R Z3260 u111 111) u128 128),Z6743⟩,⟨Z544,(R u110 Z1958 110),Z3656,(R (R Z7083 u82 82) u85 85)⟩,⟨Z1005,(R u110 Z2329 110),Z4102,(R Z7353 u98 98)⟩,⟨Z1316,(R Z2839 u115 115),Z4434,(R (R (R Z7568 u83 83) u85 85) u98 98)⟩⟩,⟨⟨Z267,(R u96 Z1643 96),Z3339,(R (R Z6818 u85 85) u89 89)⟩,⟨(R (R Z617 u80 80) u108 108),(R u48 Z2032 48),Z3733,(R Z7132 u98 98)⟩,⟨Z1114,(R u48 Z2403 48),Z4164,(R (R Z7505 u82 82) u85 85)⟩,⟨Z1378,(R u50 Z2964 50),Z4506,(R Z7615 u83 83)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1765,Z3462,(R Z6918 u82 82)⟩,⟨Z714,Z2144,Z3854,(R (R Z7227 u85 85) u89 89)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u50 (R u49 Z2529 49) 50),Z4270,(R (R Z7524 u82 82) u98 98)⟩,⟨(R u96 Z1446 96),Z3075,Z4590,(R Z7658 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7679 u85 85),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u96 Z1457 96),Z3105,Z4610⟩,⟨Z378,Z1796,Z3505,(R Z6951 u82 82)⟩,⟨(R Z748 u13 13),(R Z2162 u46 46),Z3868,(R Z7233 u85 85)⟩,⟨(R u32 Z1210 32),Z2647,Z4294,(R (R Z7529 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7742 u98 98) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1533 32),(R Z3184 u46 46),Z4722⟩,⟨Z472,(R (R Z1897 u33 33) u53 53),Z3615,(R Z6989 u89 89)⟩,⟨(R u50 Z903 50),(R u48 Z2243 48),Z4014,(R Z7312 u82 82)⟩,⟨Z1255,(R Z2781 u114 114),Z4364,(R (R Z7553 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z7811,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1599 96),Z3319,(R (R Z6795 u82 82) u89 89)⟩,⟨(R (R Z562 u67 67) u73 73),Z1978,Z3674,(R (R Z7089 u82 82) u116 116)⟩,⟨Z1044,(R u112 (R u110 Z2376 110) 112),Z4132,(R (R (R Z7491 u82 82) u83 83) u98 98)⟩,⟨(R (R Z1354 u82 82) u89 89),Z2870,Z4454,(R (R Z7585 u83 83) u89 89)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1652 96),Z3395,(R Z6847 u98 98)⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u48 Z2047 48),Z3760,(R (R Z7204 u82 82) u89 89)⟩,⟨(R (R Z1143 u82 82) u85 85),(R u48 (R Z2471 u46 46) 48),Z4174,(R (R Z7511 u82 82) u85 85)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z2997 u114 114),Z4542,(R (R Z7636 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R Z7692 u89 89) u98 98),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,Z1479,(R (R Z3130 u53 53) u57 57),Z4642⟩,⟨Z391,Z1818,Z3522,(R Z6956 u82 82)⟩,⟨(R (R Z775 u80 80) u111 111),Z2189,Z3874,(R Z7245 u89 89)⟩,⟨(R u32 Z1219 32),(R u113 Z2718 113),Z4314,(R Z7537 u82 82)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7752 u98 98),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1547 96),(R u110 Z3201 110),(R Z6389 u82 82)⟩,⟨Z501,Z1925,Z3620,Z7011⟩,⟨(R (R Z960 u17 17) u51 51),(R u48 Z2261 48),Z4044,(R Z7316 u82 82)⟩,⟨(R (R Z1279 u17 17) u57 57),Z2797,Z4386,(R Z7557 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7847,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1603 96),Z3325,(R Z6799 u82 82)⟩,⟨Z590,Z2001,Z3699,(R (R Z7097 u83 83) u98 98)⟩,⟨Z1095,(R u112 (R u110 Z2386 110) 112),Z4142,(R (R Z7497 u82 82) u83 83)⟩,⟨Z1360,(R u113 Z2924 113),Z4470,(R (R (R Z7591 u83 83) u98 98) u116 116)⟩⟩,⟨⟨Z310,(R u113 (R u65 Z1705 65) 113),Z3437,(R Z6869 u116 116)⟩,⟨(R (R Z695 u13 13) u46 46),(R (R Z2107 u33 33) u57 57),Z3823,(R (R Z7209 u82 82) u116 116)⟩,⟨Z1159,(R u113 Z2519 113),Z4186,(R (R (R Z7516 u82 82) u89 89) u116 116)⟩,⟨(R u32 Z1418 32),(R (R Z3023 u51 51) u57 57),Z4556,(R (R Z7643 u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7707 u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u77 Z1502 77),Z3152,Z4662⟩,⟨(R u1 Z414 1),Z1834,Z3555,(R (R Z6972 u85 85) u98 98)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2209,Z3878,Z7267⟩,⟨(R u96 Z1235 96),(R u50 Z2747 50),Z4334,(R Z7542 u82 82)⟩⟩,⟨⟨⟨Z160,(R (R Z7757 u98 98) u116 116),Z160,Z160⟩,(R u96 Z1557 96),Z3248,(R Z6721 u98 98)⟩,⟨Z512,Z1943,Z3647,(R Z7042 u89 89)⟩,⟨Z992,(R (R Z2318 u13 13) u46 46),Z4080,(R Z7338 u85 85)⟩,⟨Z1312,Z2833,Z4416,(R Z7561 u82 82)⟩⟩,⟨⟨Z247,(R u96 Z1607 96),Z3333,(R (R Z6812 u83 83) u116 116)⟩,⟨Z605,(R (R Z2025 u104 104) u111 111),Z3706,(R Z7113 u85 85)⟩,⟨Z1102,(R u112 (R u110 Z2390 110) 112),Z4154,(R (R (R Z7502 u82 82) u85 85) u98 98)⟩,⟨Z1374,Z2946,Z4492,(R (R Z7606 u83 83) u116 116)⟩⟩,⟨⟨Z336,(R u50 Z1728 50),Z3456,(R Z6903 u82 82)⟩,⟨(R u77 Z705 77),(R Z2134 u73 73),Z3829,(R (R Z7217 u83 83) u98 98)⟩,⟨Z1184,(R u50 (R u49 Z2525 49) 50),Z4254,(R (R Z7520 u82 82) u89 89)⟩,⟨(R u96 Z1440 96),Z3044,Z4576,(R (R Z7647 u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7735 u98 98) u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1521 32),Z3163,Z4698⟩,⟨(R u1 Z426 1),Z1871,Z3561,(R Z6981 u85 85)⟩,⟨(R u50 Z898 50),(R (R Z2236 u108 108) u111 111),Z3990,(R (R Z7308 u82 82) u85 85)⟩,⟨(R u96 Z1242 96),(R u50 Z2751 50),Z4348,(R Z7547 u82 82)⟩⟩,⟨⟨⟨Z185,Z7774,Z185,Z185⟩,Z1572,(R (R Z3262 u111 111) u128 128),(R Z6750 u82 82)⟩,⟨Z545,(R u110 Z1959 110),Z3663,(R (R Z7084 u82 82) u89 89)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u110 (R u77 Z2330 77) 110),Z4114,(R Z7377 u116 116)⟩,⟨Z1317,Z2862,Z4438,(R (R Z7570 u83 83) u85 85)⟩⟩,⟨⟨Z289,(R u96 Z1644 96),Z3359,(R Z6820 u85 85)⟩,⟨(R u77 Z647 77),(R u48 Z2035 48),Z3735,Z7153⟩,⟨Z1119,(R u48 Z2405 48),Z4166,(R (R (R Z7506 u82 82) u85 85) u116 116)⟩,⟨Z1380,Z2965,Z4514,(R (R Z7618 u83 83) u116 116)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1786 u33 33) u51 51),Z3467,Z6927⟩,⟨(R u110 Z715 110),Z2145,Z3859,(R (R Z7228 u85 85) u98 98)⟩,⟨(R (R Z1197 u83 83) u85 85),(R u50 (R u49 Z2530 49) 50),Z4278,(R (R (R Z7525 u82 82) u98 98) u116 116)⟩,⟨(R u96 Z1450 96),Z3078,Z4594,(R Z7662 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13827 ok13827)
